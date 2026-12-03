module

public import SausageLean.Caps

@[expose] public section

/-!
# Lévy's spherical isoperimetric inequality — definitions and the cap/code geometry

This file holds everything about `thick` that does not use Lévy;
`Levy.lean` imports it together with the proof (`LevyProof/`) and states `levy_isoperimetric`
and `levy_code`. The proof chain imports this file, so it cannot depend on the theorem it proves.

The theorem itself is stated and proved in `Levy.lean`, which quotes its source,
Figiel–Lindenstrauss–Milman (1977), Theorem 2.1, verbatim.

Where the paper uses it (the growth constraint (LV) and the Lévy comparison): on `{α_E ≤ x}` for
a finite code `E` and on `X ⊕ 45°` — both finite unions of equal closed caps. The corollary
`levy_code` is that form.

Modelling: `thick A ε := {x : ∃ a ∈ A, ∠(x, a) ≤ ε}`. For closed (hence compact) `A` the infimum
`d(x, A)` is attained, so this is FLM's `A_ε`; the theorem is stated for closed nonempty `A`, the
sets FLM's proof works with (Appendix, p. 90).
-/

open MeasureTheory Metric Set InnerProductGeometry
open scoped RealInnerProductSpace Real

noncomputable section

namespace Sausage

/-- The geodesic `ε`-neighbourhood `A_ε = {x : d(x, A) ≤ ε}` of a closed `A ⊆ S^{d−1}`, written
with the infimum attained. -/
def thick {d : ℕ} (A : Set (sphere (0 : E d) 1)) (ε : ℝ) : Set (sphere (0 : E d) 1) :=
  {x | ∃ a ∈ A, angle (x : E d) (a : E d) ≤ ε}

/-! ### Great circles through a unit vector (helpers for `thick_cap`) -/

/-- In dimension `d ≥ 2` every vector has a unit vector orthogonal to it. -/
private lemma aux_levy_exists_orth {d : ℕ} (hd : 2 ≤ d) (e : E d) :
    ∃ w : E d, ‖w‖ = 1 ∧ ⟪w, e⟫ = 0 := by
  have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ e)
  have h2 : Module.finrank ℝ (ℝ ∙ e) ≤ 1 := by
    have := finrank_span_le_card (R := ℝ) ({e} : Set (E d))
    simpa using this
  rw [finrank_euclideanSpace_fin] at h1
  have hne : (ℝ ∙ e)ᗮ ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at h1
    omega
  obtain ⟨b, hb, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hbe : ⟪b, e⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left.1 hb
  refine ⟨‖b‖⁻¹ • b, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hb0)]
  · rw [inner_smul_left, hbe, mul_zero]

/-- The great-circle decomposition: a unit `x` is `cos θ • e + sin θ • w` with `θ = ∠(x, e)` and
`w` a unit vector orthogonal to `e` (any such `w` when `x = ±e`, which needs `d ≥ 2`). -/
private lemma aux_levy_decomp {d : ℕ} (hd : 2 ≤ d) {e x : E d} (he : ‖e‖ = 1) (hx : ‖x‖ = 1) :
    ∃ w : E d, ‖w‖ = 1 ∧ ⟪w, e⟫ = 0 ∧
      x = Real.cos (angle x e) • e + Real.sin (angle x e) • w := by
  set θ := angle x e with hθ
  set c := ⟪x, e⟫ with hc
  have hcos : Real.cos θ = c := by
    rw [hθ, cos_angle, hx, he, mul_one, div_one]
  set v := x - c • e with hv
  have hve : ⟪v, e⟫ = 0 := by
    rw [hv, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, he]
    simp [hc]
  have hvsq : ‖v‖ ^ 2 = 1 - c ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hv, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hx, he, real_inner_comm x e, ← hc]
    simp only [conj_trivial]
    ring
  have hsin : Real.sin θ = ‖v‖ := by
    have hs0 : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi (angle_nonneg _ _)
      (angle_le_pi _ _)
    have hsq : Real.sin θ ^ 2 = ‖v‖ ^ 2 := by
      rw [hvsq, Real.sin_sq, hcos]
    exact (pow_left_inj₀ hs0 (norm_nonneg _) two_ne_zero).1 hsq
  have hxv : x = c • e + v := by rw [hv]; abel
  by_cases hv0 : v = 0
  · obtain ⟨w, hw, hwe⟩ := aux_levy_exists_orth hd e
    refine ⟨w, hw, hwe, ?_⟩
    rw [hcos, hsin, hv0, norm_zero, zero_smul, add_zero]
    rw [hxv, hv0, add_zero]
  · refine ⟨‖v‖⁻¹ • v, ?_, ?_, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv0)]
    · rw [inner_smul_left, hve, mul_zero]
    · rw [hcos, hsin, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hv0), one_smul]
      exact hxv

/-- Inner product of two points of the great circle `s ↦ cos s • e + sin s • w`. -/
private lemma aux_levy_inner_circle {d : ℕ} {e w : E d} (he : ‖e‖ = 1) (hw : ‖w‖ = 1)
    (hwe : ⟪w, e⟫ = 0) (s t : ℝ) :
    ⟪Real.cos s • e + Real.sin s • w, Real.cos t • e + Real.sin t • w⟫ = Real.cos (s - t) := by
  have hew : ⟪e, w⟫ = 0 := by rw [real_inner_comm]; exact hwe
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    real_inner_self_eq_norm_sq, he, hw, hwe, hew, conj_trivial, Real.cos_sub]
  ring

private lemma aux_levy_norm_circle {d : ℕ} {e w : E d} (he : ‖e‖ = 1) (hw : ‖w‖ = 1)
    (hwe : ⟪w, e⟫ = 0) (s : ℝ) : ‖Real.cos s • e + Real.sin s • w‖ = 1 := by
  have h := aux_levy_inner_circle he hw hwe s s
  rw [sub_self, Real.cos_zero, real_inner_self_eq_norm_sq] at h
  have h0 := norm_nonneg (Real.cos s • e + Real.sin s • w)
  nlinarith [sq_nonneg (‖Real.cos s • e + Real.sin s • w‖ - 1)]

/-- Along the great circle `s ↦ cos s • e + sin s • w`, the angle between the points at
parameters `s, t ∈ [0, π]` is `|s − t|`. -/
private lemma aux_levy_angle_circle {d : ℕ} {e w : E d} (he : ‖e‖ = 1) (hw : ‖w‖ = 1)
    (hwe : ⟪w, e⟫ = 0) {s t : ℝ} (hs0 : 0 ≤ s) (hsπ : s ≤ π) (ht0 : 0 ≤ t) (htπ : t ≤ π) :
    angle (Real.cos s • e + Real.sin s • w) (Real.cos t • e + Real.sin t • w) = |s - t| := by
  rw [angle, aux_levy_inner_circle he hw hwe, aux_levy_norm_circle he hw hwe,
    aux_levy_norm_circle he hw hwe, mul_one, div_one, ← Real.cos_abs]
  exact Real.arccos_cos (abs_nonneg _) (abs_le.2 ⟨by linarith, by linarith⟩)

/-- FLM's observation: the `ε`-neighbourhood of the cap `B(x, r)` is the cap `B(x, r + ε)`
(`d ≥ 2`; along a great circle through `e` every angle in `[0, π]` is attained). -/
theorem thick_cap {d : ℕ} (hd : 2 ≤ d) {e : E d} (he : ‖e‖ = 1) {r ε : ℝ} (hr : 0 ≤ r)
    (hε : 0 ≤ ε) : thick (cap e r) ε = cap e (r + ε) := by
  ext u
  have hu : ‖(u : E d)‖ = 1 := mem_sphere_zero_iff_norm.1 u.2
  simp only [thick, cap, mem_ofPred_eq]
  constructor
  · rintro ⟨a, ha, hua⟩
    have := angle_le_angle_add_angle (u : E d) (a : E d) e
    linarith
  · intro hue
    by_cases hle : angle (u : E d) e ≤ r
    · have hu0 : (u : E d) ≠ 0 := norm_ne_zero_iff.1 (by rw [hu]; exact one_ne_zero)
      exact ⟨u, hle, by rw [angle_self hu0]; exact hε⟩
    · replace hle := not_le.1 hle
      obtain ⟨w, hw, hwe, hdec⟩ := aux_levy_decomp hd he hu
      have hθπ := angle_le_pi (u : E d) e
      set θ := angle (u : E d) e with hθ
      have hrπ : r ≤ π := by linarith
      refine ⟨⟨Real.cos r • e + Real.sin r • w, mem_sphere_zero_iff_norm.2
        (aux_levy_norm_circle he hw hwe r)⟩, ?_, ?_⟩
      · have h := aux_levy_angle_circle he hw hwe hr hrπ le_rfl Real.pi_pos.le
        simp only [Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero, sub_zero] at h
        show angle (Real.cos r • e + Real.sin r • w) e ≤ r
        rw [h, abs_of_nonneg hr]
      · show angle (u : E d) (Real.cos r • e + Real.sin r • w) ≤ ε
        rw [hdec, aux_levy_angle_circle he hw hwe (angle_nonneg _ _) hθπ hr hrπ,
          abs_of_nonneg (by linarith)]
        linarith

/-- `thick` commutes with indexed unions. -/
private lemma aux_levy_thick_iUnion {d : ℕ} {ι : Sort*}
    (A : ι → Set (sphere (0 : E d) 1)) (ε : ℝ) :
    thick (⋃ i, A i) ε = ⋃ i, thick (A i) ε := by
  ext u
  simp only [thick, mem_iUnion, mem_ofPred_eq]
  constructor
  · rintro ⟨a, ⟨i, ha⟩, hua⟩
    exact ⟨i, a, ha, hua⟩
  · rintro ⟨i, a, ha, hua⟩
    exact ⟨a, ⟨i, ha⟩, hua⟩

/-- COUNTEREXAMPLE to `thick_sublevel_alphaE` at `Ecode = ∅`, `d = 2`, `x = 0`, `ε = π`: the
left side is `thick ∅ π = ∅` (since `α_∅ ≡ π > 0`), the right side is `{π ≤ π} = univ`, and
the circle `S^1` is nonempty. -/
private lemma aux_levy_thick_sublevel_alphaE_counterexample :
    thick {u : sphere (0 : E 2) 1 | alphaE (∅ : Finset (E 2)) (u : E 2) ≤ 0} π
      ≠ {u : sphere (0 : E 2) 1 | alphaE (∅ : Finset (E 2)) (u : E 2) ≤ 0 + π} := by
  intro h
  have hpt : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) ∈ sphere (0 : E 2) 1 := by
    simp
  have hmem : (⟨_, hpt⟩ : sphere (0 : E 2) 1) ∈
      {u : sphere (0 : E 2) 1 | alphaE (∅ : Finset (E 2)) (u : E 2) ≤ 0 + π} := by
    simp [alphaE]
  rw [← h] at hmem
  obtain ⟨a, ha, -⟩ := hmem
  simp only [alphaE, Finset.not_nonempty_empty, dite_false, mem_ofPred_eq] at ha
  exact absurd ha (not_le.2 Real.pi_pos)

/-- `thick_sublevel_alphaE` with the missing hypothesis `Ecode.Nonempty` (proved): the
sublevel set is `⋃_{η ∈ E} Cap(η, x)`, `thick` commutes with the union, and `thick_cap`. -/
private lemma aux_levy_thick_sublevel_alphaE {d : ℕ} (hd : 2 ≤ d) (Ecode : Finset (E d))
    (hne : Ecode.Nonempty) (hE : ∀ η ∈ Ecode, ‖η‖ = 1) {x ε : ℝ} (hx : 0 ≤ x) (hε : 0 ≤ ε) :
    thick {u : sphere (0 : E d) 1 | alphaE Ecode (u : E d) ≤ x} ε
      = {u : sphere (0 : E d) 1 | alphaE Ecode (u : E d) ≤ x + ε} := by
  rw [sublevel_alphaE_eq_biUnion_cap Ecode hne, sublevel_alphaE_eq_biUnion_cap Ecode hne]
  simp only [aux_levy_thick_iUnion]
  refine iUnion₂_congr fun η hη => ?_
  exact thick_cap hd (hE η hη) hx hε

/-- COUNTEREXAMPLE to `levy_code` at `d = 2`, `Ecode = ∅`, `x = 0`, `e = single 0 1`, `r = 0`,
`ε = 1`: every hypothesis holds (`C_2(0) = 0 = G_∅(0)` because `α_∅ ≡ π > 0`, and
`r + ε = 1 ≤ π`), but `C_2(1) = 1/π > 0 = G_∅(1)` (again `α_∅ ≡ π > 1`). -/
private lemma aux_levy_code_counterexample :
    let e : E 2 := EuclideanSpace.single 0 1
    ‖e‖ = 1 ∧ capMeasure 2 0 = G (∅ : Finset (E 2)) 0 ∧ (0 : ℝ) + 1 ≤ π ∧
      ¬ capMeasure 2 (0 + 1) ≤ G (∅ : Finset (E 2)) (0 + 1) := by
  have hG : ∀ y : ℝ, y < π → G (∅ : Finset (E 2)) y = 0 := by
    intro y hy
    have : {u : sphere (0 : E 2) 1 | alphaE (∅ : Finset (E 2)) (u : E 2) ≤ y} = ∅ := by
      ext u
      simp only [alphaE, Finset.not_nonempty_empty, dite_false, mem_ofPred_eq,
        mem_empty_iff_false, iff_false, not_le]
      exact hy
    rw [G, this, measureReal_empty]
  refine ⟨by simp, ?_, by linarith [Real.pi_gt_three], ?_⟩
  · rw [capMeasure_zero, hG 0 Real.pi_pos]
  · rw [zero_add, hG 1 (by linarith [Real.pi_gt_three]), not_le]
    simp [capMeasure, Real.pi_pos]

/-- The `ε`-neighbourhood of `{α_E ≤ x}` is `{α_E ≤ x + ε}` (`d ≥ 2`, `x ≥ 0`, `ε ≥ 0`): the
class of finite unions of equal closed caps is closed under `A ↦ A_ε`. -/
theorem thick_sublevel_alphaE {d : ℕ} (hd : 2 ≤ d) (Ecode : Finset (E d))
    (hne : Ecode.Nonempty) (hE : ∀ η ∈ Ecode, ‖η‖ = 1) {x ε : ℝ} (hx : 0 ≤ x) (hε : 0 ≤ ε) :
    thick {u : sphere (0 : E d) 1 | alphaE Ecode (u : E d) ≤ x} ε
      = {u : sphere (0 : E d) 1 | alphaE Ecode (u : E d) ≤ x + ε} :=
  -- `Ecode.Nonempty` is needed: without it the junk value
  -- `α_∅ ≡ π` refutes it (`aux_levy_thick_sublevel_alphaE_counterexample`).
  aux_levy_thick_sublevel_alphaE hd Ecode hne hE hx hε

end Sausage
