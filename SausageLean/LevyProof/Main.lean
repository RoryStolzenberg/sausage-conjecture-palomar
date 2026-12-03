module

public import SausageLean.LevyProof.Extremal

@[expose] public section

/-!
# Lévy's spherical isoperimetric inequality: the proof

Target: `Sausage.levy_isoperimetric` (`Levy.lean`; FLM
1977 Thm 2.1, quoted verbatim there).

**Without the hypothesis `A.Nonempty` the statement is false** at `A = ∅`, `r = 0`
(`levy_isoperimetric_counterexample` below): `Cap(e, 0) = {e}` and `∅` both have `ω = 0`, but
`Cap(e, 0)_ε = Cap(e, ε)` has positive measure while `∅_ε = ∅`. FLM's Appendix works on
"the space of closed non-empty subsets of `S^{n−1}`" (p. 90), so their theorem silently
assumes `A ≠ ∅`. The theorem proved here, `levy_isoperimetric_proof`, and `levy_isoperimetric`
in `Levy.lean` both carry the hypothesis `A.Nonempty`; both uses in the development supply it
(`{α_E ≤ x}` for a nonempty code `E` and `x ≥ 0` contains `E`).

**Route** (not FLM's spherical symmetrisation): two-point
symmetrisation (`TwoPoint.lean`) inside FLM's Lemma 8.1 compactness skeleton
(`Extremal.lean`). With `C° = {∠(·, e) < r}` the open cap and `B ∈ M(A)` maximising
`ω(B ∩ C°)`: if `ω(C° \ B) > 0`, pick `x ∈ C° \ B` and `y ∈ B \ C°` with every relative
neighbourhood of `y` in `B \ C°` of positive measure; the two-point symmetrisation `B^σ` of `B`
in the bisector of `x, y`, towards `e`'s side, is again in `M(A)` and has
`ω(B^σ ∩ C°) > ω(B ∩ C°)` — contradiction. So `C° ⊆ B` (an open null set is empty), hence
`Cap(e, r − η)_ε = Cap(e, r − η + ε) ⊆ B_ε` for `0 < η < r`, and `η ↓ 0` gives the claim.
-/

open MeasureTheory Metric Set InnerProductGeometry Filter Topology TopologicalSpace
open scoped RealInnerProductSpace Real ENNReal

noncomputable section

namespace Sausage

namespace LevyProof

/-- **COUNTEREXAMPLE to `levy_isoperimetric` as stated** (`d = 2`, `A = ∅`, `r = 0`, `ε = 1`):
every hypothesis holds and the conclusion fails. -/
theorem levy_isoperimetric_counterexample :
    let e : E 2 := EuclideanSpace.single 0 1
    ‖e‖ = 1 ∧ IsClosed (∅ : Set (X 2)) ∧ (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ π ∧
      omega 2 (cap e 0) = omega 2 (∅ : Set (X 2)) ∧ (0 : ℝ) < 1 ∧
      ¬ omega 2 (thick (cap e 0) 1) ≤ omega 2 (thick (∅ : Set (X 2)) 1) := by
  intro e
  have he : ‖e‖ = 1 := by simp [e]
  refine ⟨he, isClosed_empty, le_rfl, Real.pi_pos.le, ?_, one_pos, ?_⟩
  · rw [measure_empty]
    have h := omega_cap (d := 2) le_rfl he le_rfl Real.pi_pos.le
    rw [capMeasure_zero] at h
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 h
  · rw [thick_empty, measure_empty, thick_cap le_rfl he le_rfl zero_le_one, zero_add,
      nonpos_iff_eq_zero]
    intro h0
    have h := omega_cap (d := 2) le_rfl he zero_le_one (by linarith [Real.pi_gt_three])
    rw [measureReal_def, h0, ENNReal.toReal_zero] at h
    have : 0 < capMeasure 2 1 := by simp [capMeasure, Real.pi_pos]
    linarith

/-- **Lévy's spherical isoperimetric inequality** (FLM 1977 Thm 2.1): `levy_isoperimetric`
of `Levy.lean` with the hypothesis `A.Nonempty` that FLM's Appendix assumes. -/
theorem levy_isoperimetric_proof {d : ℕ} (hd : 2 ≤ d) {A : Set (sphere (0 : E d) 1)}
    (hA : IsClosed A) (hne : A.Nonempty)
    {e : E d} (he : ‖e‖ = 1) {r : ℝ} (hr0 : 0 ≤ r) (hrπ : r ≤ π)
    (hmeas : omega d (cap e r) = omega d A) {ε : ℝ} (hε : 0 < ε) :
    omega d (thick (cap e r) ε) ≤ omega d (thick A ε) := by
  rw [thick_cap hd he hr0 hε.le]
  rcases hr0.eq_or_lt with hr | hr
  · -- `r = 0`: `A_ε` contains the cap of radius `ε` about any point of `A`
    subst hr
    obtain ⟨a, ha⟩ := hne
    rw [zero_add, omega_cap_congr hd he (norm_coe a) hε.le]
    apply measure_mono
    intro u hu
    exact ⟨a, ha, hu⟩
  -- `r > 0`
  have hd1 : 1 ≤ d := by omega
  set e' : X d := ⟨e, mem_sphere_zero_iff_norm.2 he⟩ with he'
  set C : Set (X d) := ocap e r with hC
  have hCo : IsOpen C := isOpen_ocap (x₀ := e') r
  have hCm : MeasurableSet C := hCo.measurableSet
  obtain ⟨B, hBM, hBmax⟩ := exists_max_M hA hne hCm
  set Bs : Set (X d) := (B : Set (X d)) with hBs
  have hBc : IsClosed Bs := B.isCompact.isClosed
  have hBm : MeasurableSet Bs := hBc.measurableSet
  have hBne : Bs.Nonempty := B.nonempty
  have hωB : omega d Bs = omega d A := omega_eq_of_mem_M hBM
  -- Claim: `ω(C° \ B) = 0`
  have hclaim : omega d (C \ Bs) = 0 := by
    by_contra hcon
    -- `ω(B ∩ C°) < ω(C°)`
    have hlt : omega d (Bs ∩ C) < omega d C := by
      have h := measure_inter_add_sdiff (μ := omega d) C hBm
      rw [inter_comm] at h
      rw [← h]
      exact ENNReal.lt_add_right (measure_ne_top _ _) hcon
    -- `ω(B \ C°) ≠ 0`, since `ω(B) = ω(Cap(e, r)) ≥ ω(C°)`
    have hBC : omega d (Bs \ C) ≠ 0 := by
      intro h0
      have h := measure_inter_add_sdiff (μ := omega d) Bs hCm
      rw [h0, add_zero, hωB, ← hmeas] at h
      have hle : omega d C ≤ omega d (cap e r) := measure_mono (ocap_subset_cap e r)
      rw [← h] at hle
      exact absurd hlt (not_lt.2 hle)
    -- `x ∈ C° \ B`, and `y ∈ B \ C°` with all relative neighbourhoods of positive measure
    obtain ⟨x, hxC, hxB⟩ := nonempty_of_measure_ne_zero hcon
    obtain ⟨y, ⟨hyB, hyC⟩, hy⟩ :=
      exists_mem_forall_mem_nhdsWithin_pos_measure (μ := omega d) hBC
    have hxy' : x ≠ y := fun h => hyC (h ▸ hxC)
    have hxy : (x : E d) ≠ y := fun h => hxy' (Subtype.ext h)
    -- the reflection swapping `x` and `y`
    set n : E d := ‖(x : E d) - y‖⁻¹ • ((x : E d) - y) with hn_def
    have hn : ‖n‖ = 1 := norm_unit_sub hxy
    have hσx : refl n x = y := Subtype.ext (reflE_eq_of_unit (norm_coe x) (norm_coe y) hxy)
    have hσy : refl n y = x := by rw [← hσx, refl_refl]
    -- `x` is strictly on the positive side
    have hxn : 0 < ⟪(x : E d), n⟫ := by
      have hpos : 0 < ‖(x : E d) - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
      have h2 : ‖(x : E d) - y‖ ^ 2 = 2 * (1 - ⟪(x : E d), y⟫) := by
        rw [norm_sub_sq_real, norm_coe, norm_coe]
        ring
      have h3 : ⟪(x : E d), y⟫ < 1 := by nlinarith [sq_pos_of_pos hpos]
      rw [hn_def, real_inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq, norm_coe,
        one_pow]
      exact mul_pos (inv_pos.2 hpos) (by linarith)
    -- `e` is on the non-negative side: `∠(x, e) < r ≤ ∠(y, e)`
    have hen : 0 ≤ ⟪e, n⟫ := by
      have hxe : angle (x : E d) e < r := hxC
      have hye : r ≤ angle (y : E d) e := not_lt.1 hyC
      have hcos : Real.cos (angle (y : E d) e) ≤ Real.cos (angle (x : E d) e) :=
        Real.cos_le_cos_of_nonneg_of_le_pi (angle_nonneg _ _) (angle_le_pi _ _) (by linarith)
      rw [cos_angle, cos_angle, norm_coe, norm_coe, he, mul_one, div_one, div_one] at hcos
      rw [hn_def, real_inner_smul_right, inner_sub_right, real_inner_comm (x : E d) e,
        real_inner_comm (y : E d) e]
      exact mul_nonneg (inv_nonneg.2 (norm_nonneg _)) (by linarith)
    -- `σ` maps `C° ∩ {⟨·, n⟩ ≤ 0}` into `C°`
    have hCσ : ∀ u : X d, ⟪(u : E d), n⟫ ≤ 0 → u ∈ C → refl n u ∈ C := by
      intro u hu huC
      have huC' : angle (u : E d) e' < r := huC
      change angle (refl n u : E d) e' < r
      have h1 : angle (refl n u : E d) e' = angle (u : E d) (refl n e') := angle_refl_left n u e'
      have h2 : angle (u : E d) (refl n e') ≤ angle (u : E d) (refl n (refl n e')) :=
        angle_le_angle_refl hn u (refl n e') (by rw [inner_refl_n hn]; nlinarith)
      rw [refl_refl] at h2
      rw [h1]
      exact h2.trans_lt huC'
    -- the symmetrised set is in `M(A)`
    set B' : NC d := ⟨⟨symm n Bs, (isClosed_symm n hBc).isCompact⟩, nonempty_symm hn hBne⟩
      with hB'
    have hB'M : B' ∈ M A := by
      refine ⟨?_, fun ε' hε' => ?_⟩
      · change omega d A ≤ omega d (symm n Bs)
        rw [omega_symm hn hBm, hωB]
      · change omega d (thick (symm n Bs) ε') ≤ omega d (thick A ε')
        exact (omega_thick_symm_le hn hBc ε').trans (hBM.2 ε' hε')
    have hmax : omega d (symm n Bs ∩ C) ≤ omega d (Bs ∩ C) := hBmax B' hB'M
    -- the gain set has positive measure
    have hgain := omega_symm_inter_ge hn hBm hCm hCσ
    set G := ((refl n ⁻¹' Bs \ Bs) ∩ C ∩ plusOpen n) \ refl n ⁻¹' C with hG
    have hGpos : omega d G ≠ 0 := by
      -- a ball about `x` inside `C° ∩ {⟨·, n⟩ > 0} \ B`
      have hU : IsOpen ((C ∩ plusOpen n) \ Bs) := (hCo.inter (isOpen_plusOpen n)).sdiff hBc
      have hxU : x ∈ (C ∩ plusOpen n) \ Bs := ⟨⟨hxC, hxn⟩, hxB⟩
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hU.mem_nhds hxU)
      -- `σ⁻¹(ball(y, δ) ∩ (B \ C°)) ⊆ G`
      have hsub : refl n ⁻¹' (ball y δ ∩ (Bs \ C)) ⊆ G := by
        intro u hu
        rw [mem_preimage_refl, mem_inter_iff] at hu
        obtain ⟨hu1, hu2, hu3⟩ := hu
        have hux : u ∈ ball x δ := by
          rw [← refl_preimage_ball n x δ, hσx, mem_preimage_refl]
          exact hu1
        obtain ⟨⟨huC, huP⟩, huB⟩ := hball hux
        exact ⟨⟨⟨⟨hu2, huB⟩, huC⟩, huP⟩, hu3⟩
      have hmeasYB : MeasurableSet (ball y δ ∩ (Bs \ C)) :=
        isOpen_ball.measurableSet.inter (hBm.diff hCm)
      have hpos : 0 < omega d (ball y δ ∩ (Bs \ C)) := by
        have hmem : (Bs \ C) ∩ ball y δ ∈ 𝓝[Bs \ C] y :=
          inter_mem_nhdsWithin _ (ball_mem_nhds y hδ)
        have := hy _ hmem
        rwa [inter_comm] at this
      intro h0
      have : omega d (refl n ⁻¹' (ball y δ ∩ (Bs \ C))) ≤ omega d G := measure_mono hsub
      rw [omega_preimage_refl n hmeasYB, h0] at this
      exact absurd hpos (not_lt.2 this)
    -- contradiction with maximality
    have : omega d (Bs ∩ C) < omega d (Bs ∩ C) :=
      calc omega d (Bs ∩ C) < omega d (Bs ∩ C) + omega d G :=
            ENNReal.lt_add_right (measure_ne_top _ _) hGpos
        _ ≤ omega d (symm n Bs ∩ C) := hgain
        _ ≤ omega d (Bs ∩ C) := hmax
    exact lt_irrefl _ this
  -- hence `C° ⊆ B` (an open null set is empty)
  have hCB : C ⊆ Bs := by
    rw [← Set.sdiff_eq_empty]
    by_contra hcon
    have hpos := omega_pos_of_isOpen hd1 (hCo.sdiff hBc) (nonempty_iff_ne_empty.2 hcon)
    rw [hclaim] at hpos
    exact lt_irrefl _ hpos
  -- `Cap(e, r − η + ε) ⊆ B_ε` for `0 < η < r`; let `η ↓ 0`
  refine omega_cap_le_of_forall_sub_le hd he (by linarith) hr fun η hη hηr => ?_
  rw [show r + ε - η = (r - η) + ε by ring, ← thick_cap hd he (by linarith) hε.le]
  calc omega d (thick (cap e (r - η)) ε) ≤ omega d (thick Bs ε) :=
        measure_mono (thick_mono ((cap_subset_ocap (by linarith)).trans hCB) le_rfl)
    _ ≤ omega d (thick A ε) := hBM.2 ε hε.le

/-- info: 'Sausage.LevyProof.levy_isoperimetric_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms levy_isoperimetric_proof

/-- info: 'Sausage.LevyProof.levy_isoperimetric_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms levy_isoperimetric_counterexample

end LevyProof

end Sausage
