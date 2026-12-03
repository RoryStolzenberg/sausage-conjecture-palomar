module

public import SausageLean.Small.Layer
public import SausageLean.Simplex.Defs

@[expose] public section

/-!
# The base cases of the recursion: one point

`F_n^1(t) = 1 − C_n(arccos t)` for `n ≥ 2` and `−1 ≤ t ≤ 1`, and `F_1^1(t) = 1/2` for
`−1 ≤ t < 1` (the paper, before the simplex recursion: "For `k = 1` it does not
depend on `ρ`"). On `S^0 = {±ξ}` the measure gives each point mass `1/2` (the paper's convention),
which is proved here from the invariance of `ω` under `v ↦ −v`.
-/

namespace Sausage.Simplex

open MeasureTheory Set Metric InnerProductGeometry Real
open scoped RealInnerProductSpace Real

/-- For a unit `ξ` and `v` on the sphere, `⟨v, ξ⟩ ≤ t ↔ arccos t ≤ ∠(v, ξ)` (`t ∈ [−1, 1]`). -/
theorem inner_le_iff_arccos_le_angle {n : ℕ} {ξ : E n} (hξ : ‖ξ‖ = 1) (v : sphere (0 : E n) 1)
    {t : ℝ} (ht1 : -1 ≤ t) (ht2 : t ≤ 1) :
    ⟪(v : E n), ξ⟫ ≤ t ↔ Real.arccos t ≤ angle (v : E n) ξ := by
  have hv : ‖(v : E n)‖ = 1 := norm_eq_of_mem_sphere v
  simp only [angle, hv, hξ, mul_one, div_one]
  constructor
  · intro h; exact Real.arccos_le_arccos h
  · intro h
    by_contra hlt
    push_neg at hlt
    have h1 : ⟪(v : E n), ξ⟫ ≤ 1 := by
      calc ⟪(v : E n), ξ⟫ ≤ ‖(v : E n)‖ * ‖ξ‖ := real_inner_le_norm _ _
        _ = 1 := by rw [hv, hξ, mul_one]
    have := Real.arccos_lt_arccos ht1 hlt h1
    linarith

/-- **`k = 1`, `n ≥ 2`**: `F(t) = 1 − C_n(arccos t)` for `t ∈ [−1, 1]`. -/
theorem simplexF_one {n : ℕ} (hn : 2 ≤ n) {ξ : Fin 1 → E n} (hξ : ∀ i, ‖ξ i‖ = 1) {t : ℝ}
    (ht1 : -1 ≤ t) (ht2 : t ≤ 1) : simplexF ξ t = 1 - capMeasure n (Real.arccos t) := by
  have hn1 : 1 ≤ n := by omega
  set x := Real.arccos t with hx
  have hx0 : 0 ≤ x := Real.arccos_nonneg t
  have hxπ : x ≤ π := Real.arccos_le_pi t
  have hu : ‖ξ 0‖ = 1 := hξ 0
  -- the set is `{∠(v, ξ) ≥ x} = {∠ < x}ᶜ`, and `{∠ < x}` has the cap's measure
  have hset : simplexSet ξ t = {v : sphere (0 : E n) 1 | angle (v : E n) (ξ 0) < x}ᶜ := by
    ext v
    simp only [simplexSet, mem_ofPred_eq, mem_compl_iff, not_lt, Fin.forall_fin_one]
    exact inner_le_iff_arccos_le_angle hu v ht1 ht2
  have hang : Measurable fun v : sphere (0 : E n) 1 => angle (v : E n) (ξ 0) := by
    have : Measurable fun y : E n => angle y (ξ 0) := by unfold angle; fun_prop
    exact this.comp measurable_subtype_coe
  have hlt : MeasurableSet {v : sphere (0 : E n) 1 | angle (v : E n) (ξ 0) < x} :=
    measurableSet_lt hang measurable_const
  have heq : MeasurableSet {v : sphere (0 : E n) 1 | angle (v : E n) (ξ 0) = x} :=
    measurableSet_eq_fun hang measurable_const
  have hcap : cap (ξ 0) x = {v : sphere (0 : E n) 1 | angle (v : E n) (ξ 0) < x} ∪
      {v : sphere (0 : E n) 1 | angle (v : E n) (ξ 0) = x} := by
    ext v
    simp only [cap, mem_ofPred_eq, mem_union, le_iff_lt_or_eq]
  have hdisj : Disjoint {v : sphere (0 : E n) 1 | angle (v : E n) (ξ 0) < x}
      {v : sphere (0 : E n) 1 | angle (v : E n) (ξ 0) = x} := by
    rw [Set.disjoint_left]
    intro v hv hv'
    simp only [mem_ofPred_eq] at hv hv'
    linarith
  have hnull : (omega n).real {v : sphere (0 : E n) 1 | angle (v : E n) (ξ 0) = x} = 0 := by
    rw [measureReal_def, omega_angle_eq_null hn hu hx0 hxπ, ENNReal.toReal_zero]
  have hltm : (omega n).real {v : sphere (0 : E n) 1 | angle (v : E n) (ξ 0) < x} =
      capMeasure n x := by
    have := omega_cap hn hu hx0 hxπ
    rw [hcap, measureReal_union hdisj heq, hnull, add_zero] at this
    exact this
  rw [simplexF, hset, measureReal_compl hlt, omega_real_univ hn1, hltm]

/-- The unit sphere of `E 1` is `{ξ, −ξ}` for any unit `ξ`. -/
theorem eq_or_eq_neg_of_mem_sphere_one {ξ : E 1} (hξ : ‖ξ‖ = 1) (v : sphere (0 : E 1) 1) :
    (v : E 1) = ξ ∨ (v : E 1) = -ξ := by
  have hξ0 : ξ ≠ 0 := by rintro rfl; simp at hξ
  have hfr : Module.finrank ℝ (E 1) = 1 := by rw [finrank_euclideanSpace_fin]
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' ξ hξ0).1 hfr (v : E 1)
  have hnorm : ‖(v : E 1)‖ = 1 := norm_eq_of_mem_sphere v
  rw [← hc, norm_smul, hξ, mul_one, Real.norm_eq_abs] at hnorm
  rcases abs_eq (zero_le_one) |>.1 hnorm with h | h
  · left; rw [← hc, h, one_smul]
  · right; rw [← hc, h, neg_one_smul]

/-- On `S^0`, each of the two points has measure `1/2`. -/
theorem omega_one_singleton {ξ : E 1} (hξ : ‖ξ‖ = 1) :
    (omega 1).real {(⟨ξ, by simpa [mem_sphere_zero_iff_norm] using hξ⟩ : sphere (0 : E 1) 1)} =
      1 / 2 := by
  set a : sphere (0 : E 1) 1 := ⟨ξ, by simpa [mem_sphere_zero_iff_norm] using hξ⟩ with ha
  set b : sphere (0 : E 1) 1 := ⟨-ξ, by simpa [mem_sphere_zero_iff_norm] using hξ⟩ with hb
  have hab : a ≠ b := by
    intro h
    have h' : ξ = -ξ := congrArg Subtype.val h
    have : ξ = 0 := by
      have h2 : (2 : ℝ) • ξ = 0 := by rw [two_smul]; nth_rewrite 2 [h']; simp
      simpa using h2
    rw [this] at hξ; simp at hξ
  -- the negation isometry swaps `a` and `b`
  set N : E 1 ≃ₗᵢ[ℝ] E 1 := LinearIsometryEquiv.neg ℝ with hN
  have hmap := omega_map_linearIsometryEquiv N
  set F : sphere (0 : E 1) 1 → sphere (0 : E 1) 1 := fun u => ⟨N u, by simp⟩ with hF
  have hFm : Measurable F := ((N.continuous.comp continuous_subtype_val).subtype_mk _).measurable
  have hNu : ∀ u : E 1, N u = -u := fun u => rfl
  have hpre : F ⁻¹' {a} = {b} := by
    ext u
    simp only [mem_preimage, mem_singleton_iff, hF, ha, hb, Subtype.ext_iff, hNu]
    exact neg_eq_iff_eq_neg
  have hswap : (omega 1).real {a} = (omega 1).real {b} := by
    have h := Measure.map_apply (μ := omega 1) hFm (measurableSet_singleton a)
    rw [hmap, hpre] at h
    rw [measureReal_def, measureReal_def, h]
  -- the sphere is `{a, b}`
  have huniv : (univ : Set (sphere (0 : E 1) 1)) = {a} ∪ {b} := by
    ext u
    simp only [mem_univ, mem_union, mem_singleton_iff, true_iff]
    rcases eq_or_eq_neg_of_mem_sphere_one hξ u with h | h
    · left; exact Subtype.ext h
    · right; exact Subtype.ext h
  have htot : (omega 1).real {a} + (omega 1).real {b} = 1 := by
    rw [← measureReal_union (disjoint_singleton.2 hab) (measurableSet_singleton b), ← huniv,
      omega_real_univ le_rfl]
  linarith

/-- **`n = 1`**: `F_1^1(t) = 1/2` for `−1 ≤ t < 1`. -/
theorem simplexF_one_one {ξ : Fin 1 → E 1} (hξ : ∀ i, ‖ξ i‖ = 1) {t : ℝ} (ht1 : -1 ≤ t)
    (ht2 : t < 1) : simplexF ξ t = 1 / 2 := by
  have hu : ‖ξ 0‖ = 1 := hξ 0
  have hset : simplexSet ξ t =
      {(⟨-ξ 0, by simpa [mem_sphere_zero_iff_norm] using hu⟩ : sphere (0 : E 1) 1)} := by
    ext v
    simp only [simplexSet, mem_ofPred_eq, mem_singleton_iff, Fin.forall_fin_one]
    have hself : ⟪ξ 0, ξ 0⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
    rcases eq_or_eq_neg_of_mem_sphere_one hu v with h | h
    · rw [h, hself]
      constructor
      · intro h'; linarith
      · intro h'
        have := congrArg Subtype.val h'
        simp only at this
        rw [h] at this
        have h2 : (2 : ℝ) • ξ 0 = 0 := by rw [two_smul]; nth_rewrite 1 [this]; simp
        have : ξ 0 = 0 := by simpa using h2
        rw [this] at hu; simp at hu
    · rw [h, inner_neg_left, hself]
      constructor
      · intro _; exact Subtype.ext h
      · intro _; linarith
  rw [simplexF, hset]
  have := omega_one_singleton (ξ := -ξ 0) (by rw [norm_neg]; exact hu)
  convert this using 2

end Sausage.Simplex
