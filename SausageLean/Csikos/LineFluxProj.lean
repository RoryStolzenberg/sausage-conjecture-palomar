module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

@[expose] public section

/-!
# Oblique projection between hyperplanes, and the area of the unit sphere

Two measure-theoretic facts for the second half of the variational formula behind Csikós 2001,
Theorem 5.1 (turning the section term of the moving-cap derivative into flat walls by integrating
along lines), which the paper uses through the code-contraction lemma, the profile-rate lemma and
the layer-variation lemma.

* **Projection Jacobian.** Projecting the hyperplane `b^⊥` onto the affine hyperplane
  `{⟪·, ν⟫ = c}` along the unit vector `b` multiplies `(n − 1)`-dimensional volume by
  `1 / |⟪b, ν⟫|`: `map_hypGraph_volume` (measure form) and `integral_hypGraph` (integral form,
  for every integrand). The proof computes the volume of the slab piece
  `{w : hypGraph w ∈ S, c ≤ ⟪w, ν⟫ ≤ c + 1}` twice by Fubini, once along `b`-lines (on which the
  projection is constant and the slab cuts an interval of length `1 / |⟪b, ν⟫|`) and once along
  `ν`-lines (on which the projection is a translate inside `ν^⊥`).
* **The sphere constant.** `|S^{n−1}| = n κ_n` with `κ_n = π^{n/2} / Γ(n/2 + 1)`
  (`toSphere_univ_toReal_eq_sphereAreaDim`), and `∫_0^π sin^{n−2} t dt · |S^{n−2}| = |S^{n−1}|`
  (`sinPowInt_mul_sphereAreaDim`), the slicing of the sphere by the height `cos t`.
-/

open MeasureTheory Set Metric
open scoped RealInnerProductSpace Real ENNReal

noncomputable section

namespace Sausage.Csikos

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]

/-- The point of the hyperplane `{⟪·, ν⟫ = c}` reached from `z` along `b`. -/
def hypGraph (b ν : W) (c : ℝ) (z : W) : W := z + ((c - ⟪z, ν⟫) / ⟪b, ν⟫) • b

/-! ### Splitting along a unit vector -/

omit [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] in
theorem unit_ne_zero {v : W} (hv : ‖v‖ = 1) : v ≠ 0 := by
  rintro rfl
  simp at hv

/-- `(z, t) ↦ z + t • v`, the splitting `(ℝ ∙ v)ᗮ × ℝ ≃ W` along a unit vector `v`. -/
def lineSplit {v : W} (hv : ‖v‖ = 1) : ((ℝ ∙ v)ᗮ × ℝ) ≃ₗ[ℝ] W :=
  ((LinearEquiv.refl ℝ (ℝ ∙ v)ᗮ).prodCongr
      (LinearEquiv.toSpanNonzeroSingleton ℝ W v (unit_ne_zero hv))).trans
    (Submodule.prodEquivOfIsCompl _ _ (Submodule.isCompl_orthogonal (ℝ ∙ v)).symm)

omit [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] in
@[simp]
theorem lineSplit_apply {v : W} (hv : ‖v‖ = 1) (z : (ℝ ∙ v)ᗮ) (t : ℝ) :
    lineSplit hv (z, t) = (z : W) + t • v := by
  simp [lineSplit, Submodule.coe_prodEquivOfIsCompl']

/-- The splitting is measure preserving (`‖z + t v‖² = ‖z‖² + t²`). -/
theorem measurePreserving_lineSplit {v : W} (hv : ‖v‖ = 1) :
    MeasurePreserving (lineSplit hv) ((volume : Measure (ℝ ∙ v)ᗮ).prod (volume : Measure ℝ))
      (volume : Measure W) := by
  let f : WithLp 2 ((ℝ ∙ v)ᗮ × ℝ) ≃ₗ[ℝ] W :=
    (WithLp.linearEquiv 2 ℝ ((ℝ ∙ v)ᗮ × ℝ)).trans (lineSplit hv)
  have hvv : ⟪v, v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
  have hf : ∀ x y, ⟪f x, f y⟫ = ⟪x, y⟫ := by
    rintro ⟨a, s⟩ ⟨a', s'⟩
    change ⟪lineSplit hv (a, s), lineSplit hv (a', s')⟫ = _
    rw [WithLp.prod_inner_apply, lineSplit_apply, lineSplit_apply]
    have h1 : ⟪(a : W), v⟫ = 0 :=
      (Submodule.mem_orthogonal_singleton_iff_inner_left).1 a.2
    have h2 : ⟪v, (a' : W)⟫ = 0 :=
      (Submodule.mem_orthogonal_singleton_iff_inner_right).1 a'.2
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, h1, h2, hvv,
      Submodule.coe_inner]
    simp
  have h := ((f.isometryOfInner hf).measurePreserving).comp
    (WithLp.volume_preserving_toLp ((ℝ ∙ v)ᗮ) ℝ)
  convert h using 1
  funext p
  rfl

/-! ### The projection Jacobian -/

omit [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] in
theorem continuous_hypGraph (b ν : W) (c : ℝ) : Continuous (hypGraph b ν c) := by
  unfold hypGraph
  fun_prop

omit [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] in
/-- The projection is constant along `b`-lines. -/
theorem hypGraph_add_smul {b ν : W} (hβ : ⟪b, ν⟫ ≠ 0) (c : ℝ) (w : W) (t : ℝ) :
    hypGraph b ν c (w + t • b) = hypGraph b ν c w := by
  unfold hypGraph
  rw [inner_add_left, inner_smul_left, add_assoc, ← add_smul]
  congr 2
  simp only [RCLike.conj_to_real]
  field_simp
  ring

omit [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] in
/-- Along a `ν`-line the projection is a translate inside `ν^⊥`:
`hypGraph (l + s ν) = c ν + l + ((c − s)/β)(b − β ν)` for `l ⊥ ν`. -/
theorem hypGraph_add_smul_normal {b ν : W} (hν : ‖ν‖ = 1) (hβ : ⟪b, ν⟫ ≠ 0) (c : ℝ) {l : W}
    (hl : ⟪l, ν⟫ = 0) (s : ℝ) :
    hypGraph b ν c (l + s • ν) =
      c • ν + (l + ((c - s) / ⟪b, ν⟫) • (b - ⟪b, ν⟫ • ν)) := by
  have hνν : ⟪ν, ν⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hν, one_pow]
  unfold hypGraph
  rw [inner_add_left, inner_smul_left, hl, hνν, smul_sub, smul_smul,
    div_mul_cancel₀ _ hβ]
  simp only [RCLike.conj_to_real, zero_add, mul_one]
  module

/-- The orthogonal component in `(ℝ ∙ b)ᗮ`, a continuous left inverse of the projection. -/
def perpPart {b : W} (hb : ‖b‖ = 1) (w : W) : (ℝ ∙ b)ᗮ :=
  ⟨w - ⟪b, w⟫ • b, by
    have hbb : ⟪b, b⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hb, one_pow]
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, inner_smul_right,
      hbb, mul_one, sub_self]⟩

omit [FiniteDimensional ℝ W] in
theorem measurableEmbedding_hypGraph {b ν : W} (hb : ‖b‖ = 1) (c : ℝ) :
    MeasurableEmbedding (fun z : (ℝ ∙ b)ᗮ => hypGraph b ν c (z : W)) := by
  refine (Function.LeftInverse.isClosedEmbedding (f := perpPart hb) ?_ ?_
    ((continuous_hypGraph b ν c).comp continuous_subtype_val)).measurableEmbedding
  · intro z
    have hbz : ⟪b, (z : W)⟫ = 0 := (Submodule.mem_orthogonal_singleton_iff_inner_right).1 z.2
    apply Subtype.ext
    simp [perpPart, hypGraph, inner_add_right, inner_smul_right, hbz, hb]
  · unfold perpPart
    exact Continuous.subtype_mk (by fun_prop) _

theorem measurableEmbedding_const_add_coe (K : Submodule ℝ W) (o : W) :
    MeasurableEmbedding (fun k : K => o + (k : W)) :=
  (Isometry.of_dist_eq fun k k' => by simp [dist_eq_norm]).isClosedEmbedding.measurableEmbedding

/-- **Projection Jacobian (measure form).** Projecting `b^⊥` along the unit vector `b` onto the
affine hyperplane `{⟪·, ν⟫ = c}` pushes Lebesgue measure of `b^⊥` forward to `|⟪b, ν⟫|` times
the hyperplane's own Lebesgue measure. -/
theorem map_hypGraph_volume {b ν : W} (hb : ‖b‖ = 1) (hν : ‖ν‖ = 1) (hβ : ⟪b, ν⟫ ≠ 0) (c : ℝ) :
    Measure.map (fun z : (ℝ ∙ b)ᗮ => hypGraph b ν c (z : W)) volume =
      ENNReal.ofReal |⟪b, ν⟫| • Measure.map (fun l : (ℝ ∙ ν)ᗮ => c • ν + (l : W)) volume := by
  have hνν : ⟪ν, ν⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hν, one_pow]
  ext S hS
  rw [(measurableEmbedding_hypGraph hb c).map_apply, Measure.smul_apply,
    (measurableEmbedding_const_add_coe _ _).map_apply, smul_eq_mul]
  -- The slab piece `T` over `S`, measured along `b`-lines and along `ν`-lines.
  set T : Set W := hypGraph b ν c ⁻¹' S ∩ (fun w => ⟪w, ν⟫) ⁻¹' Icc c (c + 1) with hT
  have hTm : MeasurableSet T :=
    ((continuous_hypGraph b ν c).measurable hS).inter
      ((continuous_id.inner continuous_const).measurable measurableSet_Icc)
  have hTb : volume T = ENNReal.ofReal |⟪b, ν⟫⁻¹| *
      volume ((fun z : (ℝ ∙ b)ᗮ => hypGraph b ν c (z : W)) ⁻¹' S) := by
    rw [← (measurePreserving_lineSplit hb).measure_preimage hTm.nullMeasurableSet,
      Measure.prod_apply (hTm.preimage (measurePreserving_lineSplit hb).measurable),
      ← lintegral_indicator_const ((measurableEmbedding_hypGraph hb c).measurable hS)]
    refine lintegral_congr fun z => ?_
    by_cases hz : hypGraph b ν c (z : W) ∈ S
    · rw [indicator_of_mem (show z ∈ (fun z : (ℝ ∙ b)ᗮ => hypGraph b ν c (z : W)) ⁻¹' S from hz)]
      have hslice : (fun t => (z, t)) ⁻¹' (lineSplit hb ⁻¹' T) =
          (fun t => ⟪b, ν⟫ * t) ⁻¹' ((fun x => ⟪(z : W), ν⟫ + x) ⁻¹' Icc c (c + 1)) := by
        ext t
        simp only [hT, mem_preimage, mem_inter_iff, lineSplit_apply, hypGraph_add_smul hβ,
          inner_add_left, inner_smul_left, mem_Icc]
        simp only [hz, true_and, RCLike.conj_to_real]
        constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
      rw [hslice, Real.volume_preimage_mul_left hβ, measure_preimage_add, Real.volume_Icc]
      simp
    · rw [indicator_of_notMem
        (show z ∉ (fun z : (ℝ ∙ b)ᗮ => hypGraph b ν c (z : W)) ⁻¹' S from hz)]
      have hslice : (fun t => (z, t)) ⁻¹' (lineSplit hb ⁻¹' T) = ∅ := by
        ext t
        simp [hT, hypGraph_add_smul hβ, hz]
      rw [hslice, measure_empty]
  have hTν : volume T = volume ((fun l : (ℝ ∙ ν)ᗮ => c • ν + (l : W)) ⁻¹' S) := by
    rw [← (measurePreserving_lineSplit hν).measure_preimage hTm.nullMeasurableSet,
      Measure.prod_apply_symm (hTm.preimage (measurePreserving_lineSplit hν).measurable)]
    have hu : b - ⟪b, ν⟫ • ν ∈ (ℝ ∙ ν)ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, inner_smul_right,
        hνν, mul_one, real_inner_comm, sub_self]
    let u : (ℝ ∙ ν)ᗮ := ⟨b - ⟪b, ν⟫ • ν, hu⟩
    have hslice : ∀ s, volume ((fun l => (l, s)) ⁻¹' (lineSplit hν ⁻¹' T)) =
        (Icc c (c + 1)).indicator
          (fun _ => volume ((fun l : (ℝ ∙ ν)ᗮ => c • ν + (l : W)) ⁻¹' S)) s := by
      intro s
      by_cases hs : s ∈ Icc c (c + 1)
      · rw [indicator_of_mem hs]
        have h1 : (fun l => (l, s)) ⁻¹' (lineSplit hν ⁻¹' T) =
            (fun l => l + ((c - s) / ⟪b, ν⟫) • u) ⁻¹'
              ((fun l : (ℝ ∙ ν)ᗮ => c • ν + (l : W)) ⁻¹' S) := by
          ext l
          have hl : ⟪(l : W), ν⟫ = 0 :=
            (Submodule.mem_orthogonal_singleton_iff_inner_left).1 l.2
          simp only [hT, mem_preimage, mem_inter_iff, lineSplit_apply,
            hypGraph_add_smul_normal hν hβ c hl, inner_add_left, inner_smul_left, hl, hνν]
          simp [hs, u]
        rw [h1, measure_preimage_add_right]
      · rw [indicator_of_notMem hs]
        have h1 : (fun l => (l, s)) ⁻¹' (lineSplit hν ⁻¹' T) = ∅ := by
          ext l
          have hl : ⟪(l : W), ν⟫ = 0 :=
            (Submodule.mem_orthogonal_singleton_iff_inner_left).1 l.2
          simp only [mem_Icc, not_and, not_le] at hs
          simp only [hT, mem_preimage, mem_inter_iff, lineSplit_apply, inner_add_left,
            inner_smul_left, hl, hνν, RCLike.conj_to_real, mul_one, zero_add, mem_Icc,
            mem_empty_iff_false, iff_false, not_and, not_le]
          exact fun _ => hs
        rw [h1, measure_empty]
    simp_rw [hslice]
    rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc]
    simp
  rw [← hTν, hTb, ← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), ← abs_mul,
    mul_inv_cancel₀ hβ, abs_one, ENNReal.ofReal_one, one_mul]

/-- **Projection Jacobian (integral form)**, for every integrand `F` (no integrability
hypothesis: both sides are Bochner integrals through measurable embeddings). -/
theorem integral_hypGraph {b ν : W} (hb : ‖b‖ = 1) (hν : ‖ν‖ = 1) (hβ : ⟪b, ν⟫ ≠ 0) (c : ℝ)
    (F : W → ℝ) :
    ∫ z : (ℝ ∙ b)ᗮ, F (hypGraph b ν c (z : W)) =
      |⟪b, ν⟫| * ∫ l : (ℝ ∙ ν)ᗮ, F (c • ν + (l : W)) := by
  have h1 := (measurableEmbedding_hypGraph (ν := ν) hb c).integral_map (μ := volume) F
  have h2 := (measurableEmbedding_const_add_coe (ℝ ∙ ν)ᗮ (c • ν)).integral_map (μ := volume) F
  rw [map_hypGraph_volume hb hν hβ c, integral_smul_measure, h2,
    ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul] at h1
  exact h1.symm

/-! ### The area of the unit sphere -/

/-- `Z_n = ∫_0^π sin^{n−2}`. -/
def sinPowInt (n : ℕ) : ℝ := ∫ t in (0 : ℝ)..π, Real.sin t ^ (n - 2)

/-- `|S^{n−1}| = n κ_n`, the unnormalised area of the unit sphere of `ℝ^n`. -/
def sphereAreaDim (n : ℕ) : ℝ := n * (√π ^ n / Real.Gamma (n / 2 + 1))

theorem toSphere_univ_toReal_eq_sphereAreaDim [Nontrivial W] :
    ((volume : Measure W).toSphere univ).toReal = sphereAreaDim (Module.finrank ℝ W) := by
  rw [Measure.toSphere_apply_univ, InnerProductSpace.volume_ball, ENNReal.ofReal_one, one_pow,
    one_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal]
  · rfl
  · exact div_nonneg (pow_nonneg (Real.sqrt_nonneg _) _)
      (Real.Gamma_pos_of_pos (by positivity)).le

/-- `|S^{n+1}| = (2π / n) |S^{n−1}|` for `n ≥ 1`. -/
theorem sphereAreaDim_add_two {n : ℕ} (hn : n ≠ 0) :
    sphereAreaDim (n + 2) = 2 * π / n * sphereAreaDim n := by
  have hG : 0 < Real.Gamma ((n : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  unfold sphereAreaDim
  push_cast
  rw [show ((n : ℝ) + 2) / 2 + 1 = ((n : ℝ) / 2 + 1) + 1 by ring,
    Real.Gamma_add_one (by positivity), pow_add, Real.sq_sqrt Real.pi_pos.le]
  field_simp

/-- Wallis's recursion `Z_{m+4} = ((m + 1)/(m + 2)) Z_{m+2}`. -/
theorem sinPowInt_add_four (m : ℕ) :
    sinPowInt (m + 4) = ((m : ℝ) + 1) / ((m : ℝ) + 2) * sinPowInt (m + 2) := by
  unfold sinPowInt
  rw [show m + 4 - 2 = m + 2 by omega, show m + 2 - 2 = m by omega, integral_sin_pow]
  simp

theorem sinPowInt_mul_sphereAreaDim {n : ℕ} (hn : 2 ≤ n) :
    sinPowInt n * sphereAreaDim (n - 1) = sphereAreaDim n := by
  have hS1 : sphereAreaDim 1 = 2 := by
    simp only [sphereAreaDim, Nat.cast_one, pow_one, one_mul]
    rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    field_simp [Real.sqrt_pos.2 Real.pi_pos]
  have hS2 : sphereAreaDim 2 = 2 * π := by
    norm_num [sphereAreaDim, Real.Gamma_two, Real.sq_sqrt Real.pi_pos.le]
  have key : ∀ m : ℕ, sinPowInt (m + 2) * sphereAreaDim (m + 1) = sphereAreaDim (m + 2) ∧
      sinPowInt (m + 3) * sphereAreaDim (m + 2) = sphereAreaDim (m + 3) := by
    intro m
    induction m with
    | zero =>
      refine ⟨?_, ?_⟩
      · rw [hS1, hS2]
        simp [sinPowInt]
        ring
      · rw [show (0 : ℕ) + 3 = 1 + 2 by rfl, sphereAreaDim_add_two one_ne_zero, hS1, hS2]
        norm_num [sinPowInt, integral_sin]
        ring
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [show k + 1 + 3 = (k + 2) + 2 by omega, show k + 1 + 2 = (k + 1) + 2 by omega,
        show (k + 2) + 2 = k + 4 by omega, sinPowInt_add_four, sphereAreaDim_add_two (by omega),
        show k + 4 = (k + 2) + 2 by omega, sphereAreaDim_add_two (by omega), ← ih.1]
      push_cast
      field_simp
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show 2 + m = m + 2 by omega, show m + 2 - 1 = m + 1 by omega]
  exact (key m).1

end Sausage.Csikos
