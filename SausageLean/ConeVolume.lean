module

public import SausageLean.GeodesicPolar

@[expose] public section

/-!
# Volumes of cones over a hyperplane set and of star sets (the two volume elements of the near/far split)

The near/far split uses: "for `x ∈ F_a`, `dΩ = ℓ w^{−d/2} dA` and the cone over `dA`
to radius `r` has volume `r^d dΩ/d`". Stated here as two measure identities, both proved without a
Jacobian: the cone by slicing (Fubini along the orthogonal splitting `ℝ × η^⊥ ≃ E d`, which is
measure preserving, and the scaling law `vol(s • S) = s^{d−1} vol(S)` on `η^⊥`), the star set by
Mathlib's polar coordinates (`lintegral_eq_lintegral_toSphere`).

* `coneSet c η ℓ S r` — the cone with apex `c` over the set `ℓ η + S` of the hyperplane at
  height `ℓ` (`S ⊆ η^⊥`), each ray truncated at the fraction `r(p) ∈ [0, 1]` of its length:
  `{c + t (ℓ η + p) : p ∈ S, 0 < t ≤ r(p)}`. **`vol = (ℓ/d) ∫_S r(p)^d dA(p)`**
  (`volume_coneSet`): with `r ≡ 1` the pyramid `ℓ · A(S)/d`; with `r(p) = (ℓ² + |p|²)^{−1/2}`
  the part of the pyramid inside the unit ball, `(ℓ/d) ∫_S (ℓ² + |p|²)^{−d/2} dA`.
* `starSet c η hη f` — `{x : ‖x − c‖ ≤ f(x − c / ‖x − c‖)}`, the star set about `c` with radial
  profile `f ≥ 0` on the sphere. **`vol = κ_d ∫ f^d dω`** (`volume_starSet`), the polar formula
  for a measurable star set (`Polar.lean`'s `volume_eq_kappa_mul_integral_radial_pow` is the
  compact convex case).
-/

open MeasureTheory Metric Set InnerProductGeometry
open scoped RealInnerProductSpace Real ENNReal Pointwise

noncomputable section

namespace Sausage

variable {d : ℕ}

/-! ### The orthogonal splitting is measure preserving -/

theorem ne_zero_of_norm_eq_one {η : E d} (hη : ‖η‖ = 1) : η ≠ 0 := by
  rintro rfl; simp at hη

/-- For a unit pole the splitting `(t, y) ↦ t η + y` carries `volume ⊗ volume` to `volume` exactly
(`‖t η + y‖² = t² + ‖y‖²`, so it is a linear isometry from `WithLp 2 (ℝ × η^⊥)`, and
`WithLp.volume_preserving_toLp`). -/
theorem measurePreserving_splitEquiv {η : E d} (hη : ‖η‖ = 1) :
    MeasurePreserving (splitEquiv η (ne_zero_of_norm_eq_one hη))
      ((volume : Measure ℝ).prod (volume : Measure (ℝ ∙ η)ᗮ)) (volume : Measure (E d)) := by
  set hη0 := ne_zero_of_norm_eq_one hη
  let f : WithLp 2 (ℝ × (ℝ ∙ η)ᗮ) ≃ₗ[ℝ] E d :=
    (WithLp.linearEquiv 2 ℝ (ℝ × (ℝ ∙ η)ᗮ)).trans (splitEquiv η hη0).toLinearEquiv
  have hf : ∀ x y, ⟪f x, f y⟫ = ⟪x, y⟫ := by
    rintro ⟨t, a⟩ ⟨s, b⟩
    change ⟪splitEquiv η hη0 (t, a), splitEquiv η hη0 (s, b)⟫ = _
    rw [WithLp.prod_inner_apply, splitEquiv_apply, splitEquiv_apply]
    have ha : ⟪(a : E d), η⟫ = 0 := by rw [real_inner_comm]; exact inner_orthogonal_singleton a
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      inner_orthogonal_singleton, ha, real_inner_self_eq_norm_sq, hη,
      Submodule.coe_inner, RCLike.inner_apply, conj_trivial]
    ring
  have h := ((f.isometryOfInner hf).measurePreserving).comp
    (WithLp.volume_preserving_toLp ℝ (ℝ ∙ η)ᗮ)
  convert h using 1
  funext p
  rfl

/-- `finrank η^⊥ = d − 1` for a nonzero `η` in `E d`, `d ≥ 1`. -/
theorem finrank_orthogonal_singleton (hd : 1 ≤ d) {η : E d} (hη : η ≠ 0) :
    Module.finrank ℝ (ℝ ∙ η)ᗮ = d - 1 := by
  have : Fact (Module.finrank ℝ (E d) = (d - 1) + 1) :=
    ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
  exact Submodule.finrank_orthogonal_span_singleton hη

/-! ### Cones over a hyperplane set -/

/-- `∫⁻_{(0, a]} r^n dr = a^{n+1}/(n+1)`. -/
private lemma aux_cv_lintegral_Ioc_pow (n : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    ∫⁻ r in Ioc (0 : ℝ) a, ENNReal.ofReal (r ^ n) = ENNReal.ofReal (a ^ (n + 1) / (n + 1)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((continuous_pow n).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    ((ae_restrict_iff' measurableSet_Ioc).2
      (Filter.Eventually.of_forall fun r hr => pow_nonneg hr.1.le n)),
    ← intervalIntegral.integral_of_le ha, integral_pow]
  simp


/-- The cone with apex `c` over `ℓ η + S` (`S ⊆ η^⊥`), each ray truncated at the fraction
`r p` of its length: `{c + t (ℓ η + p) : p ∈ S, 0 < t ≤ r p}`. -/
def coneSet (c η : E d) (ℓ : ℝ) (S : Set (ℝ ∙ η)ᗮ) (r : (ℝ ∙ η)ᗮ → ℝ) : Set (E d) :=
  {x | ∃ p ∈ S, ∃ t : ℝ, 0 < t ∧ t ≤ r p ∧ x = c + t • (ℓ • η + (p : E d))}

theorem coneSet_mono {c η : E d} {ℓ : ℝ} {S S' : Set (ℝ ∙ η)ᗮ} (hS : S ⊆ S')
    {r r' : (ℝ ∙ η)ᗮ → ℝ} (hr : ∀ p ∈ S, r p ≤ r' p) :
    coneSet c η ℓ S r ⊆ coneSet c η ℓ S' r' := by
  rintro x ⟨p, hp, t, ht0, htr, rfl⟩
  exact ⟨p, hS hp, t, ht0, htr.trans (hr p hp), rfl⟩

/-- The cone in the coordinates `(height, η^⊥-part)` of the splitting: `(s, y)` lies in it iff
`s > 0` and the ray through `s η + y` meets the hyperplane at height `ℓ` in `ℓ η + p`,
`p = (ℓ/s) y ∈ S`, at a fraction `s/ℓ ≤ r p` of its length. -/
private def aux_cv_T (η : E d) (ℓ : ℝ) (S : Set (ℝ ∙ η)ᗮ) (r : (ℝ ∙ η)ᗮ → ℝ) :
    Set (ℝ × (ℝ ∙ η)ᗮ) :=
  {q | 0 < q.1 ∧ (ℓ / q.1) • q.2 ∈ S ∧ q.1 / ℓ ≤ r ((ℓ / q.1) • q.2)}

private lemma aux_cv_measurableSet_T (η : E d) (ℓ : ℝ) {S : Set (ℝ ∙ η)ᗮ} (hS : MeasurableSet S)
    {r : (ℝ ∙ η)ᗮ → ℝ} (hr : Measurable r) : MeasurableSet (aux_cv_T η ℓ S r) := by
  have hg : Measurable fun q : ℝ × (ℝ ∙ η)ᗮ => (ℓ / q.1) • q.2 :=
    (measurable_const.div measurable_fst).smul measurable_snd
  exact (measurableSet_lt measurable_const measurable_fst).inter
    ((hS.preimage hg).inter (measurableSet_le (measurable_fst.div_const ℓ) (hr.comp hg)))

private lemma aux_cv_mem_T {η : E d} (hη0 : η ≠ 0) {ℓ : ℝ} (hℓ : 0 < ℓ) (S : Set (ℝ ∙ η)ᗮ)
    (r : (ℝ ∙ η)ᗮ → ℝ) (q : ℝ × (ℝ ∙ η)ᗮ) :
    (∃ p ∈ S, ∃ t : ℝ, 0 < t ∧ t ≤ r p ∧ splitEquiv η hη0 q = t • (ℓ • η + (p : E d))) ↔
      q ∈ aux_cv_T η ℓ S r := by
  constructor
  · rintro ⟨p, hp, t, ht, htr, h⟩
    have hq : q = (t * ℓ, t • p) := by
      apply (splitEquiv η hη0).injective
      rw [h, splitEquiv_apply, Submodule.coe_smul, smul_add, smul_smul]
    subst hq
    have h1 : ℓ / (t * ℓ) * t = 1 := by field_simp
    refine ⟨mul_pos ht hℓ, ?_, ?_⟩
    · simp only
      rwa [smul_smul, h1, one_smul]
    · simp only
      rw [smul_smul, h1, one_smul, mul_div_cancel_right₀ _ hℓ.ne']
      exact htr
  · rintro ⟨h0, hS', hr'⟩
    refine ⟨_, hS', q.1 / ℓ, div_pos h0 hℓ, hr', ?_⟩
    rw [splitEquiv_apply, Submodule.coe_smul, smul_add, smul_smul, smul_smul,
      div_mul_cancel₀ _ hℓ.ne', show q.1 / ℓ * (ℓ / q.1) = 1 by field_simp, one_smul]

/-- The cone is the translate by `c` of the image of `aux_cv_T` under the splitting. -/
private lemma aux_cv_coneSet_eq (c : E d) {η : E d} (hη0 : η ≠ 0) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (S : Set (ℝ ∙ η)ᗮ) (r : (ℝ ∙ η)ᗮ → ℝ) :
    coneSet c η ℓ S r =
      (fun x => x + -c) ⁻¹' ((splitEquiv η hη0).symm ⁻¹' aux_cv_T η ℓ S r) := by
  ext x
  rw [mem_preimage, mem_preimage, ← aux_cv_mem_T hη0 hℓ, ContinuousLinearEquiv.apply_symm_apply]
  have key : ∀ w : E d, x = c + w ↔ x + -c = w := fun w => by
    constructor
    · rintro rfl; abel
    · rintro rfl; abel
  simp only [coneSet, mem_ofPred_eq, key]

theorem measurableSet_coneSet (c : E d) {η : E d} (hη : ‖η‖ = 1) {ℓ : ℝ} (hℓ : 0 < ℓ)
    {S : Set (ℝ ∙ η)ᗮ} (hS : MeasurableSet S) {r : (ℝ ∙ η)ᗮ → ℝ} (hr : Measurable r) :
    MeasurableSet (coneSet c η ℓ S r) := by
  rw [aux_cv_coneSet_eq c (ne_zero_of_norm_eq_one hη) hℓ S r]
  exact ((aux_cv_measurableSet_T η ℓ hS hr).preimage
    (splitEquiv η _).symm.continuous.measurable).preimage (measurable_add_const _)

/-- **The cone volume** `vol(coneSet) = (ℓ/d) ∫_S r(p)^d dA(p)` for `0 ≤ r ≤ 1` on `S` (`d ≥ 1`,
`ℓ > 0`): slice at height `s ∈ (0, ℓ]` — the slice is `(s/ℓ) • {p ∈ S : s/ℓ ≤ r p}`, of measure
`(s/ℓ)^{d−1} vol{p ∈ S : s/ℓ ≤ r p}` — and integrate, swapping the order. -/
theorem volume_coneSet (hd : 1 ≤ d) (c : E d) {η : E d} (hη : ‖η‖ = 1) {ℓ : ℝ} (hℓ : 0 < ℓ)
    {S : Set (ℝ ∙ η)ᗮ} (hS : MeasurableSet S) {r : (ℝ ∙ η)ᗮ → ℝ} (hr : Measurable r)
    (hr0 : ∀ p ∈ S, 0 ≤ r p) (hr1 : ∀ p ∈ S, r p ≤ 1) :
    volume.real (coneSet c η ℓ S r) = ℓ / d * ∫ p in S, r p ^ d := by
  -- `hr1` is not used: for `p ∈ S` the ray stops at height `ℓ r p`, whatever its size.
  have hη0 := ne_zero_of_norm_eq_one hη
  have hT := aux_cv_measurableSet_T η ℓ hS hr
  have hfr := finrank_orthogonal_singleton hd hη0
  have hcast : ((d - 1 : ℕ) : ℝ) + 1 = d := by exact_mod_cast Nat.sub_add_cancel hd
  -- the cone has the product measure of `aux_cv_T`
  have h1 : volume (coneSet c η ℓ S r) =
      ((volume : Measure ℝ).prod (volume : Measure (ℝ ∙ η)ᗮ)) (aux_cv_T η ℓ S r) := by
    rw [aux_cv_coneSet_eq c hη0 hℓ S r, measure_preimage_add_right,
      ← (measurePreserving_splitEquiv hη).measure_preimage
        (hT.preimage (splitEquiv η hη0).symm.continuous.measurable).nullMeasurableSet]
    congr 1
    ext q
    simp
  -- the slice at height `s > 0` is `(s/ℓ) • {p ∈ S : s/ℓ ≤ r p}`
  have hsec : ∀ s : ℝ, volume (Prod.mk s ⁻¹' aux_cv_T η ℓ S r) = (Ioi (0 : ℝ)).indicator
      (fun s => ENNReal.ofReal ((s / ℓ) ^ (d - 1)) * volume ({p | s / ℓ ≤ r p} ∩ S)) s := by
    intro s
    by_cases hs : 0 < s
    · rw [indicator_of_mem (show s ∈ Ioi (0 : ℝ) from hs)]
      have he : Prod.mk s ⁻¹' aux_cv_T η ℓ S r = (s / ℓ) • ({p | s / ℓ ≤ r p} ∩ S) := by
        ext y
        rw [mem_smul_set_iff_inv_smul_mem₀ (div_pos hs hℓ).ne', inv_div]
        simp only [mem_preimage, aux_cv_T, mem_ofPred_eq, mem_inter_iff, hs, true_and]
        exact and_comm
      rw [he, Measure.addHaar_smul_of_nonneg _ (div_pos hs hℓ).le, hfr]
    · rw [indicator_of_notMem (show s ∉ Ioi (0 : ℝ) from hs)]
      have he : Prod.mk s ⁻¹' aux_cv_T η ℓ S r = ∅ := by
        ext y
        simp [aux_cv_T, hs]
      rw [he, measure_empty]
  have hind : ∀ s : ℝ, Measurable fun p : (ℝ ∙ η)ᗮ => {p | s / ℓ ≤ r p}.indicator
      (1 : (ℝ ∙ η)ᗮ → ℝ≥0∞) p :=
    fun s => measurable_one.indicator (measurableSet_le measurable_const hr)
  have hjoint : Measurable fun q : ℝ × (ℝ ∙ η)ᗮ => ENNReal.ofReal ((q.1 / ℓ) ^ (d - 1)) *
      {q : ℝ × (ℝ ∙ η)ᗮ | q.1 / ℓ ≤ r q.2}.indicator 1 q :=
    (by fun_prop : Measurable fun q : ℝ × (ℝ ∙ η)ᗮ => ENNReal.ofReal ((q.1 / ℓ) ^ (d - 1))).mul
      (measurable_one.indicator (measurableSet_le (measurable_fst.div_const ℓ)
        (hr.comp measurable_snd)))
  -- the inner `s`-integral along the ray through `p ∈ S`
  have hinner : ∀ p ∈ S, ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal ((s / ℓ) ^ (d - 1)) *
      {p | s / ℓ ≤ r p}.indicator (1 : (ℝ ∙ η)ᗮ → ℝ≥0∞) p =
      ENNReal.ofReal (ℓ / d) * ENNReal.ofReal (r p ^ d) := by
    intro p hp
    have hρ : 0 ≤ ℓ * r p := mul_nonneg hℓ.le (hr0 p hp)
    have h2 : ∀ s : ℝ, ENNReal.ofReal ((s / ℓ) ^ (d - 1)) *
        {p | s / ℓ ≤ r p}.indicator (1 : (ℝ ∙ η)ᗮ → ℝ≥0∞) p =
        (Iic (ℓ * r p)).indicator
          (fun s => ENNReal.ofReal (s ^ (d - 1)) * ENNReal.ofReal ((ℓ ^ (d - 1))⁻¹)) s := by
      intro s
      have hiff : s / ℓ ≤ r p ↔ s ∈ Iic (ℓ * r p) := by
        rw [mem_Iic, div_le_iff₀ hℓ, mul_comm]
      by_cases h : s ∈ Iic (ℓ * r p)
      · rw [indicator_of_mem (show p ∈ {p | s / ℓ ≤ r p} from hiff.2 h), indicator_of_mem h,
          Pi.one_apply, mul_one, ← ENNReal.ofReal_mul' (inv_nonneg.2 (pow_nonneg hℓ.le _)),
          div_pow, div_eq_mul_inv]
      · rw [indicator_of_notMem (show p ∉ {p | s / ℓ ≤ r p} from fun h' => h (hiff.1 h')),
          indicator_of_notMem h, mul_zero]
    simp_rw [h2]
    rw [lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
      Iic_inter_Ioi, lintegral_mul_const _ (by fun_prop), aux_cv_lintegral_Ioc_pow (d - 1) hρ,
      Nat.sub_add_cancel hd, hcast,
      ← ENNReal.ofReal_mul (div_nonneg (pow_nonneg hρ _) (Nat.cast_nonneg _)),
      ← ENNReal.ofReal_mul (div_nonneg hℓ.le (Nat.cast_nonneg _))]
    congr 1
    obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    field_simp
    ring
  have h3 : volume (coneSet c η ℓ S r) =
      ENNReal.ofReal (ℓ / d) * ∫⁻ p in S, ENNReal.ofReal (r p ^ d) := by
    rw [h1, Measure.prod_apply hT]
    simp_rw [hsec]
    rw [lintegral_indicator measurableSet_Ioi]
    have h4 : ∀ s : ℝ, ENNReal.ofReal ((s / ℓ) ^ (d - 1)) * volume ({p | s / ℓ ≤ r p} ∩ S) =
        ∫⁻ p in S, ENNReal.ofReal ((s / ℓ) ^ (d - 1)) *
          {p | s / ℓ ≤ r p}.indicator (1 : (ℝ ∙ η)ᗮ → ℝ≥0∞) p := by
      intro s
      rw [lintegral_const_mul _ (hind s), lintegral_indicator_one
        (measurableSet_le measurable_const hr), Measure.restrict_apply
        (measurableSet_le measurable_const hr)]
    simp_rw [h4]
    rw [lintegral_lintegral_swap hjoint.aemeasurable, setLIntegral_congr_fun hS hinner,
      lintegral_const_mul _ (hr.pow_const d).ennreal_ofReal]
  rw [measureReal_def, h3, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (div_nonneg hℓ.le (Nat.cast_nonneg _)),
    integral_eq_lintegral_of_nonneg_ae ((ae_restrict_iff' hS).2
      (Filter.Eventually.of_forall fun p hp => pow_nonneg (hr0 p hp) d))
      (hr.pow_const d).aestronglyMeasurable]

/-! ### Star sets -/

/-- The star set about `c` with radial profile `f`: `{x : ‖x − c‖ ≤ f((x − c)/‖x − c‖)}`
(the pole `η` only names the retraction's value at `x = c`). -/
def starSet (c : E d) (η : E d) (hη : ‖η‖ = 1) (f : sphere (0 : E d) 1 → ℝ) : Set (E d) :=
  {x | ‖x - c‖ ≤ f (sphereProj η hη (x - c))}

theorem measurableSet_starSet (c : E d) {η : E d} (hη : ‖η‖ = 1) {f : sphere (0 : E d) 1 → ℝ}
    (hf : Measurable f) : MeasurableSet (starSet c η hη f) :=
  measurableSet_le (measurable_id.sub measurable_const).norm
    (hf.comp ((measurable_sphereProj hη).comp (measurable_id.sub measurable_const)))

/-- Membership in a star set along a ray: `c + t u ∈ starSet ⟺ t ≤ f u` for `t > 0`, `u` on the
sphere. -/
theorem mem_starSet_iff (c : E d) {η : E d} (hη : ‖η‖ = 1) (f : sphere (0 : E d) 1 → ℝ)
    (u : sphere (0 : E d) 1) {t : ℝ} (ht : 0 < t) :
    c + t • (u : E d) ∈ starSet c η hη f ↔ t ≤ f u := by
  simp only [starSet, mem_ofPred_eq, add_sub_cancel_left, sphereProj_smul hη ht, norm_smul,
    norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs, abs_of_pos ht]

/-- **The polar formula for a star set**: `vol(starSet c f) = κ_d ∫ f^d dω` for bounded measurable
`f ≥ 0` (`d ≥ 1`; `Measure.toSphere_apply_univ` gives `toSphere univ = d κ_d`). -/
theorem volume_starSet (hd : 1 ≤ d) (c : E d) {η : E d} (hη : ‖η‖ = 1)
    {f : sphere (0 : E d) 1 → ℝ} (hf : Measurable f) (hf0 : ∀ u, 0 ≤ f u) {M : ℝ}
    (hM : ∀ u, f u ≤ M) :
    volume.real (starSet c η hη f) = kappa d * ∫ u, f u ^ d ∂(omega d) := by
  -- The bound `M` is not needed: both sides are `toReal`s of lintegrals (no integrability).
  have _ := hM
  have : Nontrivial (E d) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  set A : Set (E d) := {y | ‖y‖ ≤ f (sphereProj η hη y)} with hAdef
  have hA : MeasurableSet A :=
    measurableSet_le measurable_norm (hf.comp (measurable_sphereProj hη))
  have hshift : starSet c η hη f = (fun x => x + -c) ⁻¹' A := by
    ext x; simp [starSet, hAdef, sub_eq_add_neg]
  have hcast : ((d - 1 : ℕ) : ℝ) + 1 = d := by exact_mod_cast Nat.sub_add_cancel hd
  have hvol : volume A = (d : ℝ≥0∞)⁻¹ *
      ∫⁻ u, ENNReal.ofReal (f u ^ d) ∂((volume : Measure (E d)).toSphere) := by
    rw [← lintegral_indicator_one hA,
      lintegral_eq_lintegral_toSphere (measurable_one.indicator hA), finrank_euclideanSpace_fin,
      ← lintegral_const_mul _ (hf.pow_const d).ennreal_ofReal]
    refine lintegral_congr fun u => ?_
    have h1 : ∀ r ∈ Ioi (0 : ℝ), A.indicator 1 (r • (u : E d)) * ENNReal.ofReal (r ^ (d - 1)) =
        (Iic (f u)).indicator (fun r => ENNReal.ofReal (r ^ (d - 1))) r := by
      intro r hr
      have hmem : r • (u : E d) ∈ A ↔ r ∈ Iic (f u) := by
        simp only [hAdef, mem_ofPred_eq, sphereProj_smul hη hr, norm_smul, norm_eq_of_mem_sphere,
          mul_one, Real.norm_eq_abs, abs_of_pos (mem_Ioi.1 hr), mem_Iic]
      by_cases h : r ∈ Iic (f u)
      · rw [indicator_of_mem (hmem.2 h), indicator_of_mem h, Pi.one_apply, one_mul]
      · rw [indicator_of_notMem (fun h' => h (hmem.1 h')), indicator_of_notMem h, zero_mul]
    rw [setLIntegral_congr_fun measurableSet_Ioi h1, lintegral_indicator measurableSet_Iic,
      Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ioi,
      aux_cv_lintegral_Ioc_pow (d - 1) (hf0 u), Nat.sub_add_cancel hd, hcast,
      ENNReal.ofReal_div_of_pos (by exact_mod_cast (show 0 < d by omega)), div_eq_mul_inv,
      mul_comm, ENNReal.ofReal_natCast]
  have hsph : (volume : Measure (E d)).toSphere univ = (d : ℝ≥0∞) * ENNReal.ofReal (kappa d) := by
    rw [Measure.toSphere_apply_univ, finrank_euclideanSpace_fin,
      ← Measure.addHaar_closedBall_eq_addHaar_ball, volume_closedBall_eq_kappa hd]
  have hint : ∫ u, f u ^ d ∂(omega d) = ((d : ℝ≥0∞) * ENNReal.ofReal (kappa d))⁻¹.toReal *
      (∫⁻ u, ENNReal.ofReal (f u ^ d) ∂((volume : Measure (E d)).toSphere)).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun u => pow_nonneg (hf0 u) d)
      (hf.pow_const d).aestronglyMeasurable, omega_eq_omegaOf, lintegral_omegaOf, hsph,
      ENNReal.toReal_mul]
  rw [measureReal_def, hshift, measure_preimage_add_right, hvol, hint, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (kappa_pos d).le, mul_inv, ← mul_assoc, ← mul_assoc,
    mul_comm (kappa d), mul_assoc _ (kappa d), mul_inv_cancel₀ (kappa_pos d).ne', mul_one]

end Sausage
