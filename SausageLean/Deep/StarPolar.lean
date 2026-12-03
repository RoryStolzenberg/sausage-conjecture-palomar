module

public import SausageLean.Deep.Model

@[expose] public section

/-!
# Polar coordinates for a star-shaped base, and a sum-of-pieces lemma

* `lintegral_star_radial` / `integral_star_radial`: for a measurable set `S` of a
  finite-dimensional inner product space `W` that is star-shaped about `0` with measurable
  radial function `R : S(W) → [0, 1]` (`t • u ∈ S ⟺ t ≤ R u` for `t > 0`), and a radial
  integrand `G(‖p‖)` with `G ≥ 0`:
  `∫_S G(‖p‖) dp = ∫_{S(W)} (∫_0^{R(u)} G(t) t^{n−1} dt) dσ(u)`, `n = dim W`, `σ = toSphere`
  (Mathlib's cone measure, `GeodesicPolar.lean`'s `lintegral_eq_lintegral_toSphere`) — the
  generalisation of `NearPart.lean`'s `integral_closedBall_radial` from a constant `R` to a
  radial function.
* `integral_star_near`: the near integrand `1 − T_d (ℓ² + ‖p‖²)^{−d/2}` on such an `S` with
  `dim W = d − 1`: `∫_S … = ∫_{S(W)} Nprofile d ℓ (R u) dσ(u)` (the two nonneg pieces `1` and
  `T_d(…)^{−d/2}` separately, as `integral_closedBall_near`).
* `integral_nonneg_of_pieces`: on a finite measure space, a bounded measurable `F` whose
  integral over each of finitely many pairwise-disjoint measurable pieces is `≥ 0` and which is
  pointwise `≥ 0` off their union has `∫ F ≥ 0`.
-/

open MeasureTheory Metric Set

open scoped RealInnerProductSpace ENNReal

noncomputable section

namespace Sausage.Deep

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]

/-- Polar coordinates for a star-shaped set, `lintegral` form, under the integrability
hypothesis `hint` on each radial segment (without it the statement below is false:
`aux_sp_counterexample`). -/
private lemma aux_sp_lintegral_star_radial [Nontrivial W] {S : Set W} (hS : MeasurableSet S)
    {R : sphere (0 : W) 1 → ℝ} (hR0 : ∀ u, 0 ≤ R u)
    (hstar : ∀ u : sphere (0 : W) 1, ∀ t : ℝ, 0 < t → (t • (u : W) ∈ S ↔ t ≤ R u))
    {G : ℝ → ℝ} (hG : Measurable G) (hG0 : ∀ t, 0 ≤ G t)
    (hint : ∀ u, IntegrableOn (fun t => G t * t ^ (Module.finrank ℝ W - 1)) (Ioc 0 (R u))) :
    ∫⁻ p in S, ENNReal.ofReal (G ‖p‖) =
      ∫⁻ u, ENNReal.ofReal (∫ t in (0 : ℝ)..R u, G t * t ^ (Module.finrank ℝ W - 1))
        ∂((volume : Measure W).toSphere) := by
  have hmeas : Measurable fun p : W => S.indicator (fun p => ENNReal.ofReal (G ‖p‖)) p :=
    ((hG.comp measurable_norm).ennreal_ofReal).indicator hS
  rw [← lintegral_indicator hS, lintegral_eq_lintegral_toSphere hmeas]
  refine lintegral_congr fun u => ?_
  have h1 : ∀ r ∈ Ioi (0 : ℝ), S.indicator (fun p => ENNReal.ofReal (G ‖p‖)) (r • (u : W)) *
      ENNReal.ofReal (r ^ (Module.finrank ℝ W - 1)) =
      (Iic (R u)).indicator (fun r => ENNReal.ofReal (G r * r ^ (Module.finrank ℝ W - 1))) r := by
    intro r hr
    have hn : ‖r • (u : W)‖ = r := by
      rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg (le_of_lt hr)]
    have hmem : r • (u : W) ∈ S ↔ r ∈ Iic (R u) := by rw [hstar u r hr, mem_Iic]
    by_cases h : r ∈ Iic (R u)
    · rw [indicator_of_mem (hmem.2 h), indicator_of_mem h, hn, ENNReal.ofReal_mul (hG0 r)]
    · rw [indicator_of_notMem (fun h' => h (hmem.1 h')), indicator_of_notMem h, zero_mul]
  rw [setLIntegral_congr_fun measurableSet_Ioi h1, lintegral_indicator measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ioi,
    intervalIntegral.integral_of_le (hR0 u),
    ofReal_integral_eq_lintegral_ofReal (hint u) ((ae_restrict_iff' measurableSet_Ioc).2
      (Filter.Eventually.of_forall fun r hr => mul_nonneg (hG0 r) (pow_nonneg hr.1.le _)))]

/-- **`lintegral_star_radial` is false as stated** (no integrability of `G t t^{n−1}` on the
radial segments): in `W = ℝ` (`n = 1`), with `S = [−1, 1]`, `R ≡ 1`, `G t = |t|⁻¹`, the
left side is `≥ 1` (indeed `∞`), while `t ↦ |t|⁻¹` is not interval integrable on `[0, 1]`, so
each Bochner interval integral on the right is `0` and the right side is `0`. -/
theorem aux_sp_counterexample : ¬ ∀ (S : Set ℝ) (R : sphere (0 : ℝ) 1 → ℝ) (G : ℝ → ℝ),
    MeasurableSet S → Measurable R → (∀ u, 0 ≤ R u) →
    (∀ u : sphere (0 : ℝ) 1, ∀ t : ℝ, 0 < t → (t • (u : ℝ) ∈ S ↔ t ≤ R u)) →
    Measurable G → (∀ t, 0 ≤ G t) →
    ∫⁻ p in S, ENNReal.ofReal (G ‖p‖) =
      ∫⁻ u, ENNReal.ofReal (∫ t in (0 : ℝ)..R u, G t * t ^ (Module.finrank ℝ ℝ - 1))
        ∂((volume : Measure ℝ).toSphere) := by
  intro h
  have hstar : ∀ u : sphere (0 : ℝ) 1, ∀ t : ℝ, 0 < t →
      (t • (u : ℝ) ∈ closedBall (0 : ℝ) 1 ↔ t ≤ (fun _ => (1 : ℝ)) u) := by
    intro u t ht
    rw [mem_closedBall_zero_iff, norm_smul, norm_eq_of_mem_sphere, mul_one,
      Real.norm_of_nonneg ht.le]
  have key := h (closedBall 0 1) (fun _ => 1) (fun t => |t|⁻¹) measurableSet_closedBall
    measurable_const (fun _ => zero_le_one) hstar continuous_abs.measurable.inv
    (fun t => inv_nonneg.2 (abs_nonneg t))
  have hRHS : ∫ t in (0 : ℝ)..1, |t|⁻¹ * t ^ (Module.finrank ℝ ℝ - 1) = 0 := by
    apply intervalIntegral.integral_undef
    intro hi
    have : IntervalIntegrable (fun t : ℝ => t⁻¹) volume 0 1 := by
      refine hi.congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
      rw [uIoc_of_le zero_le_one] at ht
      simp [abs_of_pos ht.1]
    rw [intervalIntegrable_inv_iff] at this
    simp at this
  simp only [hRHS, ENNReal.ofReal_zero, lintegral_zero] at key
  have hle : (1 : ℝ≥0∞) ≤ ∫⁻ p in closedBall (0 : ℝ) 1, ENNReal.ofReal (|‖p‖|⁻¹) := by
    calc (1 : ℝ≥0∞) = ∫⁻ _ in Ioc (0 : ℝ) 1, 1 := by simp
      _ ≤ ∫⁻ p in Ioc (0 : ℝ) 1, ENNReal.ofReal (|‖p‖|⁻¹) := by
        refine setLIntegral_mono' measurableSet_Ioc fun p hp => ?_
        rw [Real.norm_eq_abs, abs_abs, abs_of_pos hp.1]
        exact ENNReal.one_le_ofReal.2 (one_le_inv₀ hp.1 |>.2 hp.2)
      _ ≤ _ := lintegral_mono_set fun p hp => by
        rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_of_pos hp.1]; exact hp.2
  rw [key] at hle
  simp at hle

/-- `u ↦ ∫_0^{R u} h` is measurable for `h` interval integrable on `[0, 1]` and measurable
`R` with values in `[0, 1]` (continuity of the primitive on `[0, 1]`). -/
private lemma aux_sp_measurable_primitive {α : Type*} [MeasurableSpace α] {h : ℝ → ℝ}
    (hh : IntervalIntegrable h volume 0 1) {R : α → ℝ} (hR : Measurable R)
    (hR0 : ∀ u, 0 ≤ R u) (hR1 : ∀ u, R u ≤ 1) :
    Measurable fun u => ∫ t in (0 : ℝ)..R u, h t := by
  have hc : ContinuousOn (fun x => ∫ t in (0 : ℝ)..x, h t) (uIcc 0 1) :=
    intervalIntegral.continuousOn_primitive_interval' hh left_mem_uIcc
  rw [uIcc_of_le zero_le_one] at hc
  have hc' := hc.comp_continuous (continuous_subtype_val.comp
    (continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one))) (fun x => Subtype.prop _)
  have e : (fun u => ∫ t in (0 : ℝ)..R u, h t) =
      ((fun x => ∫ t in (0 : ℝ)..x, h t) ∘
        ((Subtype.val : Icc (0 : ℝ) 1 → ℝ) ∘ projIcc (0 : ℝ) 1 zero_le_one)) ∘ R := by
    funext u
    simp [Function.comp, projIcc_of_mem zero_le_one ⟨hR0 u, hR1 u⟩]
  rw [e]
  exact hc'.measurable.comp hR

/-- `u ↦ ∫_0^{R u} h` is integrable on a finite measure space for continuous `h` and measurable
`R` with values in `[0, 1]`. -/
private lemma aux_sp_integrable_primitive {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {h : ℝ → ℝ} (hh : Continuous h) {R : α → ℝ} (hR : Measurable R)
    (hR0 : ∀ u, 0 ≤ R u) (hR1 : ∀ u, R u ≤ 1) :
    Integrable (fun u => ∫ t in (0 : ℝ)..R u, h t) μ := by
  obtain ⟨C, hC⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hh.continuousOn
  refine Integrable.of_bound (aux_sp_measurable_primitive (hh.intervalIntegrable 0 1) hR hR0
    hR1).aestronglyMeasurable C (Filter.Eventually.of_forall fun u => ?_)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, zero_le_one⟩)
  refine (intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => hC t ?_).trans ?_
  · rw [uIoc_of_le (hR0 u)] at ht
    exact ⟨ht.1.le, ht.2.trans (hR1 u)⟩
  · rw [sub_zero, abs_of_nonneg (hR0 u)]
    exact mul_le_of_le_one_right hC0 (hR1 u)

/-- `t ↦ (ℓ² + t²)^a` is continuous for `ℓ > 0` (as `NearPart.lean`'s private
`aux_np_continuous_rpow`). -/
private lemma aux_sp_continuous_rpow {ℓ : ℝ} (hℓ : 0 < ℓ) (a : ℝ) :
    Continuous fun t : ℝ => (ℓ ^ 2 + t ^ 2) ^ a :=
  (continuous_const.add (continuous_pow 2)).rpow_const fun t =>
    Or.inl (add_pos_of_pos_of_nonneg (pow_pos hℓ 2) (sq_nonneg t)).ne'

/-- Polar coordinates for a star-shaped set, `lintegral` form, under the integrability of the
radial integrand on each segment `(0, R u]` (without it the statement is false —
`aux_sp_counterexample`: a non-integrable `G` makes every Bochner
interval integral on the right `0`). -/
theorem lintegral_star_radial [Nontrivial W] {S : Set W} (hS : MeasurableSet S)
    {R : sphere (0 : W) 1 → ℝ} (hR0 : ∀ u, 0 ≤ R u)
    (hstar : ∀ u : sphere (0 : W) 1, ∀ t : ℝ, 0 < t → (t • (u : W) ∈ S ↔ t ≤ R u))
    {G : ℝ → ℝ} (hG : Measurable G) (hG0 : ∀ t, 0 ≤ G t)
    (hint : ∀ u, IntegrableOn (fun t => G t * t ^ (Module.finrank ℝ W - 1)) (Ioc 0 (R u))) :
    ∫⁻ p in S, ENNReal.ofReal (G ‖p‖) =
      ∫⁻ u, ENNReal.ofReal (∫ t in (0 : ℝ)..R u, G t * t ^ (Module.finrank ℝ W - 1))
        ∂((volume : Measure W).toSphere) :=
  aux_sp_lintegral_star_radial hS hR0 hstar hG hG0 hint

/-- Polar coordinates for a star-shaped set inside the unit ball, Bochner form, for a radial
integrand bounded on `[0, 1]`. -/
theorem integral_star_radial [Nontrivial W] {S : Set W} (hS : MeasurableSet S)
    (hS1 : S ⊆ closedBall 0 1) {R : sphere (0 : W) 1 → ℝ} (hR : Measurable R)
    (hR0 : ∀ u, 0 ≤ R u) (hR1 : ∀ u, R u ≤ 1)
    (hstar : ∀ u : sphere (0 : W) 1, ∀ t : ℝ, 0 < t → (t • (u : W) ∈ S ↔ t ≤ R u))
    {G : ℝ → ℝ} (hG : Measurable G) (hG0 : ∀ t, 0 ≤ G t) {M : ℝ} (hM : ∀ t ∈ Icc (0 : ℝ) 1, G t ≤ M) :
    ∫ p in S, G ‖p‖ =
      ∫ u, (∫ t in (0 : ℝ)..R u, G t * t ^ (Module.finrank ℝ W - 1))
        ∂((volume : Measure W).toSphere) := by
  have hh : IntervalIntegrable (fun t => G t * t ^ (Module.finrank ℝ W - 1)) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine IntegrableOn.of_bound measure_Ioc_lt_top
      (hG.mul (measurable_id.pow_const _)).aestronglyMeasurable M
      ((ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun t ht => ?_))
    rw [Real.norm_of_nonneg (mul_nonneg (hG0 t) (pow_nonneg ht.1.le _))]
    exact (mul_le_of_le_one_right (hG0 t) (pow_le_one₀ ht.1.le ht.2)).trans
      (hM t ⟨ht.1.le, ht.2⟩)
  have hint : ∀ u, IntegrableOn (fun t => G t * t ^ (Module.finrank ℝ W - 1)) (Ioc 0 (R u)) :=
    fun u => ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 hh).mono_set
      (Ioc_subset_Ioc_right (hR1 u))
  have hf0 : ∀ u, 0 ≤ ∫ t in (0 : ℝ)..R u, G t * t ^ (Module.finrank ℝ W - 1) := fun u =>
    intervalIntegral.integral_nonneg (hR0 u) fun t ht => mul_nonneg (hG0 t) (pow_nonneg ht.1 _)
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun p => hG0 _)
      (hG.comp measurable_norm).aestronglyMeasurable,
    aux_sp_lintegral_star_radial hS hR0 hstar hG hG0 hint,
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hf0)
      (aux_sp_measurable_primitive hh hR hR0 hR1).aestronglyMeasurable]

/-- **The near integral over a star-shaped base is `∫ N_d(R(u); ℓ) dσ(u)`** (`dim W = d − 1`,
`d ≥ 2`). -/
theorem integral_star_near {d : ℕ} (hd : 2 ≤ d) (hfr : Module.finrank ℝ W = d - 1) {S : Set W}
    (hS : MeasurableSet S) (hS1 : S ⊆ closedBall 0 1) {R : sphere (0 : W) 1 → ℝ}
    (hR : Measurable R) (hR0 : ∀ u, 0 ≤ R u) (hR1 : ∀ u, R u ≤ 1)
    (hstar : ∀ u : sphere (0 : W) 1, ∀ t : ℝ, 0 < t → (t • (u : W) ∈ S ↔ t ≤ R u))
    {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∫ p in S, (1 - T d * (ℓ ^ 2 + ‖p‖ ^ 2) ^ (-(d : ℝ) / 2)) =
      ∫ u, Nprofile d ℓ (R u) ∂((volume : Measure W).toSphere) := by
  have hn : Module.finrank ℝ W - 1 = d - 2 := by omega
  have : Nontrivial W := Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [hfr]; omega)
  have hcont := aux_sp_continuous_rpow hℓ (-(d : ℝ) / 2)
  obtain ⟨C, hC⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hcont.continuousOn
  have hI1 : IntegrableOn (fun _ : W => (1 : ℝ)) S :=
    (continuous_const.continuousOn.integrableOn_compact (isCompact_closedBall (0 : W) 1)).mono_set
      hS1
  have hI2 : IntegrableOn (fun p : W => T d * (ℓ ^ 2 + ‖p‖ ^ 2) ^ (-(d : ℝ) / 2)) S :=
    ((continuous_const.mul (hcont.comp continuous_norm)).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : W) 1)).mono_set hS1
  have h1 := integral_star_radial hS hS1 hR hR0 hR1 hstar (G := fun _ => (1 : ℝ))
    measurable_const (fun _ => zero_le_one) (M := 1) (fun _ _ => le_rfl)
  have h2 := integral_star_radial hS hS1 hR hR0 hR1 hstar
    (G := fun t => (ℓ ^ 2 + t ^ 2) ^ (-(d : ℝ) / 2)) hcont.measurable
    (fun t => Real.rpow_nonneg (by positivity) _) (M := C)
    (fun t ht => (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hC t ht))
  rw [integral_sub hI1 hI2, integral_const_mul, h1, h2, hn]
  have hc1 : Continuous fun t : ℝ => 1 * t ^ (d - 2) := continuous_const.mul (continuous_pow _)
  have hc2 : Continuous fun t : ℝ => (ℓ ^ 2 + t ^ 2) ^ (-(d : ℝ) / 2) * t ^ (d - 2) :=
    hcont.mul (continuous_pow _)
  rw [← integral_const_mul, ← integral_sub (aux_sp_integrable_primitive hc1 hR hR0 hR1)
    ((aux_sp_integrable_primitive hc2 hR hR0 hR1).const_mul (T d))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  simp only
  unfold Nprofile
  have e : ∀ t : ℝ, (1 - T d * (ℓ ^ 2 + t ^ 2) ^ (-(d : ℝ) / 2)) * t ^ (d - 2) =
      1 * t ^ (d - 2) - T d * ((ℓ ^ 2 + t ^ 2) ^ (-(d : ℝ) / 2) * t ^ (d - 2)) :=
    fun t => by ring
  simp_rw [e]
  have hc3 : Continuous fun t : ℝ => T d * ((ℓ ^ 2 + t ^ 2) ^ (-(d : ℝ) / 2) * t ^ (d - 2)) :=
    continuous_const.mul hc2
  rw [intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc3.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul (T d)]

/-- A bounded measurable function on a finite measure space whose integral over each of
finitely many pairwise-disjoint measurable pieces is `≥ 0`, and which is `≥ 0` off their union,
has non-negative integral. -/
theorem integral_nonneg_of_pieces {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {F : α → ℝ} (hF : Measurable F) {M : ℝ} (hM : ∀ x, |F x| ≤ M)
    {ι : Type*} (J : Finset ι) {A : ι → Set α} (hA : ∀ i ∈ J, MeasurableSet (A i))
    (hdisj : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (A i) (A j))
    (hout : ∀ x, (∀ i ∈ J, x ∉ A i) → 0 ≤ F x) (hin : ∀ i ∈ J, 0 ≤ ∫ x in A i, F x ∂μ) :
    0 ≤ ∫ x, F x ∂μ := by
  have hFi : Integrable F μ := Integrable.of_bound hF.aestronglyMeasurable M
    (Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hM x)
  have hU : MeasurableSet (⋃ i ∈ J, A i) := Finset.measurableSet_biUnion J hA
  rw [← integral_add_compl hU hFi]
  refine add_nonneg ?_ ?_
  · rw [integral_biUnion_finset J hA (fun i hi j hj hij => hdisj i hi j hj hij)
      (fun i _ => hFi.integrableOn)]
    exact Finset.sum_nonneg hin
  · refine setIntegral_nonneg hU.compl fun x hx => hout x fun i hi hxi => hx ?_
    exact mem_biUnion hi hxi

end Sausage.Deep
