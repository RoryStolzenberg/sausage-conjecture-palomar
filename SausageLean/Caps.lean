module

public import SausageLean.Cells

@[expose] public section

/-!
# Spherical caps, angular distance, and the code functionals `α_E`, `G_E`, `θ(E)`, `ζ(E)`

The objects of the Key Proposition. Source for the geodesic metric and caps: Figiel,
Lindenstrauss and Milman (FLM) 1977, p. 56; `(2.1)` there is the cap formula.

Modelling choices:
* The angular distance between unit vectors is Mathlib's `InnerProductGeometry.angle`
  (`arccos ⟨u, v⟩` for unit vectors), which is FLM's "usual geodesic distance" on `S^{n−1}`.
* A code `E` is a `Finset (E d)` of unit vectors (hypothesis `∀ η ∈ E, ‖η‖ = 1` carried where it
  matters), not a `Finset` of the sphere subtype, so that claimant directions `(b − c)/|b − c|`
  are codes without coercion.
* `α_∅ ≡ π`: then `θ(∅) = 1` and `G_∅(x) = 0` for `x < π`, matching the `k = 0` conventions
  (`w_L(α) = 1` beyond 90°, `θ(E) = ω{α_E ≥ 90°}`).
* `maxCos ∅ ≡ −1`, so `ζ(∅) = −1 ≤ t` for every `t ∈ [−1, 1]`: the empty code has every hole.
  Both conventions are junk values in the paper's sense and every consumer in this
  formalization carries the arity it needs.
-/

open MeasureTheory Metric Set InnerProductGeometry
open scoped RealInnerProductSpace Real

noncomputable section

namespace Sausage

/-! ### Caps and the cap measure -/

/-- The closed cap of angular radius `x` about `e`, as a subset of the unit sphere:
`{u ∈ S^{d−1} : ∠(u, e) ≤ x}` (FLM p. 56: "the balls with respect to the metric `d`"). -/
def cap {d : ℕ} (e : E d) (x : ℝ) : Set (sphere (0 : E d) 1) :=
  {u | angle (u : E d) e ≤ x}

/-- `C_d(x)`, the normalised measure of a cap of angular radius `x` in `S^{d−1}`:
`∫_0^x sin^{d−2} t dt / ∫_0^π sin^{d−2} t dt` (FLM (2.1) with `n = d`).
MODELLING: the exponent `d − 2` is ℕ-subtraction, so the formula is meaningful for `d ≥ 2`
only; `omega_cap` carries `2 ≤ d`. -/
def capMeasure (d : ℕ) (x : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..x, Real.sin t ^ (d - 2)) / (∫ t in (0 : ℝ)..π, Real.sin t ^ (d - 2))

/-! ### The cap formula: cone over the cap, split `E d = ℝe ⊕ e^⊥`, polar coordinates -/

/-- Radial `lintegral` formula on a finite-dimensional inner product space. -/
lemma aux_caps_lintegral_fun_norm {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [Nontrivial F] [MeasurableSpace F] [BorelSpace F] (μ : Measure F)
    [μ.IsAddHaarMeasure] {f : ℝ → ENNReal} (hf : Measurable f) :
    ∫⁻ x, f ‖x‖ ∂μ = μ.toSphere univ *
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (Module.finrank ℝ F - 1)) * f r := by
  calc ∫⁻ x, f ‖x‖ ∂μ = ∫⁻ x : ({(0 : F)}ᶜ : Set F), f ‖x.1‖ ∂(μ.comap (↑)) := by
        rw [lintegral_subtype_comap (measurableSet_singleton _).compl (fun x => f ‖x‖),
          restrict_compl_singleton]
    _ = ∫⁻ x, f x.2.1 ∂(μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ F - 1))) := by
        rw [← (μ.measurePreserving_homeomorphUnitSphereProd).lintegral_comp_emb
          (Homeomorph.measurableEmbedding _)]
        simp
    _ = μ.toSphere univ * ∫⁻ r, f r.1 ∂(Measure.volumeIoiPow (Module.finrank ℝ F - 1)) := by
        rw [lintegral_prod (fun x : sphere (0 : F) 1 × Ioi (0 : ℝ) => f x.2.1)
          (hf.comp (measurable_subtype_coe.comp measurable_snd)).aemeasurable]
        simp [lintegral_const, mul_comm]
    _ = _ := by
        rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _
          (by fun_prop) (g := fun r : Ioi (0 : ℝ) => f r.1) (hf.comp measurable_subtype_coe),
          ← lintegral_subtype_comap measurableSet_Ioi]
        rfl


/-- The planar shadow of the cone over a cap: `(t, r)` with `0 < √(t²+r²) < 1` and
`arccos (t/√(t²+r²)) ≤ x`. -/
private def aux_D (x : ℝ) : Set (ℝ × ℝ) :=
  {q | 0 < √(q.1 ^ 2 + q.2 ^ 2) ∧ √(q.1 ^ 2 + q.2 ^ 2) < 1 ∧
    Real.arccos (q.1 / √(q.1 ^ 2 + q.2 ^ 2)) ≤ x}

private lemma aux_measurableSet_D (x : ℝ) : MeasurableSet (aux_D x) := by
  have h1 : Measurable fun q : ℝ × ℝ => √(q.1 ^ 2 + q.2 ^ 2) := by fun_prop
  have h2 : Measurable fun q : ℝ × ℝ => Real.arccos (q.1 / √(q.1 ^ 2 + q.2 ^ 2)) := by fun_prop
  exact (measurableSet_lt measurable_const h1).inter
    ((measurableSet_lt h1 measurable_const).inter (measurableSet_le h2 measurable_const))

/-- The planar integrand: `r^n · 1_{r > 0} · 1_D(t, r)`. -/
private def aux_G (n : ℕ) (x : ℝ) (q : ℝ × ℝ) : ENNReal :=
  (Ioi (0 : ℝ)).indicator (fun r => ENNReal.ofReal (r ^ n)) q.2 * (aux_D x).indicator 1 q

private lemma aux_measurable_G (n : ℕ) (x : ℝ) : Measurable (aux_G n x) := by
  unfold aux_G
  refine Measurable.mul ?_ ((measurable_const.indicator (aux_measurableSet_D x)))
  exact (Measurable.indicator (by fun_prop) measurableSet_Ioi).comp measurable_snd

/-- Polar coordinates in the `(t, r)` half-plane. -/
private lemma aux_polar (n : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hxπ : x ≤ π) :
    ∫⁻ q, aux_G n x q = (∫⁻ ρ in Ioo (0 : ℝ) 1, ENNReal.ofReal (ρ ^ (n + 1))) *
      ENNReal.ofReal (∫ t in (0 : ℝ)..x, Real.sin t ^ n) := by
  rw [← lintegral_comp_polarCoord_symm]
  have key : ∀ p ∈ polarCoord.target, ENNReal.ofReal p.1 • aux_G n x (polarCoord.symm p) =
      (Ioo (0 : ℝ) 1).indicator (fun ρ => ENNReal.ofReal (ρ ^ (n + 1))) p.1 *
      (Ioc 0 x).indicator (fun θ => ENNReal.ofReal (Real.sin θ ^ n)) p.2 := by
    rintro ⟨ρ, θ⟩ ⟨hρ, hθ⟩
    simp only [mem_Ioi] at hρ
    simp only [mem_Ioo] at hθ
    simp only [polarCoord_symm_apply, aux_G, smul_eq_mul]
    have hsq : √((ρ * Real.cos θ) ^ 2 + (ρ * Real.sin θ) ^ 2) = ρ := by
      rw [show (ρ * Real.cos θ) ^ 2 + (ρ * Real.sin θ) ^ 2
          = ρ ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) by ring, Real.cos_sq_add_sin_sq, mul_one,
        Real.sqrt_sq hρ.le]
    have hD : (ρ * Real.cos θ, ρ * Real.sin θ) ∈ aux_D x ↔
        (0 < ρ ∧ ρ < 1 ∧ Real.arccos (Real.cos θ) ≤ x) := by
      simp only [aux_D, mem_ofPred_eq]
      rw [hsq, mul_div_cancel_left₀ _ hρ.ne']
    rcases le_or_gt θ 0 with hθ0 | hθ0
    · have hs : Real.sin θ ≤ 0 := Real.sin_nonpos_of_nonpos_of_neg_pi_le hθ0 hθ.1.le
      have h1 : ρ * Real.sin θ ∉ Ioi (0 : ℝ) := by
        simp only [mem_Ioi, not_lt]; exact mul_nonpos_of_nonneg_of_nonpos hρ.le hs
      have h2 : θ ∉ Ioc 0 x := fun h => absurd h.1 (not_lt.2 hθ0)
      rw [indicator_of_notMem h1, indicator_of_notMem h2]
      simp
    · have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθ.2
      have h1 : ρ * Real.sin θ ∈ Ioi (0 : ℝ) := mul_pos hρ hs
      rw [Real.arccos_cos hθ0.le hθ.2.le] at hD
      rw [indicator_of_mem h1]
      by_cases hρ1 : ρ < 1
      · by_cases hθx : θ ≤ x
        · rw [indicator_of_mem (hD.2 ⟨hρ, hρ1, hθx⟩),
            indicator_of_mem (show ρ ∈ Ioo (0 : ℝ) 1 from ⟨hρ, hρ1⟩),
            indicator_of_mem (show θ ∈ Ioc 0 x from ⟨hθ0, hθx⟩), Pi.one_apply, mul_one,
            ← ENNReal.ofReal_mul hρ.le, ← ENNReal.ofReal_mul (pow_nonneg hρ.le _), mul_pow,
            pow_succ]
          ring_nf
        · rw [indicator_of_notMem (fun h => hθx (hD.1 h).2.2),
            indicator_of_notMem (show θ ∉ Ioc 0 x from fun h => hθx h.2)]
          simp
      · rw [indicator_of_notMem (fun h => hρ1 (hD.1 h).2.1),
          indicator_of_notMem (show ρ ∉ Ioo (0 : ℝ) 1 from fun h => hρ1 h.2)]
        simp
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet key, polarCoord_target,
    Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod_mul ((Measurable.indicator (by fun_prop) measurableSet_Ioo).aemeasurable)
      ((Measurable.indicator (by fun_prop) measurableSet_Ioc).aemeasurable),
    lintegral_indicator measurableSet_Ioo, lintegral_indicator measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.2 Ioo_subset_Ioi_self]
  congr 1
  have hae : (Ioc 0 x ∩ Ioo (-π) π : Set ℝ) =ᵐ[volume] Ioc 0 x := by
    have : (Ioc 0 x ∩ Ioc (-π) π : Set ℝ) = Ioc 0 x :=
      inter_eq_left.2 (Ioc_subset_Ioc (by linarith [Real.pi_pos]) hxπ)
    have h : (Ioc 0 x ∩ Ioo (-π) π : Set ℝ) =ᵐ[volume] (Ioc 0 x ∩ Ioc (-π) π : Set ℝ) :=
      Filter.EventuallyEqSet.inter (Filter.EventuallyEq.refl _ _) Ioo_ae_eq_Ioc
    rwa [this] at h
  rw [setLIntegral_congr hae, intervalIntegral.integral_of_le hx0,
    ofReal_integral_eq_lintegral_ofReal]
  · exact ((Real.continuous_sin.pow n).integrableOn_Icc (a := 0) (b := x)).mono_set
      Ioc_subset_Icc_self
  · refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun t ht => ?_)
    exact pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht.1.le (ht.2.trans hxπ)) _


/-- The (open, truncated) cone over the cap `{∠(·, e) ≤ x}`. -/
private def aux_cone {d : ℕ} (e : E d) (x : ℝ) : Set (E d) :=
  {y | 0 < ‖y‖ ∧ ‖y‖ < 1 ∧ angle y e ≤ x}

private lemma aux_measurableSet_cone {d : ℕ} (e : E d) (x : ℝ) :
    MeasurableSet (aux_cone e x) := by
  have h1 : Measurable fun y : E d => angle y e := by unfold angle; fun_prop
  exact (measurableSet_lt measurable_const measurable_norm).inter
    ((measurableSet_lt measurable_norm measurable_const).inter
      (measurableSet_le h1 measurable_const))

/-- Splitting `E d = ℝ e ⊕ e^⊥`: `(a, w) ↦ a • e + w` is measure preserving. -/
private lemma aux_measurePreserving_split {d : ℕ} {e : E d} (he : ‖e‖ = 1) :
    MeasurePreserving (fun q : ℝ × (ℝ ∙ e)ᗮ => q.1 • e + (q.2 : E d))
      ((volume : Measure ℝ).prod (volume : Measure (ℝ ∙ e)ᗮ)) volume := by
  set S := (ℝ ∙ e)
  have h1 : MeasurePreserving (Prod.map (LinearIsometryEquiv.toSpanUnitSingleton e he)
      (id : S ᗮ → Sᗮ)) ((volume : Measure ℝ).prod (volume : Measure Sᗮ))
      ((volume : Measure S).prod (volume : Measure Sᗮ)) :=
    (LinearIsometryEquiv.measurePreserving _).prod (MeasurePreserving.id _)
  have h2 := (WithLp.volume_preserving_toLp S Sᗮ)
  have h3 := (S.orthogonalDecomposition.symm).measurePreserving
  convert h3.comp (h2.comp h1) using 1
  funext q
  simp


private lemma aux_mem_cone_iff {d : ℕ} {e : E d} (he : ‖e‖ = 1) (x a : ℝ) (w : (ℝ ∙ e)ᗮ) :
    a • e + (w : E d) ∈ aux_cone e x ↔ (a, ‖(w : E d)‖) ∈ aux_D x := by
  have hw0 : ⟪e, (w : E d)⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.1 w.2
  have hw : ⟪a • e, (w : E d)⟫ = 0 := by rw [real_inner_smul_left, hw0, mul_zero]
  have hnorm : ‖a • e + (w : E d)‖ = √(a ^ 2 + ‖(w : E d)‖ ^ 2) := by
    rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq (by positivity) (norm_nonneg _),
      norm_add_sq_eq_norm_sq_add_norm_sq_real hw, norm_smul, he, mul_one, Real.norm_eq_abs]
    rw [abs_mul_abs_self]; ring
  have hinner : ⟪a • e + (w : E d), e⟫ = a := by
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he, real_inner_comm,
      hw0]
    ring
  simp only [aux_cone, aux_D, mem_ofPred_eq, angle, hnorm, hinner, he, mul_one]

private lemma aux_volume_cone {d : ℕ} (hd : 2 ≤ d) {e : E d} (he : ‖e‖ = 1) (x : ℝ) :
    volume (aux_cone e x) =
      (volume : Measure (ℝ ∙ e)ᗮ).toSphere univ * ∫⁻ q, aux_G (d - 2) x q := by
  have hfr : Module.finrank ℝ (ℝ ∙ e)ᗮ = d - 1 := by
    have : Fact (Module.finrank ℝ (E d) = (d - 1) + 1) :=
      ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
    exact Submodule.finrank_orthogonal_span_singleton (by rintro rfl; simp at he)
  have : Nontrivial (ℝ ∙ e)ᗮ :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hK := aux_measurableSet_cone e x
  rw [← lintegral_indicator_one hK,
    ← (aux_measurePreserving_split he).lintegral_comp (measurable_one.indicator hK),
    lintegral_prod (fun q : ℝ × (ℝ ∙ e)ᗮ => (aux_cone e x).indicator 1 (q.1 • e + (q.2 : E d)))
      ((measurable_one.indicator hK).comp
      (aux_measurePreserving_split he).measurable).aemeasurable]
  have hin : ∀ a : ℝ, ∫⁻ w : (ℝ ∙ e)ᗮ, (aux_cone e x).indicator 1 (a • e + (w : E d)) =
      (volume : Measure (ℝ ∙ e)ᗮ).toSphere univ * ∫⁻ r, aux_G (d - 2) x (a, r) := by
    intro a
    have h1 : ∀ w : (ℝ ∙ e)ᗮ, (aux_cone e x).indicator 1 (a • e + (w : E d)) =
        (fun r : ℝ => (aux_D x).indicator (1 : ℝ × ℝ → ENNReal) (a, r)) ‖w‖ := by
      intro w
      by_cases h : a • e + (w : E d) ∈ aux_cone e x
      · rw [indicator_of_mem h]
        exact (indicator_of_mem (s := aux_D x) ((aux_mem_cone_iff he x a w).1 h)
          (1 : ℝ × ℝ → ENNReal)).symm
      · rw [indicator_of_notMem h]
        exact (indicator_of_notMem (s := aux_D x)
          (fun h' => h ((aux_mem_cone_iff he x a w).2 h')) (1 : ℝ × ℝ → ENNReal)).symm
    simp_rw [h1]
    refine (aux_caps_lintegral_fun_norm (f := fun r => (aux_D x).indicator (1 : ℝ × ℝ → ENNReal) (a, r))
      _ ((measurable_one.indicator (aux_measurableSet_D x)).comp measurable_prodMk_left)).trans ?_
    rw [hfr, Nat.sub_sub, ← lintegral_indicator measurableSet_Ioi]
    congr 1
    refine lintegral_congr fun r => ?_
    by_cases hr : r ∈ Ioi (0 : ℝ)
    · simp [aux_G, hr]
    · simp [aux_G, hr]
  simp_rw [hin]
  rw [lintegral_const_mul _ ?_, Measure.volume_eq_prod,
    lintegral_prod _ (aux_measurable_G _ _).aemeasurable]
  exact (aux_measurable_G _ _).lintegral_prod_right'

/-- On the unit sphere, `u ↦ ∠(u, e)` is continuous (for every `e`, including `e = 0`). -/
private lemma aux_angle_continuous {d : ℕ} (e : E d) :
    Continuous fun u : sphere (0 : E d) 1 => angle (u : E d) e := by
  have h : (fun u : sphere (0 : E d) 1 => angle (u : E d) e) =
      fun u : sphere (0 : E d) 1 => Real.arccos (⟪(u : E d), e⟫ / (1 * ‖e‖)) := by
    funext u
    rw [angle, norm_eq_of_mem_sphere u]
  rw [h]
  exact Real.continuous_arccos.comp
    ((continuous_subtype_val.inner continuous_const).div_const _)


open scoped Pointwise in
private lemma aux_smul_cap_eq_cone {d : ℕ} (e : E d) (x : ℝ) :
    Ioo (0 : ℝ) 1 • ((Subtype.val : sphere (0 : E d) 1 → E d) '' cap e x) = aux_cone e x := by
  ext y
  simp only [mem_smul, mem_image]
  constructor
  · rintro ⟨r, ⟨hr0, hr1⟩, _, ⟨u, hu, rfl⟩, rfl⟩
    have hu1 : ‖(u : E d)‖ = 1 := norm_eq_of_mem_sphere u
    refine ⟨?_, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr0, hu1, mul_one]; exact hr0
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr0, hu1, mul_one]; exact hr1
    · rw [angle_smul_left_of_pos _ _ hr0]; exact hu
  · rintro ⟨hy0, hy1, hyx⟩
    refine ⟨‖y‖, ⟨hy0, hy1⟩, _,
      ⟨⟨‖y‖⁻¹ • y, by simp [norm_smul, hy0.ne']⟩, ?_, rfl⟩, ?_⟩
    · show angle (‖y‖⁻¹ • y) e ≤ x
      rwa [angle_smul_left_of_pos _ _ (inv_pos.2 hy0)]
    · simp [smul_smul, hy0.ne']

/-- The cap formula: `ω(Cap(e, x)) = C_d(x)` for a unit `e`, `x ∈ [0, π]`, `d ≥ 2`. -/
theorem omega_cap {d : ℕ} (hd : 2 ≤ d) {e : E d} (he : ‖e‖ = 1) {x : ℝ} (hx0 : 0 ≤ x)
    (hxπ : x ≤ π) : (omega d).real (cap e x) = capMeasure d x := by
  have hd1 : 1 ≤ d := by omega
  have hmeas : ∀ z, MeasurableSet (cap e z) := fun z =>
    (isClosed_le (aux_angle_continuous e) continuous_const).measurableSet
  have hcapπ : cap e π = univ := eq_univ_of_forall fun u => angle_le_pi _ _
  set B := (volume : Measure (ℝ ∙ e)ᗮ).toSphere univ *
    ∫⁻ ρ in Ioo (0 : ℝ) 1, ENNReal.ofReal (ρ ^ (d - 2 + 1)) with hB
  set I : ℝ → ℝ := fun z => ∫ t in (0 : ℝ)..z, Real.sin t ^ (d - 2) with hI
  have hI0 : ∀ z, 0 ≤ z → z ≤ π → 0 ≤ I z := fun z hz0 hzπ =>
    intervalIntegral.integral_nonneg hz0 fun t ht =>
      pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (ht.2.trans hzπ)) _
  have hvol : ∀ z, 0 ≤ z → z ≤ π → (volume : Measure (E d)).toSphere (cap e z) =
      d * (B * ENNReal.ofReal (I z)) := by
    intro z hz0 hzπ
    rw [Measure.toSphere_apply' _ (hmeas z), aux_smul_cap_eq_cone, aux_volume_cone hd he,
      aux_polar _ hz0 hzπ, finrank_euclideanSpace_fin, mul_assoc]
  clear_value B I
  have homega : ∀ z, 0 ≤ z → z ≤ π → (omega d).real (cap e z) =
      ((d : ℝ) * (B.toReal * I π))⁻¹ * ((d : ℝ) * (B.toReal * I z)) := by
    intro z hz0 hzπ
    rw [measureReal_def, omega, Measure.smul_apply, smul_eq_mul, ← hcapπ, hvol z hz0 hzπ,
      hvol π Real.pi_pos.le le_rfl]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (hI0 z hz0 hzπ), ENNReal.toReal_ofReal (hI0 π Real.pi_pos.le le_rfl)]
  have h1 : (omega d).real (cap e π) = 1 := by
    rw [hcapπ, measureReal_def, omega_univ hd1, ENNReal.toReal_one]
  rw [homega π Real.pi_pos.le le_rfl] at h1
  have hne : (d : ℝ) * (B.toReal * I π) ≠ 0 := by
    intro h; rw [h, inv_zero, zero_mul] at h1; exact zero_ne_one h1
  rw [homega x hx0 hxπ, capMeasure]
  have hBne : (d : ℝ) * B.toReal ≠ 0 := by
    intro h; apply hne; rw [← mul_assoc, h, zero_mul]
  have hIne : I π ≠ 0 := by
    intro h; apply hne; rw [h, mul_zero, mul_zero]
  have hB0 : B.toReal ≠ 0 := right_ne_zero_of_mul hBne
  have hd0 : (d : ℝ) ≠ 0 := left_ne_zero_of_mul hBne
  rw [hI] at hIne ⊢
  field_simp

lemma capMeasure_zero (d : ℕ) : capMeasure d 0 = 0 := by simp [capMeasure]

/-- `C_d(π) = 1` for `d ≥ 2` (the integral of `sin^{d−2}` over `[0, π]` is positive). -/
theorem capMeasure_pi {d : ℕ} (hd : 2 ≤ d) : capMeasure d π = 1 := by
  unfold capMeasure
  exact div_self (integral_sin_pow_pos (d - 2)).ne'

theorem capMeasure_mono {d : ℕ} (hd : 2 ≤ d) : MonotoneOn (capMeasure d) (Icc 0 π) := by
  intro x hx y hy hxy
  unfold capMeasure
  refine div_le_div_of_nonneg_right ?_ (integral_sin_pow_pos (d - 2)).le
  refine intervalIntegral.integral_mono_interval le_rfl hx.1 hxy ?_ ?_
  · refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun t ht => ?_)
    exact pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht.1.le (ht.2.trans hy.2)) _
  · exact (Real.continuous_sin.pow _).intervalIntegrable _ _

/-- The cap is closed in the sphere. -/
theorem isClosed_cap {d : ℕ} (e : E d) (x : ℝ) : IsClosed (cap e x) :=
  isClosed_le (aux_angle_continuous e) continuous_const

/-! ### Codes: `α_E`, `G_E`, `θ(E)`, the covering cosine `ζ(E)` -/

/-- `α_E(u) = min_{η ∈ E} ∠(u, η)`, the angle from `u` to the nearest point of the code.
`α_∅ ≡ π` (see the module docstring). -/
def alphaE {d : ℕ} (Ecode : Finset (E d)) (u : E d) : ℝ :=
  if h : Ecode.Nonempty then Ecode.inf' h (fun η => angle u η) else π

/-- `G_E(x) = ω{u : α_E(u) ≤ x}`, the nearest-point distribution of the code. -/
def G {d : ℕ} (Ecode : Finset (E d)) (x : ℝ) : ℝ :=
  (omega d).real {u | alphaE Ecode (u : E d) ≤ x}

/-- `θ(E) = ω{u : α_E(u) ≥ 90°}` (the Key Proposition's `θ`). -/
def thetaCode {d : ℕ} (Ecode : Finset (E d)) : ℝ :=
  (omega d).real {u | π / 2 ≤ alphaE Ecode (u : E d)}

/-- `max_{η ∈ E} ⟨u, η⟩`; `−1` on the empty code (see the module docstring). -/
def maxCos {d : ℕ} (Ecode : Finset (E d)) (u : E d) : ℝ :=
  if h : Ecode.Nonempty then Ecode.sup' h (fun η => ⟪u, η⟫) else -1

/-- The covering cosine `ζ(E) = min_{|u|=1} max_{η ∈ E} ⟨u, η⟩`: the code has a
hole of angular radius `≥ arccos ζ(E)`. -/
def zeta {d : ℕ} (Ecode : Finset (E d)) : ℝ :=
  ⨅ u : sphere (0 : E d) 1, maxCos Ecode (u : E d)

/-- The DP hole threshold `t(L) = (2/√3 − 1)/L`. -/
def tHole (L : ℝ) : ℝ := (2 / Real.sqrt 3 - 1) / L

/-- `α_E` is continuous on the unit sphere. -/
private lemma aux_alphaE_continuous {d : ℕ} (Ecode : Finset (E d)) :
    Continuous fun u : sphere (0 : E d) 1 => alphaE Ecode (u : E d) := by
  unfold alphaE
  by_cases h : Ecode.Nonempty
  · simp only [h, dite_true]
    exact Continuous.finset_inf'_apply h (fun η _ => aux_angle_continuous η)
  · simp only [h, dite_false]
    exact continuous_const

/-- `maxCos E` is continuous on the unit sphere. -/
private lemma aux_maxCos_continuous {d : ℕ} (Ecode : Finset (E d)) :
    Continuous fun u : sphere (0 : E d) 1 => maxCos Ecode (u : E d) := by
  unfold maxCos
  by_cases h : Ecode.Nonempty
  · simp only [h, dite_true]
    exact Continuous.finset_sup'_apply h
      (fun η _ => continuous_subtype_val.inner continuous_const)
  · simp only [h, dite_false]
    exact continuous_const

private lemma aux_alphaE_le_pi {d : ℕ} (Ecode : Finset (E d)) (u : E d) : alphaE Ecode u ≤ π := by
  unfold alphaE
  split_ifs with h
  · obtain ⟨η, hη⟩ := h
    exact (Finset.inf'_le _ hη).trans (angle_le_pi _ _)
  · exact le_rfl

private lemma aux_maxCos_bddBelow {d : ℕ} (Ecode : Finset (E d)) :
    BddBelow (range fun u : sphere (0 : E d) 1 => maxCos Ecode (u : E d)) :=
  (isCompact_range (aux_maxCos_continuous Ecode)).bddBelow

/-- For `d ≥ 1` the covering cosine is attained on the (compact, nonempty) sphere. -/
private lemma aux_zeta_attained {d : ℕ} (hd : 1 ≤ d) (Ecode : Finset (E d)) :
    ∃ u : sphere (0 : E d) 1, maxCos Ecode (u : E d) = zeta Ecode := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hne : (univ : Set (sphere (0 : E d) 1)).Nonempty := by
    obtain ⟨u, hu⟩ := (NormedSpace.sphere_nonempty (x := (0 : E d)) (r := 1)).2 zero_le_one
    exact ⟨⟨u, hu⟩, mem_univ _⟩
  obtain ⟨u, -, hu⟩ :=
    isCompact_univ.exists_isMinOn hne (aux_maxCos_continuous Ecode).continuousOn
  refine ⟨u, le_antisymm ?_ (ciInf_le (aux_maxCos_bddBelow Ecode) u)⟩
  have : Nonempty (sphere (0 : E d) 1) := ⟨u⟩
  exact le_ciInf fun v => hu (mem_univ v)

/-- `zeta_le_iff` under the hypothesis it needs: either the code is nonempty, or `t ≥ −1`
(the empty code has `ζ(∅) = −1`, while the right-hand side holds vacuously). -/
lemma aux_zeta_le_iff {d : ℕ} (hd : 1 ≤ d) (Ecode : Finset (E d)) (t : ℝ)
    (ht : Ecode.Nonempty ∨ -1 ≤ t) :
    zeta Ecode ≤ t ↔ ∃ u : E d, ‖u‖ = 1 ∧ ∀ η ∈ Ecode, ⟪u, η⟫ ≤ t := by
  constructor
  · intro hz
    obtain ⟨u, hu⟩ := aux_zeta_attained hd Ecode
    refine ⟨u, norm_eq_of_mem_sphere u, fun η hη => ?_⟩
    have hne : Ecode.Nonempty := ⟨η, hη⟩
    have h1 : ⟪(u : E d), η⟫ ≤ maxCos Ecode (u : E d) := by
      simp only [maxCos, hne, dite_true]
      exact Finset.le_sup' (fun η => ⟪(u : E d), η⟫) hη
    linarith
  · rintro ⟨u, hu, hut⟩
    have hus : u ∈ sphere (0 : E d) 1 := by simpa using hu
    refine (ciInf_le (aux_maxCos_bddBelow Ecode) ⟨u, hus⟩).trans ?_
    show maxCos Ecode u ≤ t
    by_cases hne : Ecode.Nonempty
    · simp only [maxCos, hne, dite_true]
      exact Finset.sup'_le _ _ hut
    · simp only [maxCos, hne, dite_false]
      exact ht.resolve_left hne

/-- `zeta_mono` under the hypothesis it needs: the smaller code is nonempty, or the larger one
lies in the unit ball (for `E₁ = ∅` one needs `ζ(E₂) ≥ −1`, which fails for `E₂ = {2e}`). -/
lemma aux_zeta_mono {d : ℕ} {E₁ E₂ : Finset (E d)} (h : E₁ ⊆ E₂)
    (h₁ : E₁.Nonempty ∨ ∀ η ∈ E₂, ‖η‖ ≤ 1) : zeta E₁ ≤ zeta E₂ := by
  refine ciInf_mono (aux_maxCos_bddBelow E₁) fun u => ?_
  by_cases hne : E₁.Nonempty
  · simp only [maxCos, hne, hne.mono h, dite_true]
    exact Finset.sup'_mono _ h hne
  · have hb := h₁.resolve_left hne
    simp only [maxCos, hne, dite_false]
    by_cases hne₂ : E₂.Nonempty
    · obtain ⟨η, hη⟩ := hne₂
      have hne₂' : E₂.Nonempty := ⟨η, hη⟩
      simp only [hne₂', dite_true]
      refine le_trans ?_ (Finset.le_sup' (fun η => ⟪(u : E d), η⟫) hη)
      have h1 := real_inner_le_norm (u : E d) (-η)
      rw [inner_neg_right, norm_neg, norm_eq_of_mem_sphere u, one_mul] at h1
      linarith [hb η hη]
    · simp only [hne₂, dite_false, le_refl]

private lemma aux_zeta_empty {d : ℕ} (hd : 1 ≤ d) : zeta (∅ : Finset (E d)) = -1 := by
  obtain ⟨u, hu⟩ := aux_zeta_attained hd (∅ : Finset (E d))
  rw [← hu]
  simp [maxCos]

/-- `zeta_le_iff` as stated is false: `d = 1`, `E = ∅`, `t = −2` (`ζ(∅) = −1 > −2`, while the
right-hand side holds vacuously). Machine-checked counterexample. -/
lemma aux_zeta_le_iff_counterexample :
    ¬ (zeta (∅ : Finset (E 1)) ≤ -2 ↔
      ∃ u : E 1, ‖u‖ = 1 ∧ ∀ η ∈ (∅ : Finset (E 1)), ⟪u, η⟫ ≤ -2) := by
  rw [aux_zeta_empty le_rfl]
  intro h
  have : (-1 : ℝ) ≤ -2 := h.2 ⟨EuclideanSpace.single 0 1, by simp, by simp⟩
  norm_num at this

/-- `zeta_mono` as stated is false: `d = 1`, `E₁ = ∅ ⊆ E₂ = {2e}` (`ζ(E₂) = −2 < −1 = ζ(∅)`).
Machine-checked counterexample. -/
lemma aux_zeta_mono_counterexample :
    ¬ (zeta (∅ : Finset (E 1)) ≤ zeta ({(2 : ℝ) • EuclideanSpace.single 0 1} : Finset (E 1))) := by
  rw [aux_zeta_empty le_rfl]
  intro h
  set e : E 1 := EuclideanSpace.single 0 1
  have he : -e ∈ sphere (0 : E 1) 1 := by simp [e]
  have h2 := ciInf_le (aux_maxCos_bddBelow ({(2 : ℝ) • e} : Finset (E 1))) ⟨-e, he⟩
  have h3 : maxCos ({(2 : ℝ) • e} : Finset (E 1)) (-e) = -2 := by
    simp [maxCos, e, inner_smul_right]
  change zeta _ ≤ maxCos _ (-e) at h2
  linarith

/-- A larger code has a smaller `α`. -/
private lemma aux_alphaE_anti {d : ℕ} {E₁ E₂ : Finset (E d)} (h : E₁ ⊆ E₂) (u : E d) :
    alphaE E₂ u ≤ alphaE E₁ u := by
  by_cases h₁ : E₁.Nonempty
  · have h₂ : E₂.Nonempty := h₁.mono h
    simp only [alphaE, h₁, h₂, dite_true]
    exact Finset.inf'_mono _ h h₁
  · simp only [alphaE, h₁, dite_false]
    exact aux_alphaE_le_pi E₂ u

/-- The sublevel set `{α_E ≤ x}` is the union of the caps of radius `x` about the points of
`E` (for `x < π`; for `x ≥ π` and `E = ∅` the convention `α_∅ = π` makes it the whole sphere). -/
theorem sublevel_alphaE_eq_biUnion_cap {d : ℕ} (Ecode : Finset (E d)) (hne : Ecode.Nonempty)
    (x : ℝ) : {u : sphere (0 : E d) 1 | alphaE Ecode (u : E d) ≤ x} = ⋃ η ∈ Ecode, cap η x := by
  ext u
  simp only [alphaE, hne, dite_true, mem_ofPred_eq, mem_iUnion, cap, exists_prop]
  exact Finset.inf'_le_iff hne

/-- `α_E` is 1-Lipschitz for the angular distance (triangle inequality for `angle`): the fact
behind Lévy's growth constraint (LV). -/
theorem alphaE_le_alphaE_add_angle {d : ℕ} (Ecode : Finset (E d)) {u v : E d} (hu : u ≠ 0)
    (hv : v ≠ 0) : alphaE Ecode u ≤ alphaE Ecode v + angle u v := by
  by_cases h : Ecode.Nonempty
  · obtain ⟨η, hη, hηv⟩ := Finset.exists_mem_eq_inf' h (fun η => angle v η)
    simp only [alphaE, h, dite_true]
    rw [hηv]
    calc Ecode.inf' h (fun η => angle u η) ≤ angle u η := Finset.inf'_le _ hη
      _ ≤ angle u v + angle v η := angle_le_angle_add_angle u v η
      _ = angle v η + angle u v := add_comm _ _
  · simp only [alphaE, h, dite_false]
    linarith [angle_nonneg u v]

theorem isClosed_sublevel_alphaE {d : ℕ} (Ecode : Finset (E d)) (x : ℝ) :
    IsClosed {u : sphere (0 : E d) 1 | alphaE Ecode (u : E d) ≤ x} :=
  isClosed_le (aux_alphaE_continuous Ecode) continuous_const

/-- `θ(E) = 1 − G_E(x)` for every `x < 90°` cannot hold in general; what is true and used is
`θ(E) = ω{α_E ≥ 90°}` versus `G_E(90°) = ω{α_E ≤ 90°}`: they sum to `1 + ω{α_E = 90°}`, and the
level set is `ω`-null for a nonempty code (a finite union of great subspheres). -/
theorem thetaCode_add_G_half_pi {d : ℕ} (hd : 1 ≤ d) (Ecode : Finset (E d))
    (hne : Ecode.Nonempty) (hE : ∀ η ∈ Ecode, ‖η‖ = 1) :
    thetaCode Ecode + G Ecode (π / 2) = 1 := by
  set A := {u : sphere (0 : E d) 1 | π / 2 ≤ alphaE Ecode (u : E d)}
  set B := {u : sphere (0 : E d) 1 | alphaE Ecode (u : E d) ≤ π / 2}
  have hB : MeasurableSet B := (isClosed_sublevel_alphaE Ecode (π / 2)).measurableSet
  have hAB : A ∪ B = univ := eq_univ_of_forall fun u => by
    rcases le_total (π / 2) (alphaE Ecode (u : E d)) with h | h
    · exact Or.inl h
    · exact Or.inr h
  have hsub : A ∩ B ⊆ ⋃ η ∈ Ecode, {u : sphere (0 : E d) 1 | ⟪(u : E d), η⟫ = 0} := by
    rintro u ⟨hA, hB⟩
    obtain ⟨η, hη, hηu⟩ := Finset.exists_mem_eq_inf' hne (fun η => angle (u : E d) η)
    have heq : angle (u : E d) η = π / 2 := by
      have : alphaE Ecode (u : E d) = angle (u : E d) η := by
        simp only [alphaE, hne, dite_true]; exact hηu
      rw [← this]; exact le_antisymm hB hA
    exact mem_biUnion hη ((inner_eq_zero_iff_angle_eq_pi_div_two _ _).2 heq)
  have hnull : omega d (A ∩ B) = 0 := by
    refine measure_mono_null hsub ((measure_biUnion_null_iff Ecode.countable_toSet).2 ?_)
    intro η hη
    have hη0 : η ≠ 0 := by
      intro h0; have := hE η hη; rw [h0, norm_zero] at this; exact zero_ne_one this
    exact omega_hyperplane_null hη0
  have hsum : omega d A + omega d B = 1 := by
    rw [← measure_union_add_inter A hB, hAB, hnull, add_zero, omega_univ hd]
  have h := congrArg ENNReal.toReal hsum
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at h
  exact h

/-- The hole criterion: `ζ(E) ≤ t` iff some unit vector makes angle `≥ arccos t` with every
point of the code (the infimum over the compact sphere is attained; `d ≥ 1`). -/
theorem zeta_le_iff {d : ℕ} (hd : 1 ≤ d) (Ecode : Finset (E d)) {t : ℝ} (ht : -1 ≤ t) :
    zeta Ecode ≤ t ↔ ∃ u : E d, ‖u‖ = 1 ∧ ∀ η ∈ Ecode, ⟪u, η⟫ ≤ t :=
  -- The hypothesis `−1 ≤ t` is needed: without it the empty code
  -- refutes it (`ζ(∅) = −1`, the right side vacuous); `t` is a cosine, so nothing is lost.
  aux_zeta_le_iff hd Ecode t (Or.inr ht)

/-- A subset of a code has a smaller covering cosine: `ζ(E′) ≤ ζ(E)` for `E′ ⊆ E`
(a subset lowers the max). -/
theorem zeta_mono {d : ℕ} {E₁ E₂ : Finset (E d)} (h : E₁ ⊆ E₂) (hE : ∀ η ∈ E₂, ‖η‖ ≤ 1) :
    zeta E₁ ≤ zeta E₂ :=
  -- The hypothesis `‖η‖ ≤ 1` is needed: codes carry no norm hypothesis, and
  -- `E₁ = ∅ ⊆ {2e}` refutes the bare form (`ζ({2e}) = −2 < −1 = ζ(∅)`). The paper's codes are
  -- unit vectors, so `‖η‖ ≤ 1` is free for every consumer.
  aux_zeta_mono h (Or.inr hE)

/-- A subset of a code has a larger `θ`: `θ(E′) ≥ θ(E)` for `E′ ⊆ E`
(so `θ_i > 0 ⟹ θ(E_i) > 0`). -/
theorem thetaCode_anti {d : ℕ} {E₁ E₂ : Finset (E d)} (h : E₁ ⊆ E₂) :
    thetaCode E₂ ≤ thetaCode E₁ := by
  unfold thetaCode
  exact measureReal_mono fun u hu => le_trans hu (aux_alphaE_anti h _)

/-- `G_E` is non-decreasing, `G_E(π) = 1`. -/
theorem G_mono {d : ℕ} (Ecode : Finset (E d)) : Monotone (G Ecode) := by
  intro x y hxy
  unfold G
  exact measureReal_mono fun u hu => le_trans hu hxy

theorem G_pi {d : ℕ} (hd : 1 ≤ d) (Ecode : Finset (E d)) : G Ecode π = 1 := by
  have h : {u : sphere (0 : E d) 1 | alphaE Ecode (u : E d) ≤ π} = univ :=
    eq_univ_of_forall fun u => aux_alphaE_le_pi Ecode u
  rw [G, h, measureReal_def, omega_univ hd, ENNReal.toReal_one]

end Sausage
