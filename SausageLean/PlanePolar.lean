module

public import SausageLean.ConeVolume

@[expose] public section

/-!
# Polar coordinates about a subspace: the law of the orthogonal projection of `ω`

For a subspace `K ⊆ E d` with `1 ≤ k := dim K ≤ d − 1`, write `u ∈ S^{d−1}` as
`u = cos φ · v + sin φ · w`, `v ∈ S(K)`, `w ∈ S(K^⊥)`, `φ ∈ (0, π/2)`. Then `dω = ρ_{k,d}(φ) dφ
ds_K(v) ds_{K^⊥}(w)` with `ρ_{k,d}(φ) ∝ cos^{k−1}φ sin^{d−k−1}φ` — in
the angular variable `t = cos φ = |P_K u|` (density `(d − 2) t (1 − t²)^{(d−4)/2}` for `k = 2`).
Only the
law of the projection `P_K u = cos φ · v` is stated (`map_starProjection_omega`); the `w` factor is
integrated out. The proof is `GeodesicPolar.lean`'s with the line `ℝ η` replaced by `K`: the cone
integral `∫ 1_{|x|<1} F(P_K x/|x|) dx` evaluated by `measurePreserving_homeomorphUnitSphereProd` on
`E d`, and through the measure-preserving splitting `K × K^⊥ ≃ E d` by polar coordinates in `K`
and in `K^⊥` (`lintegral_eq_lintegral_toSphere` twice) and polar coordinates in the `(r₁, r₂)`
quadrant with the weight `r₁^{k−1} r₂^{d−k−1}`; every constant cancels against `ω(univ) = s_K(univ)
= s_{K^⊥}(univ) = 1`.

Consumer: the two-claimant closed form on `[90°, 180°]` (`PairClosed.lean`), with `K` the plane
of the pair.
-/

open MeasureTheory Metric Set InnerProductGeometry
open scoped RealInnerProductSpace Real ENNReal

noncomputable section

namespace Sausage

variable {d : ℕ}

/-! ### The orthogonal splitting `K × K^⊥ ≃ E d` -/

/-- `(y, z) ↦ y + z`, the splitting along a subspace `K`, as a continuous linear equivalence. -/
def splitEquivK (K : Submodule ℝ (E d)) : (K × Kᗮ) ≃L[ℝ] E d :=
  (Submodule.prodEquivOfIsCompl K Kᗮ (Submodule.isCompl_orthogonal K)).toContinuousLinearEquiv

@[simp]
theorem splitEquivK_apply (K : Submodule ℝ (E d)) (y : K) (z : Kᗮ) :
    splitEquivK K (y, z) = (y : E d) + (z : E d) := by
  simp [splitEquivK, Submodule.coe_prodEquivOfIsCompl']

/-- The splitting is measure preserving (`‖y + z‖² = ‖y‖² + ‖z‖²`, `WithLp.volume_preserving_toLp`;
the proof of `measurePreserving_splitEquiv` in `ConeVolume.lean`, with `K` for `ℝ η`). -/
theorem measurePreserving_splitEquivK (K : Submodule ℝ (E d)) :
    MeasurePreserving (splitEquivK K) ((volume : Measure K).prod (volume : Measure Kᗮ))
      (volume : Measure (E d)) := by
  let f : WithLp 2 (K × Kᗮ) ≃ₗ[ℝ] E d :=
    (WithLp.linearEquiv 2 ℝ (K × Kᗮ)).trans (splitEquivK K).toLinearEquiv
  have hf : ∀ x y, ⟪f x, f y⟫ = ⟪x, y⟫ := by
    rintro ⟨a, b⟩ ⟨a', b'⟩
    change ⟪splitEquivK K (a, b), splitEquivK K (a', b')⟫ = _
    rw [WithLp.prod_inner_apply, splitEquivK_apply, splitEquivK_apply]
    have h1 : ⟪(a : E d), (b' : E d)⟫ = 0 := Submodule.inner_right_of_mem_orthogonal a.2 b'.2
    have h2 : ⟪(b : E d), (a' : E d)⟫ = 0 := Submodule.inner_left_of_mem_orthogonal a'.2 b.2
    simp only [inner_add_left, inner_add_right, h1, h2, Submodule.coe_inner]
    ring
  have h := ((f.isometryOfInner hf).measurePreserving).comp
    (WithLp.volume_preserving_toLp (↥K) (↥Kᗮ))
  convert h using 1
  funext p
  rfl

theorem finrank_orthogonal_eq (K : Submodule ℝ (E d)) :
    Module.finrank ℝ Kᗮ = d - Module.finrank ℝ K := by
  have h := Submodule.finrank_add_finrank_orthogonal K
  rw [finrank_euclideanSpace_fin] at h
  omega

/-- `P_K (y + z) = y` for `y ∈ K`, `z ∈ K^⊥`. -/
theorem starProjection_add_of_mem (K : Submodule ℝ (E d)) {y z : E d} (hy : y ∈ K) (hz : z ∈ Kᗮ) :
    K.starProjection (y + z) = y := by
  rw [map_add, Submodule.starProjection_eq_self_iff.2 hy,
    (Submodule.starProjection_apply_eq_zero_iff K).2 hz, add_zero]

/-! ### Polar coordinates in the positive quadrant, with weights -/

/-- `(r₁, r₂) = ρ (cos φ, sin φ)`, `ρ > 0`, `φ ∈ (0, π/2)`, with the weight `r₁^m r₂^n`
(`lintegral_halfplane_polar` with both coordinates weighted and both positive). -/
theorem lintegral_quadrant_polar (m n : ℕ) {G : ℝ × ℝ → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ r₁ in Ioi (0 : ℝ), ∫⁻ r₂ in Ioi (0 : ℝ), G (r₁, r₂) * ENNReal.ofReal (r₁ ^ m * r₂ ^ n) =
      ∫⁻ ρ in Ioi (0 : ℝ), ∫⁻ φ in Ioo (0 : ℝ) (π / 2),
        G (ρ * Real.cos φ, ρ * Real.sin φ) *
          ENNReal.ofReal (ρ ^ (m + n + 1) * (Real.cos φ ^ m * Real.sin φ ^ n)) := by
  set f : ℝ × ℝ → ℝ≥0∞ := {q : ℝ × ℝ | 0 < q.1 ∧ 0 < q.2}.indicator
    (fun q => G q * ENNReal.ofReal (q.1 ^ m * q.2 ^ n)) with hf
  have hfm : Measurable f :=
    (hG.mul (by fun_prop)).indicator ((measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_const measurable_snd))
  set S : Set (ℝ × ℝ) := Prod.snd ⁻¹' Ioo (0 : ℝ) (π / 2) with hS
  set k : ℝ × ℝ → ℝ≥0∞ := S.indicator (fun p => G (p.1 * Real.cos p.2, p.1 * Real.sin p.2) *
    ENNReal.ofReal (p.1 ^ (m + n + 1) * (Real.cos p.2 ^ m * Real.sin p.2 ^ n))) with hk
  have hkm : Measurable k :=
    (hG.comp (by fun_prop)).mul (by fun_prop) |>.indicator (measurable_snd measurableSet_Ioo)
  have key : ∀ p ∈ polarCoord.target, ENNReal.ofReal p.1 • f (polarCoord.symm p) = k p := by
    rintro ⟨ρ, θ⟩ ⟨hρ, hθ⟩
    simp only [mem_Ioi] at hρ
    simp only [mem_Ioo] at hθ
    simp only [polarCoord_symm_apply, hf, hk, hS, smul_eq_mul, indicator, mem_ofPred_eq,
      mem_preimage, mem_Ioo]
    rcases le_or_gt θ 0 with hθ0 | hθ0
    · have hs : Real.sin θ ≤ 0 := Real.sin_nonpos_of_nonpos_of_neg_pi_le hθ0 hθ.1.le
      have h1 : ¬ (0 < ρ * Real.cos θ ∧ 0 < ρ * Real.sin θ) := fun h =>
        absurd h.2 (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos hρ.le hs))
      have h2 : ¬ (0 < θ ∧ θ < π / 2) := fun h => absurd h.1 (not_lt.2 hθ0)
      simp [h1, h2]
    rcases le_or_gt (π / 2) θ with hθ1 | hθ1
    · have hc : Real.cos θ ≤ 0 :=
        Real.cos_nonpos_of_pi_div_two_le_of_le hθ1 (by linarith [Real.pi_pos])
      have h1 : ¬ (0 < ρ * Real.cos θ ∧ 0 < ρ * Real.sin θ) := fun h =>
        absurd h.1 (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos hρ.le hc))
      have h2 : ¬ (0 < θ ∧ θ < π / 2) := fun h => absurd h.2 (not_lt.2 hθ1)
      simp [h1, h2]
    have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ1⟩
    have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθ.2
    have h1 : 0 < ρ * Real.cos θ ∧ 0 < ρ * Real.sin θ := ⟨mul_pos hρ hc, mul_pos hρ hs⟩
    simp only [h1, hθ0, hθ1, and_self, ↓reduceIte]
    rw [← mul_assoc, mul_comm (ENNReal.ofReal ρ), mul_assoc, ← ENNReal.ofReal_mul hρ.le]
    congr 2
    ring
  calc ∫⁻ r₁ in Ioi (0 : ℝ), ∫⁻ r₂ in Ioi (0 : ℝ), G (r₁, r₂) * ENNReal.ofReal (r₁ ^ m * r₂ ^ n)
      = ∫⁻ r₁, (Ioi (0 : ℝ)).indicator (fun r₁ => ∫⁻ r₂ in Ioi (0 : ℝ),
          G (r₁, r₂) * ENNReal.ofReal (r₁ ^ m * r₂ ^ n)) r₁ :=
        (lintegral_indicator measurableSet_Ioi _).symm
    _ = ∫⁻ r₁, ∫⁻ r₂, f (r₁, r₂) := by
        refine lintegral_congr fun r₁ => ?_
        by_cases h : (0 : ℝ) < r₁
        · rw [indicator_of_mem (show r₁ ∈ Ioi (0 : ℝ) from h),
            ← lintegral_indicator measurableSet_Ioi]
          refine lintegral_congr fun r₂ => ?_
          simp [hf, indicator, h]
        · rw [indicator_of_notMem (show r₁ ∉ Ioi (0 : ℝ) from h)]
          simp [hf, h]
    _ = ∫⁻ q, f q := by rw [Measure.volume_eq_prod, lintegral_prod _ hfm.aemeasurable]
    _ = ∫⁻ p in polarCoord.target, k p := by
        rw [← lintegral_comp_polarCoord_symm f]
        exact setLIntegral_congr_fun polarCoord.open_target.measurableSet key
    _ = ∫⁻ ρ in Ioi (0 : ℝ), ∫⁻ θ in Ioo (-π) π, k (ρ, θ) := by
        rw [polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict,
          lintegral_prod _ hkm.aemeasurable]
    _ = _ := by
        refine lintegral_congr fun ρ => ?_
        have h1 : ∀ θ, k (ρ, θ) = (Ioo (0 : ℝ) (π / 2)).indicator (fun θ =>
            G (ρ * Real.cos θ, ρ * Real.sin θ) *
              ENNReal.ofReal (ρ ^ (m + n + 1) * (Real.cos θ ^ m * Real.sin θ ^ n))) θ :=
          fun θ => rfl
        simp_rw [h1]
        rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
          inter_eq_left.2 (Ioo_subset_Ioo (by linarith [Real.pi_pos])
            (by linarith [Real.pi_pos]))]

/-! ### The law of the projection -/

/-- `B_{k,d} = ∫_0^{π/2} cos^{k−1}φ sin^{d−k−1}φ dφ`, the normalising constant. -/
def projConst (k d : ℕ) : ℝ :=
  ∫ φ in (0 : ℝ)..(π / 2), Real.cos φ ^ (k - 1) * Real.sin φ ^ (d - k - 1)

theorem projConst_pos (k d : ℕ) : 0 < projConst k d := by
  refine intervalIntegral.intervalIntegral_pos_of_pos_on
    (((Real.continuous_cos.pow _).mul (Real.continuous_sin.pow _)).intervalIntegrable _ _)
    (fun x hx => mul_pos (pow_pos (Real.cos_pos_of_mem_Ioo
      ⟨by linarith [Real.pi_pos, hx.1], hx.2⟩) _)
      (pow_pos (Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [Real.pi_pos, hx.2])) _))
    (by positivity)

/-- `∫⁻_{(a, b)} ofReal f = ofReal (∫_a^b f)` for continuous `f ≥ 0` on `[a, b]`. -/
private lemma aux_pp_lintegral_Ioo {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ} (hf : Continuous f)
    (h0 : ∀ x ∈ Icc a b, 0 ≤ f x) :
    ∫⁻ x in Ioo a b, ENNReal.ofReal (f x) = ENNReal.ofReal (∫ x in a..b, f x) := by
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo,
    ofReal_integral_eq_lintegral_ofReal (hf.integrableOn_Icc.mono_set Ioo_subset_Icc_self)]
  exact (ae_restrict_iff' measurableSet_Ioo).2
    (Filter.Eventually.of_forall fun x hx => h0 x (Ioo_subset_Icc_self hx))

/-- The weight `cos^m φ sin^n φ` is nonnegative on `[0, π/2]`. -/
private lemma aux_pp_weight_nonneg (m n : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (π / 2)) :
    0 ≤ Real.cos x ^ m * Real.sin x ^ n :=
  mul_nonneg (pow_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hx.1], hx.2⟩) _)
    (pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hx.1 (by linarith [Real.pi_pos, hx.2])) _)

/-- `∫⁻_{(0, π/2)} cos^{k−1} sin^{d−k−1} = ofReal B_{k,d}`. -/
private lemma aux_pp_lintegral_weight (k d : ℕ) :
    ∫⁻ x in Ioo (0 : ℝ) (π / 2), ENNReal.ofReal (Real.cos x ^ (k - 1) * Real.sin x ^ (d - k - 1)) =
      ENNReal.ofReal (projConst k d) :=
  aux_pp_lintegral_Ioo (by positivity) ((Real.continuous_cos.pow _).mul (Real.continuous_sin.pow _))
    fun _ hx => aux_pp_weight_nonneg _ _ hx

/-- The law of the polar angle `φ` of the projection: Lebesgue measure on `(0, π/2)` with density
`cos^{k−1}φ sin^{d−k−1}φ / B_{k,d}`. -/
def projAngleLaw (k d : ℕ) : Measure ℝ :=
  ((volume : Measure ℝ).restrict (Ioo 0 (π / 2))).withDensity fun φ =>
    ENNReal.ofReal (Real.cos φ ^ (k - 1) * Real.sin φ ^ (d - k - 1) / projConst k d)

theorem projAngleLaw_univ (k d : ℕ) : projAngleLaw k d univ = 1 := by
  have hB := projConst_pos k d
  rw [projAngleLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    aux_pp_lintegral_Ioo (by positivity) (f := fun x =>
      Real.cos x ^ (k - 1) * Real.sin x ^ (d - k - 1) / projConst k d)
      (((Real.continuous_cos.pow _).mul (Real.continuous_sin.pow _)).div_const _) fun x hx =>
      div_nonneg (aux_pp_weight_nonneg _ _ hx) hB.le,
    intervalIntegral.integral_div, ← projConst, div_self hB.ne', ENNReal.ofReal_one]

instance projAngleLaw_isProbabilityMeasure (k d : ℕ) : IsProbabilityMeasure (projAngleLaw k d) :=
  ⟨projAngleLaw_univ k d⟩

/-- Bochner integral against `projAngleLaw` as a weighted interval integral (any `f`). -/
theorem integral_projAngleLaw (k d : ℕ) (f : ℝ → ℝ) :
    ∫ φ, f φ ∂(projAngleLaw k d) =
      (∫ φ in (0 : ℝ)..(π / 2), f φ * (Real.cos φ ^ (k - 1) * Real.sin φ ^ (d - k - 1))) /
        projConst k d := by
  have hB := projConst_pos k d
  have hρ : Measurable fun x => Real.toNNReal
      (Real.cos x ^ (k - 1) * Real.sin x ^ (d - k - 1) / projConst k d) :=
    ((((Real.continuous_cos.pow _).mul (Real.continuous_sin.pow _)).div_const _).measurable
      ).real_toNNReal
  have h : projAngleLaw k d = ((volume : Measure ℝ).restrict (Ioo 0 (π / 2))).withDensity
      fun x => ((Real.toNNReal (Real.cos x ^ (k - 1) * Real.sin x ^ (d - k - 1) /
        projConst k d) : NNReal) : ℝ≥0∞) := rfl
  rw [h, integral_withDensity_eq_integral_smul hρ]
  rw [setIntegral_congr_fun measurableSet_Ioo (g := fun x =>
    f x * (Real.cos x ^ (k - 1) * Real.sin x ^ (d - k - 1)) / projConst k d) fun x hx => by
      rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _
        (div_nonneg (aux_pp_weight_nonneg _ _ (Ioo_subset_Icc_self hx)) hB.le)]
      ring]
  rw [integral_div, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by positivity)]

/-- The chart `(v, φ) ↦ cos φ · v` from `S(K) × ℝ` into `E d`. -/
def projChart (K : Submodule ℝ (E d)) : sphere (0 : K) 1 × ℝ → E d :=
  fun p => Real.cos p.2 • ((p.1 : K) : E d)

theorem measurable_projChart (K : Submodule ℝ (E d)) : Measurable (projChart K) := by
  unfold projChart
  fun_prop

/-! ### The core computation: the cone integral evaluated twice -/

/-- `lintegral` against `projAngleLaw` as a weighted Lebesgue integral over `(0, π/2)`. -/
private lemma aux_pp_lintegral_projAngleLaw (k d : ℕ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ φ, f φ ∂(projAngleLaw k d) = ∫⁻ φ in Ioo (0 : ℝ) (π / 2),
      f φ * ENNReal.ofReal (Real.cos φ ^ (k - 1) * Real.sin φ ^ (d - k - 1) / projConst k d) := by
  unfold projAngleLaw
  rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf]
  simp only [Pi.mul_apply, mul_comm]

/-- The cone integrand `g(x) = 1_{(0,1)}(‖x‖) · F(‖x‖⁻¹ P_K x)`. -/
private def aux_pp_g (K : Submodule ℝ (E d)) (F : E d → ℝ≥0∞) (x : E d) : ℝ≥0∞ :=
  (Ioo (0 : ℝ) 1).indicator 1 ‖x‖ * F (‖x‖⁻¹ • K.starProjection x)

private lemma aux_pp_measurable_g (K : Submodule ℝ (E d)) {F : E d → ℝ≥0∞} (hF : Measurable F) :
    Measurable (aux_pp_g K F) :=
  ((measurable_one.indicator measurableSet_Ioo).comp measurable_norm).mul
    (hF.comp (measurable_norm.inv.smul K.starProjection.continuous.measurable))

private lemma aux_pp_g_smul (K : Submodule ℝ (E d)) (F : E d → ℝ≥0∞) {r : ℝ} (hr : 0 < r)
    {u : E d} (hu : ‖u‖ = 1) :
    aux_pp_g K F (r • u) = (Ioo (0 : ℝ) 1).indicator 1 r * F (K.starProjection u) := by
  rw [aux_pp_g, norm_smul, Real.norm_eq_abs, abs_of_pos hr, hu, mul_one, map_smul, smul_smul,
    inv_mul_cancel₀ hr.ne', one_smul]

/-- The cone integrand in the `(r₁, r₂)` quadrant along `r₁ v + r₂ w`; it does not see `w`. -/
private def aux_pp_G (F : E d → ℝ≥0∞) (v : E d) (q : ℝ × ℝ) : ℝ≥0∞ :=
  (Ioo (0 : ℝ) 1).indicator 1 (√(q.1 ^ 2 + q.2 ^ 2)) * F ((√(q.1 ^ 2 + q.2 ^ 2))⁻¹ • (q.1 • v))

private lemma aux_pp_measurable_G {F : E d → ℝ≥0∞} (hF : Measurable F) (v : E d) :
    Measurable (aux_pp_G F v) := by
  unfold aux_pp_G
  have hs : Measurable fun q : ℝ × ℝ => √(q.1 ^ 2 + q.2 ^ 2) := by fun_prop
  exact ((measurable_one.indicator measurableSet_Ioo).comp hs).mul
    (hF.comp (hs.inv.smul (measurable_fst.smul_const v)))

private lemma aux_pp_g_eq_G (K : Submodule ℝ (E d)) (F : E d → ℝ≥0∞) {v w : E d} (hvK : v ∈ K)
    (hwK : w ∈ Kᗮ) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (r₁ r₂ : ℝ) :
    aux_pp_g K F (r₁ • v + r₂ • w) = aux_pp_G F v (r₁, r₂) := by
  have hn : ‖r₁ • v + r₂ • w‖ = √(r₁ ^ 2 + r₂ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_add_sq_real,
      Submodule.inner_right_of_mem_orthogonal (K.smul_mem r₁ hvK) (Kᗮ.smul_mem r₂ hwK),
      mul_zero, add_zero, norm_smul, norm_smul, hv, hw, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_one, mul_one, sq_abs, sq_abs]
  rw [aux_pp_g, aux_pp_G, hn,
    starProjection_add_of_mem K (K.smul_mem r₁ hvK) (Kᗮ.smul_mem r₂ hwK)]

private lemma aux_pp_G_polar (F : E d → ℝ≥0∞) (v : E d) {ρ : ℝ} (hρ : 0 < ρ) (φ : ℝ) :
    aux_pp_G F v (ρ * Real.cos φ, ρ * Real.sin φ) =
      (Ioo (0 : ℝ) 1).indicator 1 ρ * F (Real.cos φ • v) := by
  have h : √((ρ * Real.cos φ) ^ 2 + (ρ * Real.sin φ) ^ 2) = ρ := by
    rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one, Real.sqrt_sq hρ.le]
  rw [aux_pp_G, h, smul_smul, ← mul_assoc, inv_mul_cancel₀ hρ.ne', one_mul]

/-- The radial factor `J = ∫_0^∞ 1_{(0,1)}(r) r^{d−1} dr = 1/d` is positive and finite. -/
private lemma aux_pp_J (d : ℕ) :
    (∫⁻ r in Ioi (0 : ℝ), (Ioo (0 : ℝ) 1).indicator 1 r * ENNReal.ofReal (r ^ (d - 1))) ≠ 0 ∧
    (∫⁻ r in Ioi (0 : ℝ), (Ioo (0 : ℝ) 1).indicator 1 r * ENNReal.ofReal (r ^ (d - 1))) ≠ ⊤ := by
  have h1 : ∀ r : ℝ, (Ioo (0 : ℝ) 1).indicator 1 r * ENNReal.ofReal (r ^ (d - 1)) =
      (Ioo (0 : ℝ) 1).indicator (fun r => ENNReal.ofReal (r ^ (d - 1))) r := by
    intro r
    by_cases hr : r ∈ Ioo (0 : ℝ) 1 <;> simp [hr]
  simp_rw [h1]
  rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_left.2 Ioo_subset_Ioi_self,
    aux_pp_lintegral_Ioo zero_le_one (continuous_pow _) fun x hx => pow_nonneg hx.1 _,
    integral_pow]
  refine ⟨?_, ENNReal.ofReal_ne_top⟩
  rw [Ne, ENNReal.ofReal_eq_zero, not_le]
  simp only [one_pow, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true,
    zero_pow, sub_zero]
  positivity

/-- **The core identity** with the unnormalised cone measures:
`∫ F(P_K u) dtoSphere_E = s_{K^⊥}(univ) · ∫_{S(K)} ∫_0^{π/2} F(cos φ v) cos^{k−1}φ sin^{d−k−1}φ dφ
dtoSphere_K(v)`. -/
private lemma aux_pp_core (K : Submodule ℝ (E d)) (hk : 1 ≤ Module.finrank ℝ K)
    (hkd : Module.finrank ℝ K + 1 ≤ d) {F : E d → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ u, F (K.starProjection (u : E d)) ∂((volume : Measure (E d)).toSphere) =
      (volume : Measure Kᗮ).toSphere univ * ∫⁻ v, (∫⁻ φ in Ioo (0 : ℝ) (π / 2),
        F (Real.cos φ • ((v : K) : E d)) * ENNReal.ofReal (Real.cos φ ^ (Module.finrank ℝ K - 1) *
          Real.sin φ ^ (d - Module.finrank ℝ K - 1))) ∂((volume : Measure K).toSphere) := by
  set k := Module.finrank ℝ K with hkdef
  have hfr : Module.finrank ℝ Kᗮ = d - k := finrank_orthogonal_eq K
  have : Nontrivial K := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have : Nontrivial Kᗮ := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have : Nontrivial (E d) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  set g := aux_pp_g K F with hgdef
  have hg : Measurable g := aux_pp_measurable_g K hF
  set J := ∫⁻ r in Ioi (0 : ℝ), (Ioo (0 : ℝ) 1).indicator 1 r * ENNReal.ofReal (r ^ (d - 1))
    with hJdef
  obtain ⟨hJ0, hJtop⟩ := aux_pp_J d
  have hind : Measurable fun r : ℝ =>
      (Ioo (0 : ℝ) 1).indicator 1 r * ENNReal.ofReal (r ^ (d - 1)) :=
    (measurable_one.indicator measurableSet_Ioo).mul (by fun_prop)
  set T := (volume : Measure Kᗮ).toSphere univ with hTdef
  have hTtop : T ≠ ⊤ := measure_ne_top _ _
  set Φ : sphere (0 : K) 1 → ℝ≥0∞ := fun v => ∫⁻ φ in Ioo (0 : ℝ) (π / 2),
    F (Real.cos φ • ((v : K) : E d)) *
      ENNReal.ofReal (Real.cos φ ^ (k - 1) * Real.sin φ ^ (d - k - 1)) with hΦdef
  have hFφ : Measurable fun p : sphere (0 : K) 1 × ℝ =>
      F (Real.cos p.2 • ((p.1 : K) : E d)) *
        ENNReal.ofReal (Real.cos p.2 ^ (k - 1) * Real.sin p.2 ^ (d - k - 1)) :=
    (hF.comp (measurable_projChart K)).mul (by fun_prop)
  have hΦ : Measurable Φ := hFφ.lintegral_prod_right'
  -- (b) the cone integral by polar coordinates in `E d`
  have hb : ∫⁻ x, g x =
      (∫⁻ u, F (K.starProjection (u : E d)) ∂((volume : Measure (E d)).toSphere)) * J := by
    have hFP : Measurable fun u : sphere (0 : E d) 1 => F (K.starProjection (u : E d)) :=
      hF.comp (K.starProjection.continuous.measurable.comp measurable_subtype_coe)
    rw [lintegral_eq_lintegral_toSphere hg, finrank_euclideanSpace_fin,
      ← lintegral_mul_const _ hFP]
    refine lintegral_congr fun u => ?_
    rw [hJdef, ← lintegral_const_mul _ hind]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    rw [hgdef, aux_pp_g_smul K F hr (norm_eq_of_mem_sphere u)]
    ring
  -- (c) the cone integral through the splitting `K × K^⊥`, polar coordinates in `K`, in `K^⊥`
  -- and in the `(r₁, r₂)` quadrant
  have hH : Measurable fun y : K => ∫⁻ z : Kᗮ, g ((y : E d) + (z : E d)) :=
    (hg.comp (by fun_prop : Measurable fun p : K × Kᗮ => (p.1 : E d) + (p.2 : E d))
      ).lintegral_prod_right'
  have hc : ∫⁻ x, g x = J * (T * ∫⁻ v, Φ v ∂((volume : Measure K).toSphere)) := by
    calc ∫⁻ x, g x = ∫⁻ p, g (splitEquivK K p) ∂((volume : Measure K).prod
          (volume : Measure Kᗮ)) := ((measurePreserving_splitEquivK K).lintegral_comp hg).symm
      _ = ∫⁻ y : K, ∫⁻ z : Kᗮ, g ((y : E d) + (z : E d)) := by
          rw [lintegral_prod (fun p => g (splitEquivK K p))
            (hg.comp (splitEquivK K).continuous.measurable).aemeasurable]
          simp only [splitEquivK_apply]
      _ = ∫⁻ v, (∫⁻ r₁ in Ioi (0 : ℝ), (∫⁻ z : Kᗮ, g (r₁ • ((v : K) : E d) + (z : E d))) *
            ENNReal.ofReal (r₁ ^ (k - 1))) ∂((volume : Measure K).toSphere) := by
          rw [lintegral_eq_lintegral_toSphere hH]
          simp only [Submodule.coe_smul]
          rw [← hkdef]
      _ = ∫⁻ v, (∫⁻ r₁ in Ioi (0 : ℝ), (T * ∫⁻ r₂ in Ioi (0 : ℝ),
            aux_pp_G F ((v : K) : E d) (r₁, r₂) * ENNReal.ofReal (r₂ ^ (d - k - 1))) *
            ENNReal.ofReal (r₁ ^ (k - 1))) ∂((volume : Measure K).toSphere) := by
          refine lintegral_congr fun v => lintegral_congr fun r₁ => ?_
          congr 1
          rw [lintegral_eq_lintegral_toSphere (h := fun z : Kᗮ => g (r₁ • ((v : K) : E d) +
            (z : E d))) (hg.comp (by fun_prop)), hfr]
          have hv : ‖((v : K) : E d)‖ = 1 := by
            rw [Submodule.norm_coe]; exact norm_eq_of_mem_sphere v
          have hw : ∀ w : sphere (0 : Kᗮ) 1, ‖((w : Kᗮ) : E d)‖ = 1 := fun w => by
            rw [Submodule.norm_coe]; exact norm_eq_of_mem_sphere w
          have hcongr : ∀ w : sphere (0 : Kᗮ) 1, (∫⁻ r₂ in Ioi (0 : ℝ),
              g (r₁ • ((v : K) : E d) + (((r₂ • (w : Kᗮ)) : Kᗮ) : E d)) *
                ENNReal.ofReal (r₂ ^ (d - k - 1))) = ∫⁻ r₂ in Ioi (0 : ℝ),
              aux_pp_G F ((v : K) : E d) (r₁, r₂) * ENNReal.ofReal (r₂ ^ (d - k - 1)) := by
            intro w
            refine lintegral_congr fun r₂ => ?_
            rw [Submodule.coe_smul, hgdef,
              aux_pp_g_eq_G K F (v : K).2 (w : Kᗮ).2 hv (hw w) r₁ r₂]
          simp_rw [hcongr]
          rw [lintegral_const, mul_comm]
      _ = T * ∫⁻ v, (∫⁻ r₁ in Ioi (0 : ℝ), ∫⁻ r₂ in Ioi (0 : ℝ),
            aux_pp_G F ((v : K) : E d) (r₁, r₂) *
              ENNReal.ofReal (r₁ ^ (k - 1) * r₂ ^ (d - k - 1)))
            ∂((volume : Measure K).toSphere) := by
          rw [← lintegral_const_mul' _ _ hTtop]
          refine lintegral_congr fun v => ?_
          rw [← lintegral_const_mul' _ _ hTtop]
          refine setLIntegral_congr_fun measurableSet_Ioi fun r₁ hr₁ => ?_
          rw [mul_assoc, ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
          congr 1
          refine lintegral_congr fun r₂ => ?_
          rw [ENNReal.ofReal_mul (pow_nonneg (le_of_lt hr₁) _)]
          ring
      _ = T * ∫⁻ v, (∫⁻ ρ in Ioi (0 : ℝ), ∫⁻ φ in Ioo (0 : ℝ) (π / 2),
            aux_pp_G F ((v : K) : E d) (ρ * Real.cos φ, ρ * Real.sin φ) *
              ENNReal.ofReal (ρ ^ (k - 1 + (d - k - 1) + 1) *
                (Real.cos φ ^ (k - 1) * Real.sin φ ^ (d - k - 1))))
            ∂((volume : Measure K).toSphere) := by
          refine congrArg (T * ·) ?_
          exact lintegral_congr fun v =>
            lintegral_quadrant_polar (k - 1) (d - k - 1) (aux_pp_measurable_G hF _)
      _ = T * ∫⁻ v, J * Φ v ∂((volume : Measure K).toSphere) := by
          refine congrArg (T * ·) ?_
          refine lintegral_congr fun v => ?_
          rw [hJdef, ← lintegral_mul_const _ hind]
          refine setLIntegral_congr_fun measurableSet_Ioi fun ρ hρ => ?_
          have hφm : Measurable fun φ : ℝ => F (Real.cos φ • ((v : K) : E d)) *
              ENNReal.ofReal (Real.cos φ ^ (k - 1) * Real.sin φ ^ (d - k - 1)) :=
            (hF.comp (Real.measurable_cos.smul_const _)).mul (by fun_prop)
          rw [hΦdef]
          beta_reduce
          rw [← lintegral_const_mul _ hφm]
          refine setLIntegral_congr_fun measurableSet_Ioo fun φ _ => ?_
          rw [aux_pp_G_polar F _ hρ, show k - 1 + (d - k - 1) + 1 = d - 1 by omega,
            ENNReal.ofReal_mul (pow_nonneg (le_of_lt hρ) _)]
          ring
      _ = J * (T * ∫⁻ v, Φ v ∂((volume : Measure K).toSphere)) := by
          rw [lintegral_const_mul _ hΦ]
          ring
  have h := hc
  rw [hb, mul_comm J] at h
  exact (ENNReal.mul_left_inj hJ0 hJtop).1 h

/-- **The normalised identity**: for measurable `F : E d → [0, ∞]`,
`∫ F(P_K u) dω = ∫_{S(K)} ∫_0^{π/2} F(cos φ v) cos^{k−1}φ sin^{d−k−1}φ / B_{k,d} dφ ds_K(v)`. -/
private lemma aux_pp_lintegral (K : Submodule ℝ (E d)) (hk : 1 ≤ Module.finrank ℝ K)
    (hkd : Module.finrank ℝ K + 1 ≤ d) {F : E d → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ u, F (K.starProjection (u : E d)) ∂(omega d) =
      ∫⁻ v, (∫⁻ φ in Ioo (0 : ℝ) (π / 2), F (Real.cos φ • ((v : K) : E d)) *
        ENNReal.ofReal (Real.cos φ ^ (Module.finrank ℝ K - 1) *
          Real.sin φ ^ (d - Module.finrank ℝ K - 1) / projConst (Module.finrank ℝ K) d))
        ∂(omegaOf K) := by
  set k := Module.finrank ℝ K with hkdef
  have : Nontrivial K := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have : Nontrivial Kᗮ :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_orthogonal_eq K]; omega)
  have hB : 0 < projConst k d := projConst_pos k d
  have hi0 : ENNReal.ofReal (projConst k d) ≠ 0 := (ENNReal.ofReal_pos.2 hB).ne'
  have hitop : ENNReal.ofReal (projConst k d) ≠ ⊤ := ENNReal.ofReal_ne_top
  have h1 := aux_pp_core K hk hkd hF
  have h2 := aux_pp_core K hk hkd (F := fun _ => 1) measurable_const
  simp only [one_mul, lintegral_one, aux_pp_lintegral_weight, lintegral_const] at h2
  have hinner : ∀ v : sphere (0 : K) 1, ∫⁻ φ in Ioo (0 : ℝ) (π / 2),
      F (Real.cos φ • ((v : K) : E d)) *
        ENNReal.ofReal (Real.cos φ ^ (k - 1) * Real.sin φ ^ (d - k - 1) / projConst k d) =
      (∫⁻ φ in Ioo (0 : ℝ) (π / 2), F (Real.cos φ • ((v : K) : E d)) *
        ENNReal.ofReal (Real.cos φ ^ (k - 1) * Real.sin φ ^ (d - k - 1))) *
        (ENNReal.ofReal (projConst k d))⁻¹ := by
    intro v
    rw [← lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 hi0)]
    refine lintegral_congr fun φ => ?_
    rw [ENNReal.ofReal_div_of_pos hB, div_eq_mul_inv, mul_assoc]
  simp_rw [hinner]
  rw [omega_eq_omegaOf, lintegral_omegaOf, lintegral_omegaOf,
    lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 hi0), h1]
  set a := (volume : Measure (E d)).toSphere univ
  set b := (volume : Measure K).toSphere univ
  set T := (volume : Measure Kᗮ).toSphere univ
  set i := ENNReal.ofReal (projConst k d)
  have hb0 : b ≠ 0 := fun h => (volume : Measure K).toSphere_ne_zero
    (Measure.measure_univ_eq_zero.1 h)
  have hbtop : b ≠ ⊤ := measure_ne_top _ _
  have hT0 : T ≠ 0 := fun h => (volume : Measure Kᗮ).toSphere_ne_zero
    (Measure.measure_univ_eq_zero.1 h)
  have hTtop : T ≠ ⊤ := measure_ne_top _ _
  have key : T⁻¹ * b⁻¹ * i⁻¹ = a⁻¹ := by
    refine ENNReal.eq_inv_of_mul_eq_one_left ?_
    rw [h2, show T⁻¹ * b⁻¹ * i⁻¹ * (T * (i * b)) = (T⁻¹ * T) * (b⁻¹ * b) * (i⁻¹ * i) by ring,
      ENNReal.inv_mul_cancel hT0 hTtop, ENNReal.inv_mul_cancel hb0 hbtop,
      ENNReal.inv_mul_cancel hi0 hitop, one_mul, one_mul]
  rw [← key]
  rw [show ∀ X : ℝ≥0∞, T⁻¹ * b⁻¹ * i⁻¹ * (T * X) = (T⁻¹ * T) * (b⁻¹ * (X * i⁻¹)) from
    fun X => by ring, ENNReal.inv_mul_cancel hT0 hTtop, one_mul]

/-- **The law of the projection**: for `1 ≤ dim K ≤ d − 1`,
`(P_K)_* ω = (s_K ⊗ projAngleLaw).map (cos φ · v)`. -/
theorem map_starProjection_omega (K : Submodule ℝ (E d)) (hk : 1 ≤ Module.finrank ℝ K)
    (hkd : Module.finrank ℝ K + 1 ≤ d) :
    (omega d).map (fun u : sphere (0 : E d) 1 => K.starProjection (u : E d)) =
      ((omegaOf K).prod (projAngleLaw (Module.finrank ℝ K) d)).map (projChart K) := by
  have hP : Measurable fun u : sphere (0 : E d) 1 => K.starProjection (u : E d) :=
    K.starProjection.continuous.measurable.comp measurable_subtype_coe
  ext A hA
  have hA' := hA.preimage (measurable_projChart K)
  rw [Measure.map_apply hP hA, Measure.map_apply (measurable_projChart K) hA,
    ← lintegral_indicator_one (hA.preimage hP), ← lintegral_indicator_one hA',
    lintegral_prod _ (measurable_one.indicator hA').aemeasurable]
  have hl : ∫⁻ u, ((fun u : sphere (0 : E d) 1 => K.starProjection (u : E d)) ⁻¹' A).indicator
      1 u ∂(omega d) = ∫⁻ u, A.indicator 1 (K.starProjection (u : E d)) ∂(omega d) :=
    lintegral_congr fun u => rfl
  rw [hl, aux_pp_lintegral K hk hkd (measurable_one.indicator hA)]
  refine lintegral_congr fun v => ?_
  rw [aux_pp_lintegral_projAngleLaw]
  · rfl
  · exact (measurable_one.indicator hA').comp measurable_prodMk_left

/-- **Bochner form**: for bounded measurable `F : E d → ℝ`,
`∫ F(P_K u) dω = ∫_{S(K)} (∫_0^{π/2} F(cos φ · v) cos^{k−1}φ sin^{d−k−1}φ dφ / B_{k,d}) ds_K(v)`. -/
theorem integral_starProjection (K : Submodule ℝ (E d)) (hk : 1 ≤ Module.finrank ℝ K)
    (hkd : Module.finrank ℝ K + 1 ≤ d) {F : E d → ℝ} (hF : Measurable F) {M : ℝ}
    (hM : ∀ x, |F x| ≤ M) :
    ∫ u, F (K.starProjection (u : E d)) ∂(omega d) =
      ∫ v, (∫ φ in (0 : ℝ)..(π / 2), F (Real.cos φ • ((v : K) : E d)) *
        (Real.cos φ ^ (Module.finrank ℝ K - 1) * Real.sin φ ^ (d - Module.finrank ℝ K - 1))) /
          projConst (Module.finrank ℝ K) d ∂(omegaOf K) := by
  have : Nontrivial K := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hP : Measurable fun u : sphere (0 : E d) 1 => K.starProjection (u : E d) :=
    K.starProjection.continuous.measurable.comp measurable_subtype_coe
  rw [← integral_map hP.aemeasurable hF.aestronglyMeasurable, map_starProjection_omega K hk hkd,
    integral_map (measurable_projChart K).aemeasurable hF.aestronglyMeasurable,
    integral_prod (fun p => F (projChart K p)) (Integrable.of_bound
      (hF.comp (measurable_projChart K)).aestronglyMeasurable M
      (Filter.Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hM _))]
  exact integral_congr_ae (Filter.Eventually.of_forall fun v => integral_projAngleLaw _ d _)

end Sausage
