module

public import SausageLean.Deep.Model
public import SausageLean.FW

@[expose] public section

/-!
# The cap integral

For a unit pole `e` and `0 < q < ρ ≤ 1`, the integral over the open cap
`{u : ⟨u, e⟩ > q/ρ}` (angular radius `A = arccos(q/ρ)`) of a function of `q / ⟨u, e⟩` — the
exit radius `q sec a` of a direction at angle `a` from the pole — is a one-variable integral:

`∫ 1[⟨u, e⟩ > q/ρ] F(q/⟨u, e⟩) dω(u) = (∫_0^A F(q sec x) sin^{m−2} x dx) / ∫_0^π sin^{m−2}`,

by `GeodesicPolar.lean`'s `integral_geodPolar` about the pole `e` (`⟨geod e w x, e⟩ = cos x`,
`inner_geod_left`; for `x ∈ [0, π]`, `cos x > q/ρ ⟺ x < A`). Stated on `E m` (`m ≥ 2`), then
transported to any finite-dimensional `W` along a linear isometry
(`omegaOf_preimage_linearIsometryEquiv`, `FW.lean`), and finally for the unnormalised cone
measure `toSphere = toSphere(univ) • omegaOf`.
-/

open MeasureTheory Metric Set InnerProductGeometry

open scoped RealInnerProductSpace Real ENNReal

noncomputable section

namespace Sausage.Deep

/-- The cap integrand `c ↦ 1[c > a] F(q/c)` evaluated at `⟨u, e⟩` is measurable on the sphere. -/
private lemma aux_cap_measurable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] (e : V) {F : ℝ → ℝ} (hF : Measurable F) (a q : ℝ) :
    Measurable fun u : sphere (0 : V) 1 =>
      if a < ⟪(u : V), e⟫ then F (q / ⟪(u : V), e⟫) else 0 := by
  have hin : Measurable fun u : sphere (0 : V) 1 => ⟪(u : V), e⟫ :=
    (continuous_subtype_val.inner continuous_const).measurable
  exact Measurable.ite (measurableSet_lt measurable_const hin)
    (hF.comp (measurable_const.div hin)) measurable_const

/-- On `c ≤ 1` the cap integrand `1[c > q/ρ] F(q/c)` is bounded by `max M 0`: on the cap
`q/c ∈ [q, ρ]`. -/
private lemma aux_cap_bound {q ρ : ℝ} (hq : 0 < q) (hqρ : q < ρ) {F : ℝ → ℝ} {M : ℝ}
    (hM : ∀ t ∈ Icc q ρ, |F t| ≤ M) {c : ℝ} (hc1 : c ≤ 1) :
    |if q / ρ < c then F (q / c) else 0| ≤ max M 0 := by
  have hρ0 : 0 < ρ := hq.trans hqρ
  split_ifs with h
  · have hc : 0 < c := (div_pos hq hρ0).trans h
    have h' : q < c * ρ := (div_lt_iff₀ hρ0).1 h
    refine le_max_of_le_left (hM _ ⟨?_, ?_⟩)
    · rw [le_div_iff₀ hc]; nlinarith
    · rw [div_le_iff₀ hc]; linarith
  · simp

/-- A measurable function bounded everywhere is interval integrable on every interval. -/
private lemma aux_cap_intervalIntegrable {g : ℝ → ℝ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ x, |g x| ≤ C) (a b : ℝ) : IntervalIntegrable g volume a b :=
  (intervalIntegrable_const (c := C)).mono_fun hg.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by
      change ‖g x‖ ≤ ‖C‖
      rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact (hC x).trans (le_abs_self C))

/-- The cap integral on `E m`, `m ≥ 2`. `F` is measurable and bounded on `[q, ρ]` (the range of
`q / ⟨u, e⟩` on the cap). -/
theorem integral_cap_omega {m : ℕ} (hm : 2 ≤ m) {e : E m} (he : ‖e‖ = 1) {q ρ : ℝ}
    (hq : 0 < q) (hqρ : q < ρ) (hρ : ρ ≤ 1) {F : ℝ → ℝ} (hF : Measurable F) {M : ℝ}
    (hM : ∀ t ∈ Icc q ρ, |F t| ≤ M) :
    ∫ u, (if q / ρ < ⟪(u : E m), e⟫ then F (q / ⟪(u : E m), e⟫) else 0) ∂(omega m) =
      (∫ x in (0 : ℝ)..Real.arccos (q / ρ), F (q / Real.cos x) * Real.sin x ^ (m - 2)) /
        ∫ x in (0 : ℝ)..π, Real.sin x ^ (m - 2) := by
  set A := Real.arccos (q / ρ) with hAdef
  have hρ0 : 0 < ρ := hq.trans hqρ
  have hqρ0 : 0 < q / ρ := div_pos hq hρ0
  have hqρ1 : q / ρ < 1 := (div_lt_one hρ0).2 hqρ
  have hA0 : 0 < A := Real.arccos_pos.2 hqρ1
  have hcosA : Real.cos A = q / ρ := Real.cos_arccos (by linarith) hqρ1.le
  -- for `x ∈ [0, π]`: `cos x > q/ρ ⟺ x < A`
  have hiff : ∀ x ∈ Icc (0 : ℝ) π, (q / ρ < Real.cos x ↔ x < A) := by
    intro x hx
    rw [← hcosA]
    constructor
    · intro h
      by_contra h'
      exact absurd h (not_lt.2 (Real.cos_le_cos_of_nonneg_of_le_pi hA0.le hx.2 (not_lt.1 h')))
    · exact fun h => Real.cos_lt_cos_of_nonneg_of_le_pi hx.1 (Real.arccos_le_pi _) h
  have he0 : e ≠ 0 := by rintro rfl; simp at he
  have hfr : Module.finrank ℝ (ℝ ∙ e)ᗮ = m - 1 := by
    have : Fact (Module.finrank ℝ (E m) = (m - 1) + 1) :=
      ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
    exact Submodule.finrank_orthogonal_span_singleton he0
  have : Nontrivial (ℝ ∙ e)ᗮ := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hGM : ∀ u : sphere (0 : E m) 1,
      |if q / ρ < ⟪(u : E m), e⟫ then F (q / ⟪(u : E m), e⟫) else 0| ≤ max M 0 := by
    intro u
    refine aux_cap_bound hq hqρ hM ?_
    have h := real_inner_le_norm (u : E m) e
    rw [norm_eq_of_mem_sphere u, he, one_mul] at h
    exact h
  rw [integral_geodPolar' hm he (aux_cap_measurable e hF _ _) hGM]
  congr 1
  -- the one-variable integrand
  set g : ℝ → ℝ := fun x =>
    (if q / ρ < Real.cos x then F (q / Real.cos x) else 0) * Real.sin x ^ (m - 2) with hg
  have hgm : Measurable g := by
    refine Measurable.mul ?_ (Real.continuous_sin.pow _).measurable
    exact Measurable.ite (measurableSet_lt measurable_const Real.continuous_cos.measurable)
      (hF.comp (measurable_const.div Real.continuous_cos.measurable)) measurable_const
  have hgb : ∀ x, |g x| ≤ max M 0 := by
    intro x
    rw [hg, abs_mul, abs_pow]
    have h1 := aux_cap_bound hq hqρ hM (Real.cos_le_one x)
    have h2 : |Real.sin x| ^ (m - 2) ≤ 1 := pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one x)
    calc _ ≤ max M 0 * 1 :=
          mul_le_mul h1 h2 (pow_nonneg (abs_nonneg _) _) (le_max_right _ _)
      _ = max M 0 := mul_one _
  have hgI := aux_cap_intervalIntegrable hgm hgb
  calc ∫ x in (0 : ℝ)..π, (∫ w, (if q / ρ < ⟪((geodPolar e he (w, x) : sphere (0 : E m) 1) :
          E m), e⟫ then F (q / ⟪((geodPolar e he (w, x) : sphere (0 : E m) 1) : E m), e⟫)
          else 0) ∂(omegaOf (ℝ ∙ e)ᗮ)) * Real.sin x ^ (m - 2)
        = ∫ x in (0 : ℝ)..π, g x := by
          refine intervalIntegral.integral_congr fun x _ => ?_
          have hw : ∀ w : sphere (0 : (ℝ ∙ e)ᗮ) 1,
              ⟪((geodPolar e he (w, x) : sphere (0 : E m) 1) : E m), e⟫ = Real.cos x :=
            fun w => by
              rw [coe_geodPolar]
              exact inner_geod_left he (inner_orthogonal_singleton (w : (ℝ ∙ e)ᗮ)) x
          simp only [hw, integral_const, probReal_univ, one_smul, hg]
      _ = (∫ x in (0 : ℝ)..A, g x) + ∫ x in A..π, g x :=
          (intervalIntegral.integral_add_adjacent_intervals (hgI _ _) (hgI _ _)).symm
      _ = (∫ x in (0 : ℝ)..A, F (q / Real.cos x) * Real.sin x ^ (m - 2)) + 0 := by
          congr 1
          · refine intervalIntegral.integral_congr_ae ?_
            filter_upwards [Measure.ae_ne volume A] with x hxA hx
            rw [uIoc_of_le hA0.le] at hx
            have hxA' : x < A := lt_of_le_of_ne hx.2 hxA
            have hc : q / ρ < Real.cos x :=
              (hiff x ⟨hx.1.le, hxA'.le.trans (Real.arccos_le_pi _)⟩).2 hxA'
            simp only [hg, hc, ↓reduceIte]
          · rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_,
              intervalIntegral.integral_zero]
            intro x hx
            rw [uIcc_of_le (Real.arccos_le_pi _)] at hx
            have hc : ¬ q / ρ < Real.cos x :=
              fun h => absurd ((hiff x ⟨hA0.le.trans hx.1, hx.2⟩).1 h) (not_lt.2 hx.1)
            simp only [hg, hc, ↓reduceIte, zero_mul]
      _ = _ := add_zero _

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]

/-- The cap integral on any `W` of dimension `≥ 2`, for the normalised cone measure. -/
theorem integral_cap_omegaOf (hfr : 2 ≤ Module.finrank ℝ W) {e : W} (he : ‖e‖ = 1) {q ρ : ℝ}
    (hq : 0 < q) (hqρ : q < ρ) (hρ : ρ ≤ 1) {F : ℝ → ℝ} (hF : Measurable F) {M : ℝ}
    (hM : ∀ t ∈ Icc q ρ, |F t| ≤ M) :
    ∫ u, (if q / ρ < ⟪(u : W), e⟫ then F (q / ⟪(u : W), e⟫) else 0) ∂(omegaOf W) =
      (∫ x in (0 : ℝ)..Real.arccos (q / ρ),
          F (q / Real.cos x) * Real.sin x ^ (Module.finrank ℝ W - 2)) /
        ∫ x in (0 : ℝ)..π, Real.sin x ^ (Module.finrank ℝ W - 2) := by
  set n := Module.finrank ℝ W with hn
  let f : W ≃ₗᵢ[ℝ] E n := (stdOrthonormalBasis ℝ W).repr
  let T : sphere (0 : W) 1 → sphere (0 : E n) 1 := fun u => ⟨f u, by simp⟩
  have hTm : Measurable T := ((f.continuous.comp continuous_subtype_val).subtype_mk _).measurable
  have hT : MeasurePreserving T (omegaOf W) (omegaOf (E n)) :=
    ⟨hTm, Measure.ext fun s hs => by
      rw [Measure.map_apply hTm hs]; exact omegaOf_preimage_linearIsometryEquiv f hs⟩
  have he' : ‖f e‖ = 1 := by rw [LinearIsometryEquiv.norm_map, he]
  have hfun : (fun u : sphere (0 : W) 1 =>
      if q / ρ < ⟪(u : W), e⟫ then F (q / ⟪(u : W), e⟫) else 0) =
      fun u => (fun v : sphere (0 : E n) 1 =>
        if q / ρ < ⟪(v : E n), f e⟫ then F (q / ⟪(v : E n), f e⟫) else 0) (T u) := by
    funext u
    simp only [T, LinearIsometryEquiv.inner_map_map]
  rw [hfun, ← integral_map hTm.aemeasurable
    (aux_cap_measurable (f e) hF _ _).aestronglyMeasurable, hT.map_eq, ← omega_eq_omegaOf]
  exact integral_cap_omega hfr he' hq hqρ hρ hF hM

/-- `toSphere = toSphere(univ) • omegaOf` on integrals. -/
theorem integral_toSphere_eq [Nontrivial W] (f : sphere (0 : W) 1 → ℝ) :
    ∫ u, f u ∂((volume : Measure W).toSphere) =
      ((volume : Measure W).toSphere univ).toReal * ∫ u, f u ∂(omegaOf W) := by
  have hne : ((volume : Measure W).toSphere univ).toReal ≠ 0 :=
    ENNReal.toReal_ne_zero.2
      ⟨fun h => (volume : Measure W).toSphere_ne_zero (Measure.measure_univ_eq_zero.1 h),
        measure_ne_top _ _⟩
  unfold omegaOf
  rw [integral_smul_measure, smul_eq_mul, ← mul_assoc, ENNReal.toReal_inv, mul_inv_cancel₀ hne,
    one_mul]

/-- The consumer form: the cap integral for the cone measure is non-negative as soon as the
one-variable integral is. -/
theorem integral_cap_toSphere_nonneg [Nontrivial W] (hfr : 2 ≤ Module.finrank ℝ W) {e : W}
    (he : ‖e‖ = 1) {q ρ : ℝ} (hq : 0 < q) (hqρ : q < ρ) (hρ : ρ ≤ 1) {F : ℝ → ℝ}
    (hF : Measurable F) {M : ℝ} (hM : ∀ t ∈ Icc q ρ, |F t| ≤ M)
    (h1 : 0 ≤ ∫ x in (0 : ℝ)..Real.arccos (q / ρ),
      F (q / Real.cos x) * Real.sin x ^ (Module.finrank ℝ W - 2)) :
    0 ≤ ∫ u, (if q / ρ < ⟪(u : W), e⟫ then F (q / ⟪(u : W), e⟫) else 0)
      ∂((volume : Measure W).toSphere) := by
  rw [integral_toSphere_eq, integral_cap_omegaOf hfr he hq hqρ hρ hF hM]
  exact mul_nonneg ENNReal.toReal_nonneg
    (div_nonneg h1 (Sausage.integral_sin_pow_pos (Module.finrank ℝ W)).le)

end Sausage.Deep
