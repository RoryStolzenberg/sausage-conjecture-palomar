module

public import SausageLean.Caps
public import SausageLean.SpherePolar

@[expose] public section

/-!
# Geodesic polar coordinates about a pole on `S^{d−1}`

The product decomposition of `ω` that `integral_angle_eq` (`SpherePolar.lean`) is the
one-variable shadow of. For a unit vector `η` (the pole) write every point of the sphere other
than `±η` uniquely as

`u = cos x · η + sin x · w`, `x ∈ (0, π)`, `w ∈ S_η := η^⊥ ∩ S^{d−1} ≅ S^{d−2}`

(`geod η w x`, `geodPolar`). Then `dω(u) = σ′_cap(x) dx ds(w)` with `σ′_cap(x) = sin^{d−2}x /
∫_0^π sin^{d−2}` the cap density and `s` the normalised measure on `S_η` — the "standard
warped-product form" (`dσ(u) = c_d · sin^{d−2} x · dx · dv`).
Stated as the measure identity `omega_eq_map_geodPolar`:
`ω = (s ⊗ ν_d).map geodPolar`, `ν_d := angleLaw d` the law of the angle on `(0, π)`,
from which the lintegral / Bochner / set-measure forms follow by `integral_map` and Fubini.

Proof route (no Jacobian of the splitting is ever computed; every Haar constant cancels against
`ω(univ) = s(univ) = 1`): `ω ∝ volume.toSphere` (its definition), and for a bounded measurable
`F` on the sphere the cone integral `∫ 1_{|x|<1} F(x/|x|) dx` is evaluated twice —
(a) by `measurePreserving_homeomorphUnitSphereProd` on `E d`, giving `(∫ F dtoSphere) / d`;
(b) through the orthogonal splitting `ℝ × η^⊥ ≃ E d` (`splitEquiv`, a Haar measure up to a
positive constant), polar coordinates in `η^⊥` (the same Mathlib lemma on `η^⊥`) and planar
polar coordinates in the `(t, r)` half-plane (`lintegral_comp_polarCoord_symm`, as `omega_cap`
in `Caps.lean` did for caps), giving `c · ∫_{S_η} ∫_0^π F(geod η w x) sin^{d−2}x dx ds(w) / d`.

Consumers: the far-claimant theorem (`Peel.lean`: the per-ray reduction about `η_f`), Theorem FW
(`FW.lean`: the density `G′ = σ′_cap Σ_j Ω_j` about each `η_j`). The definitions `omegaOf` and
`geod` live here so that both can use them.
-/

open MeasureTheory Metric Set InnerProductGeometry
open scoped RealInnerProductSpace Real ENNReal

noncomputable section

namespace Sausage

/-- The normalised cone measure on the unit sphere of a finite-dimensional inner product space
(`omega d` for `V = E d`). -/
def omegaOf (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] : Measure (sphere (0 : V) 1) :=
  ((volume : Measure V).toSphere univ)⁻¹ • (volume : Measure V).toSphere

/-- `q_η(w, x) = cos x · η + sin x · w`, the geodesic from `η` in the direction `w ⊥ η`. -/
def geod {d : ℕ} (η w : E d) (x : ℝ) : E d := Real.cos x • η + Real.sin x • w

/-- `omega d` is `omegaOf (E d)`. -/
theorem omega_eq_omegaOf (d : ℕ) : omega d = omegaOf (E d) := rfl

/-! ### The normalised measure on the unit sphere of a nontrivial space -/

section omegaOf

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

instance omegaOf_isFiniteMeasure : IsFiniteMeasure (omegaOf V) := by
  unfold omegaOf
  infer_instance

/-- `s(S) = 1` for the unit sphere of a nontrivial finite-dimensional space. -/
theorem omegaOf_univ [Nontrivial V] : omegaOf V univ = 1 := by
  unfold omegaOf
  rw [Measure.smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel
    (fun h => (volume : Measure V).toSphere_ne_zero (Measure.measure_univ_eq_zero.1 h))
    (measure_ne_top _ _)

instance omegaOf_isProbabilityMeasure [Nontrivial V] : IsProbabilityMeasure (omegaOf V) :=
  ⟨omegaOf_univ⟩

/-- `lintegral` against `omegaOf` as a multiple of the `lintegral` against `toSphere`. -/
theorem lintegral_omegaOf (f : sphere (0 : V) 1 → ℝ≥0∞) :
    ∫⁻ u, f u ∂(omegaOf V) =
      ((volume : Measure V).toSphere univ)⁻¹ * ∫⁻ u, f u ∂((volume : Measure V).toSphere) := by
  unfold omegaOf
  rw [lintegral_smul_measure, smul_eq_mul]

end omegaOf

/-! ### Polar coordinates in a finite-dimensional inner product space (Mathlib's
`measurePreserving_homeomorphUnitSphereProd`, in `lintegral` form) -/

/-- **Polar coordinates in `W`**, `lintegral` form: for a nontrivial finite-dimensional inner
product space `W` of dimension `n` and measurable `h : W → ℝ≥0∞`,
`∫ h = ∫_{u ∈ S(W)} ∫_0^∞ h(r u) r^{n−1} dr dtoSphere(u)` (`Measure.toSphere` is the
unnormalised cone measure; `aux_caps_lintegral_fun_norm` in `Caps.lean` is the radial case). -/
theorem lintegral_eq_lintegral_toSphere {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] [Nontrivial W] {h : W → ℝ≥0∞}
    (hh : Measurable h) :
    ∫⁻ y, h y = ∫⁻ u, (∫⁻ r in Ioi (0 : ℝ),
      h (r • (u : W)) * ENNReal.ofReal (r ^ (Module.finrank ℝ W - 1)))
        ∂((volume : Measure W).toSphere) := by
  have hmp := (volume : Measure W).measurePreserving_homeomorphUnitSphereProd
  have hm : Measurable fun p : sphere (0 : W) 1 × Ioi (0 : ℝ) => h (p.2.1 • (p.1 : W)) :=
    hh.comp (by fun_prop)
  calc ∫⁻ y, h y = ∫⁻ x : ({(0 : W)}ᶜ : Set W), h x ∂((volume : Measure W).comap (↑)) := by
        rw [lintegral_subtype_comap (measurableSet_singleton _).compl, restrict_compl_singleton]
    _ = ∫⁻ p, h (p.2.1 • (p.1 : W)) ∂((volume : Measure W).toSphere.prod
          (Measure.volumeIoiPow (Module.finrank ℝ W - 1))) := by
        rw [← hmp.lintegral_comp_emb (Homeomorph.measurableEmbedding _)]
        refine lintegral_congr fun x => ?_
        have hx : (x : W) ≠ 0 := x.2
        simp [smul_smul, norm_ne_zero_iff.2 hx]
    _ = ∫⁻ u, ∫⁻ r, h (r.1 • (u : W)) ∂(Measure.volumeIoiPow (Module.finrank ℝ W - 1))
          ∂((volume : Measure W).toSphere) := lintegral_prod _ hm.aemeasurable
    _ = _ := by
        refine lintegral_congr fun u => ?_
        rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop)
          (g := fun r : Ioi (0 : ℝ) => h (r.1 • (u : W))) (hh.comp (by fun_prop)),
          ← lintegral_subtype_comap measurableSet_Ioi]
        refine lintegral_congr fun r => ?_
        simp only [Pi.mul_apply]
        exact mul_comm _ _

/-! ### The orthogonal splitting `ℝ × η^⊥ ≃ E d` -/

/-- `(t, y) ↦ t • η + y`, the splitting `ℝ × η^⊥ ≃ E d` along a nonzero `η`, as a continuous
linear equivalence (so that it carries Haar measures to Haar measures). -/
def splitEquiv {d : ℕ} (η : E d) (hη : η ≠ 0) : (ℝ × (ℝ ∙ η)ᗮ) ≃L[ℝ] E d :=
  (((LinearEquiv.toSpanNonzeroSingleton ℝ (E d) η hη).prodCongr
    (LinearEquiv.refl ℝ (ℝ ∙ η)ᗮ)).trans
    (Submodule.prodEquivOfIsCompl (ℝ ∙ η) (ℝ ∙ η)ᗮ
      (Submodule.isCompl_orthogonal (ℝ ∙ η)))).toContinuousLinearEquiv

@[simp]
theorem splitEquiv_apply {d : ℕ} (η : E d) (hη : η ≠ 0) (t : ℝ) (y : (ℝ ∙ η)ᗮ) :
    splitEquiv η hη (t, y) = t • η + (y : E d) := by
  simp only [splitEquiv, LinearEquiv.coe_toContinuousLinearEquiv', LinearEquiv.trans_apply,
    LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply, Submodule.coe_prodEquivOfIsCompl',
    LinearEquiv.toSpanNonzeroSingleton_apply]

/-- The splitting carries the product Lebesgue measure to a positive finite multiple of the
Lebesgue measure of `E d` (uniqueness of Haar measure; the constant is never computed). -/
theorem exists_map_splitEquiv_eq_smul {d : ℕ} (η : E d) (hη : η ≠ 0) :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧
      ((volume : Measure ℝ).prod (volume : Measure (ℝ ∙ η)ᗮ)).map (splitEquiv η hη) =
        c • (volume : Measure (E d)) := by
  set μ' := ((volume : Measure ℝ).prod (volume : Measure (ℝ ∙ η)ᗮ)).map (splitEquiv η hη)
  have : μ'.IsAddHaarMeasure := (splitEquiv η hη).isAddHaarMeasure_map _
  have h := Measure.isAddLeftInvariant_eq_smul μ' (volume : Measure (E d))
  refine ⟨(Measure.addHaarScalarFactor μ' volume : ℝ≥0∞), ?_, ENNReal.coe_ne_top, ?_⟩
  · exact ENNReal.coe_ne_zero.2 (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ' _).ne'
  · conv_lhs => rw [h]
    ext s _
    simp

/-! ### Planar polar coordinates in the `(t, r)` half-plane -/

/-- The `(t, r)` half-plane `r > 0` in polar coordinates `t = ρ cos θ`, `r = ρ sin θ`,
`ρ > 0`, `θ ∈ (0, π)`, with the weight `r^n`: `Real.lintegral_comp_polarCoord_symm` restricted
to the upper half-plane. -/
theorem lintegral_halfplane_polar (n : ℕ) {G : ℝ × ℝ → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ t, ∫⁻ r in Ioi (0 : ℝ), G (t, r) * ENNReal.ofReal (r ^ n) =
      ∫⁻ ρ in Ioi (0 : ℝ), ∫⁻ θ in Ioo (0 : ℝ) π,
        G (ρ * Real.cos θ, ρ * Real.sin θ) * ENNReal.ofReal (ρ ^ (n + 1) * Real.sin θ ^ n) := by
  set f : ℝ × ℝ → ℝ≥0∞ :=
    {q : ℝ × ℝ | 0 < q.2}.indicator (fun q => G q * ENNReal.ofReal (q.2 ^ n)) with hf
  have hfm : Measurable f :=
    (hG.mul (by fun_prop)).indicator (measurableSet_lt measurable_const measurable_snd)
  set K : Set (ℝ × ℝ) := Prod.snd ⁻¹' Ioo (0 : ℝ) π with hK
  set k : ℝ × ℝ → ℝ≥0∞ := K.indicator (fun p => G (p.1 * Real.cos p.2, p.1 * Real.sin p.2) *
    ENNReal.ofReal (p.1 ^ (n + 1) * Real.sin p.2 ^ n)) with hk
  have hkm : Measurable k :=
    (hG.comp (by fun_prop)).mul (by fun_prop) |>.indicator (measurable_snd measurableSet_Ioo)
  have key : ∀ p ∈ polarCoord.target, ENNReal.ofReal p.1 • f (polarCoord.symm p) = k p := by
    rintro ⟨ρ, θ⟩ ⟨hρ, hθ⟩
    simp only [mem_Ioi] at hρ
    simp only [mem_Ioo] at hθ
    simp only [polarCoord_symm_apply, hf, hk, hK, smul_eq_mul, indicator, mem_ofPred_eq,
      mem_preimage, mem_Ioo]
    rcases le_or_gt θ 0 with hθ0 | hθ0
    · have hs : Real.sin θ ≤ 0 := Real.sin_nonpos_of_nonpos_of_neg_pi_le hθ0 hθ.1.le
      have h1 : ¬ 0 < ρ * Real.sin θ := not_lt.2 (mul_nonpos_of_nonneg_of_nonpos hρ.le hs)
      have h2 : ¬ (0 < θ ∧ θ < π) := fun h => absurd h.1 (not_lt.2 hθ0)
      simp [h1, h2]
    · have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθ.2
      have h1 : 0 < ρ * Real.sin θ := mul_pos hρ hs
      simp only [h1, hθ0, hθ.2, and_self, ↓reduceIte]
      rw [← mul_assoc, mul_comm (ENNReal.ofReal ρ), mul_assoc, ← ENNReal.ofReal_mul hρ.le]
      congr 2
      ring
  calc ∫⁻ t, ∫⁻ r in Ioi (0 : ℝ), G (t, r) * ENNReal.ofReal (r ^ n)
      = ∫⁻ t, ∫⁻ r, f (t, r) := by
        refine lintegral_congr fun t => ?_
        rw [← lintegral_indicator measurableSet_Ioi]
        rfl
    _ = ∫⁻ q, f q := by rw [Measure.volume_eq_prod, lintegral_prod _ hfm.aemeasurable]
    _ = ∫⁻ p in polarCoord.target, k p := by
        rw [← lintegral_comp_polarCoord_symm f]
        exact setLIntegral_congr_fun polarCoord.open_target.measurableSet key
    _ = ∫⁻ ρ in Ioi (0 : ℝ), ∫⁻ θ in Ioo (-π) π, k (ρ, θ) := by
        rw [polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict,
          lintegral_prod _ hkm.aemeasurable]
    _ = _ := by
        refine lintegral_congr fun ρ => ?_
        have h1 : ∀ θ, k (ρ, θ) = (Ioo (0 : ℝ) π).indicator (fun θ =>
            G (ρ * Real.cos θ, ρ * Real.sin θ) * ENNReal.ofReal (ρ ^ (n + 1) * Real.sin θ ^ n))
            θ := fun θ => rfl
        simp_rw [h1]
        rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
          inter_eq_left.2 (Ioo_subset_Ioo (by linarith [Real.pi_pos]) le_rfl)]

/-! ### The geodesic chart and its elementary geometry -/

section geod

variable {d : ℕ}

theorem inner_geod_left {η w : E d} (hη : ‖η‖ = 1) (hw : ⟪η, w⟫ = 0) (x : ℝ) :
    ⟪geod η w x, η⟫ = Real.cos x := by
  simp only [geod, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hη,
    real_inner_comm η w, hw]
  ring

theorem inner_geod_geod {η w : E d} (hη : ‖η‖ = 1) (hw : ‖w‖ = 1) (hηw : ⟪η, w⟫ = 0) (x y : ℝ) :
    ⟪geod η w x, geod η w y⟫ = Real.cos (x - y) := by
  simp only [geod, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hη, hw, hηw, real_inner_comm η w, Real.cos_sub]
  ring

theorem norm_geod {η w : E d} (hη : ‖η‖ = 1) (hw : ‖w‖ = 1) (hηw : ⟪η, w⟫ = 0) (x : ℝ) :
    ‖geod η w x‖ = 1 := by
  have h := inner_geod_geod hη hw hηw x x
  rw [sub_self, Real.cos_zero, real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (geod η w x)]

/-- `∠(geod η w x, η) = x` for `x ∈ [0, π]`. -/
theorem angle_geod_left {η w : E d} (hη : ‖η‖ = 1) (hw : ‖w‖ = 1) (hηw : ⟪η, w⟫ = 0) {x : ℝ}
    (hx0 : 0 ≤ x) (hxπ : x ≤ π) : angle (geod η w x) η = x := by
  rw [angle, inner_geod_left hη hηw, norm_geod hη hw hηw, hη, one_mul, div_one,
    Real.arccos_cos hx0 hxπ]

/-- `∠(geod η w x, geod η w y) = |x − y|` for `x, y ∈ [0, π]`. -/
theorem angle_geod_geod {η w : E d} (hη : ‖η‖ = 1) (hw : ‖w‖ = 1) (hηw : ⟪η, w⟫ = 0) {x y : ℝ}
    (hx0 : 0 ≤ x) (hxπ : x ≤ π) (hy0 : 0 ≤ y) (hyπ : y ≤ π) :
    angle (geod η w x) (geod η w y) = |x - y| := by
  have hc : Real.cos (x - y) = Real.cos |x - y| := (Real.cos_abs (x - y)).symm
  have hle : |x - y| ≤ π := by rw [abs_le]; constructor <;> linarith
  have h1 := inner_geod_geod hη hw hηw x y
  have h2 := norm_geod hη hw hηw x
  have h3 := norm_geod hη hw hηw y
  unfold angle
  rw [h1, h2, h3, one_mul, div_one, hc, Real.arccos_cos (abs_nonneg _) hle]

theorem continuous_geod (η : E d) : Continuous fun p : E d × ℝ => geod η p.1 p.2 := by
  unfold geod
  fun_prop

/-- A vector of `η^⊥` is orthogonal to `η`. -/
theorem inner_orthogonal_singleton {η : E d} (w : (ℝ ∙ η)ᗮ) : ⟪η, (w : E d)⟫ = 0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_right.1 w.2

theorem norm_geod_of_mem_sphere {η : E d} (hη : ‖η‖ = 1) (w : sphere (0 : (ℝ ∙ η)ᗮ) 1) (x : ℝ) :
    ‖geod η (w : E d) x‖ = 1 :=
  norm_geod hη (by rw [Submodule.norm_coe]; exact norm_eq_of_mem_sphere w)
    (inner_orthogonal_singleton (w : (ℝ ∙ η)ᗮ)) x

/-- **The geodesic chart** `(w, x) ↦ cos x · η + sin x · w` from `S_η × ℝ` to `S^{d−1}`. -/
def geodPolar {d : ℕ} (η : E d) (hη : ‖η‖ = 1) :
    sphere (0 : (ℝ ∙ η)ᗮ) 1 × ℝ → sphere (0 : E d) 1 :=
  fun p => ⟨geod η (p.1 : E d) p.2, by
    rw [mem_sphere_zero_iff_norm]; exact norm_geod_of_mem_sphere hη p.1 p.2⟩

@[simp]
theorem coe_geodPolar {η : E d} (hη : ‖η‖ = 1) (p : sphere (0 : (ℝ ∙ η)ᗮ) 1 × ℝ) :
    ((geodPolar η hη p : sphere (0 : E d) 1) : E d) = geod η (p.1 : E d) p.2 := rfl

theorem continuous_geodPolar {η : E d} (hη : ‖η‖ = 1) : Continuous (geodPolar η hη) := by
  refine Continuous.subtype_mk ?_ _
  show Continuous fun p : sphere (0 : (ℝ ∙ η)ᗮ) 1 × ℝ => geod η ((p.1 : (ℝ ∙ η)ᗮ) : E d) p.2
  unfold geod
  fun_prop

theorem measurable_geodPolar {η : E d} (hη : ‖η‖ = 1) : Measurable (geodPolar η hη) :=
  (continuous_geodPolar hη).measurable

end geod

/-! ### The law of the angle and the measure identity -/

/-- `ν_d`, the law of the angle to the pole: Lebesgue measure on `(0, π)` with density
`sin^{d−2}x / ∫_0^π sin^{d−2}` (so `ν_d(0, x) = C_d(x)`, the cap measure). -/
def angleLaw (d : ℕ) : Measure ℝ :=
  ((volume : Measure ℝ).restrict (Ioo 0 π)).withDensity fun x =>
    ENNReal.ofReal (Real.sin x ^ (d - 2) / ∫ t in (0 : ℝ)..π, Real.sin t ^ (d - 2))

/-- `∫⁻_{(a, b)} ofReal f = ofReal (∫_a^b f)` for continuous `f ≥ 0` on `[a, b]`. -/
private lemma aux_gp_lintegral_Ioo {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ} (hf : Continuous f)
    (h0 : ∀ x ∈ Icc a b, 0 ≤ f x) :
    ∫⁻ x in Ioo a b, ENNReal.ofReal (f x) = ENNReal.ofReal (∫ x in a..b, f x) := by
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo,
    ofReal_integral_eq_lintegral_ofReal (hf.integrableOn_Icc.mono_set Ioo_subset_Icc_self)]
  exact (ae_restrict_iff' measurableSet_Ioo).2
    (Filter.Eventually.of_forall fun x hx => h0 x (Ioo_subset_Icc_self hx))

/-- `∫⁻_{(0, π)} sin^{d−2} = ofReal (∫_0^π sin^{d−2})`. -/
private lemma aux_gp_lintegral_sin_pow (d : ℕ) :
    ∫⁻ x in Ioo (0 : ℝ) π, ENNReal.ofReal (Real.sin x ^ (d - 2)) =
      ENNReal.ofReal (∫ x in (0 : ℝ)..π, Real.sin x ^ (d - 2)) :=
  aux_gp_lintegral_Ioo Real.pi_pos.le (Real.continuous_sin.pow _)
    fun _ hx => pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hx.1 hx.2) _

theorem angleLaw_univ (d : ℕ) : angleLaw d univ = 1 := by
  have hI := integral_sin_pow_pos d
  rw [angleLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    aux_gp_lintegral_Ioo Real.pi_pos.le (f := fun x => Real.sin x ^ (d - 2) / ∫ t in (0 : ℝ)..π,
      Real.sin t ^ (d - 2)) ((Real.continuous_sin.pow _).div_const _) fun x hx =>
      div_nonneg (pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hx.1 hx.2) _) hI.le,
    intervalIntegral.integral_div, div_self hI.ne', ENNReal.ofReal_one]

instance angleLaw_isProbabilityMeasure (d : ℕ) : IsProbabilityMeasure (angleLaw d) :=
  ⟨angleLaw_univ d⟩

/-- `lintegral` against `ν_d` as a weighted Lebesgue integral over `(0, π)`. -/
theorem lintegral_angleLaw (d : ℕ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂(angleLaw d) = ∫⁻ x in Ioo (0 : ℝ) π,
      f x * ENNReal.ofReal (Real.sin x ^ (d - 2) / ∫ t in (0 : ℝ)..π, Real.sin t ^ (d - 2)) := by
  unfold angleLaw
  rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf]
  simp only [Pi.mul_apply, mul_comm]

/-! ### The core computation: the cone integral evaluated twice -/

/-- A measurable retraction of `E d` onto its unit sphere: `x ↦ x/‖x‖`, and `0 ↦ η`. -/
private def aux_gp_proj {d : ℕ} (η : E d) (hη : ‖η‖ = 1) (x : E d) : sphere (0 : E d) 1 :=
  ⟨if x = 0 then η else ‖x‖⁻¹ • x, by
    split_ifs with hx
    · rwa [mem_sphere_zero_iff_norm]
    · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]⟩

private lemma aux_gp_measurable_proj {d : ℕ} {η : E d} (hη : ‖η‖ = 1) :
    Measurable (aux_gp_proj η hη) :=
  Measurable.subtype_mk
    (Measurable.ite (measurableSet_singleton (0 : E d)) measurable_const (by fun_prop))

private lemma aux_gp_proj_smul {d : ℕ} {η : E d} (hη : ‖η‖ = 1) {r : ℝ} (hr : 0 < r)
    (u : sphere (0 : E d) 1) : aux_gp_proj η hη (r • (u : E d)) = u := by
  have hu : ‖(u : E d)‖ = 1 := norm_eq_of_mem_sphere u
  have hne : r • (u : E d) ≠ 0 := smul_ne_zero hr.ne' (by rintro h; simp [h] at hu)
  apply Subtype.ext
  simp only [aux_gp_proj, hne, ↓reduceIte, norm_smul, Real.norm_eq_abs, abs_of_pos hr, hu,
    mul_one, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

/-- **The radial retraction** `x ↦ x/‖x‖` onto the unit sphere, sending `0` to the pole `η`
(measurable; `sphereProj_smul`). -/
def sphereProj {d : ℕ} (η : E d) (hη : ‖η‖ = 1) (x : E d) : sphere (0 : E d) 1 :=
  aux_gp_proj η hη x

theorem measurable_sphereProj {d : ℕ} {η : E d} (hη : ‖η‖ = 1) : Measurable (sphereProj η hη) :=
  aux_gp_measurable_proj hη

theorem sphereProj_smul {d : ℕ} {η : E d} (hη : ‖η‖ = 1) {r : ℝ} (hr : 0 < r)
    (u : sphere (0 : E d) 1) : sphereProj η hη (r • (u : E d)) = u :=
  aux_gp_proj_smul hη hr u

theorem coe_sphereProj_of_ne_zero {d : ℕ} {η : E d} (hη : ‖η‖ = 1) {x : E d} (hx : x ≠ 0) :
    (sphereProj η hη x : E d) = ‖x‖⁻¹ • x := by
  simp [sphereProj, aux_gp_proj, hx]

theorem coe_sphereProj_zero {d : ℕ} {η : E d} (hη : ‖η‖ = 1) :
    (sphereProj η hη 0 : E d) = η := by
  simp [sphereProj, aux_gp_proj]

/-- Every nonzero `x` is `‖x‖ • sphereProj x`. -/
theorem smul_sphereProj {d : ℕ} {η : E d} (hη : ‖η‖ = 1) {x : E d} (hx : x ≠ 0) :
    ‖x‖ • (sphereProj η hη x : E d) = x := by
  rw [coe_sphereProj_of_ne_zero hη hx, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hx),
    one_smul]

/-- The cone integrand `g(x) = 1_{(0,1)}(‖x‖) · F(x/‖x‖)`. -/
private def aux_gp_g {d : ℕ} (η : E d) (hη : ‖η‖ = 1) (F : sphere (0 : E d) 1 → ℝ≥0∞)
    (x : E d) : ℝ≥0∞ :=
  (Ioo (0 : ℝ) 1).indicator 1 ‖x‖ * F (aux_gp_proj η hη x)

private lemma aux_gp_measurable_g {d : ℕ} {η : E d} (hη : ‖η‖ = 1)
    {F : sphere (0 : E d) 1 → ℝ≥0∞} (hF : Measurable F) : Measurable (aux_gp_g η hη F) :=
  ((measurable_one.indicator measurableSet_Ioo).comp measurable_norm).mul
    (hF.comp (aux_gp_measurable_proj hη))

private lemma aux_gp_g_smul {d : ℕ} {η : E d} (hη : ‖η‖ = 1) (F : sphere (0 : E d) 1 → ℝ≥0∞)
    {r : ℝ} (hr : 0 < r) (u : sphere (0 : E d) 1) :
    aux_gp_g η hη F (r • (u : E d)) = (Ioo (0 : ℝ) 1).indicator 1 r * F u := by
  rw [aux_gp_g, aux_gp_proj_smul hη hr, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
    norm_eq_of_mem_sphere u, mul_one]

/-- The radial factor `J = ∫_0^∞ 1_{(0,1)}(r) r^{d−1} dr = 1/d` is positive and finite. -/
private lemma aux_gp_J (d : ℕ) :
    (∫⁻ r in Ioi (0 : ℝ), (Ioo (0 : ℝ) 1).indicator 1 r * ENNReal.ofReal (r ^ (d - 1))) ≠ 0 ∧
    (∫⁻ r in Ioi (0 : ℝ), (Ioo (0 : ℝ) 1).indicator 1 r * ENNReal.ofReal (r ^ (d - 1))) ≠ ⊤ := by
  have h1 : ∀ r : ℝ, (Ioo (0 : ℝ) 1).indicator 1 r * ENNReal.ofReal (r ^ (d - 1)) =
      (Ioo (0 : ℝ) 1).indicator (fun r => ENNReal.ofReal (r ^ (d - 1))) r := by
    intro r
    by_cases hr : r ∈ Ioo (0 : ℝ) 1 <;> simp [hr]
  simp_rw [h1]
  rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_left.2 Ioo_subset_Ioi_self,
    aux_gp_lintegral_Ioo zero_le_one (continuous_pow _) fun x hx => pow_nonneg hx.1 _,
    integral_pow]
  refine ⟨?_, ENNReal.ofReal_ne_top⟩
  rw [Ne, ENNReal.ofReal_eq_zero, not_le]
  simp only [one_pow, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true,
    zero_pow, sub_zero]
  positivity

/-- **The core identity** with the unnormalised cone measures: for the splitting constant `c`
(`exists_map_splitEquiv_eq_smul`),
`c · ∫ F dtoSphere_E = ∫_{S_η} ∫_0^π F(geod η w θ) sin^{d−2}θ dθ dtoSphere_V(w)`. -/
private lemma aux_gp_core {d : ℕ} (hd : 2 ≤ d) {η : E d} (hη : ‖η‖ = 1) (hη0 : η ≠ 0)
    {c : ℝ≥0∞} (hc : ((volume : Measure ℝ).prod (volume : Measure (ℝ ∙ η)ᗮ)).map
      (splitEquiv η hη0) = c • (volume : Measure (E d)))
    {F : sphere (0 : E d) 1 → ℝ≥0∞} (hF : Measurable F) :
    c * ∫⁻ u, F u ∂((volume : Measure (E d)).toSphere) =
      ∫⁻ w, (∫⁻ θ in Ioo (0 : ℝ) π, F (geodPolar η hη (w, θ)) *
        ENNReal.ofReal (Real.sin θ ^ (d - 2))) ∂((volume : Measure (ℝ ∙ η)ᗮ).toSphere) := by
  have hfr : Module.finrank ℝ (ℝ ∙ η)ᗮ = d - 1 := by
    have : Fact (Module.finrank ℝ (E d) = (d - 1) + 1) :=
      ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
    exact Submodule.finrank_orthogonal_span_singleton hη0
  have : Nontrivial (ℝ ∙ η)ᗮ := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have : Nontrivial (E d) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  set g := aux_gp_g η hη F with hgdef
  have hg : Measurable g := aux_gp_measurable_g hη hF
  set J := ∫⁻ r in Ioi (0 : ℝ), (Ioo (0 : ℝ) 1).indicator 1 r * ENNReal.ofReal (r ^ (d - 1))
    with hJdef
  obtain ⟨hJ0, hJtop⟩ := aux_gp_J d
  have hind : Measurable fun r : ℝ =>
      (Ioo (0 : ℝ) 1).indicator 1 r * ENNReal.ofReal (r ^ (d - 1)) :=
    (measurable_one.indicator measurableSet_Ioo).mul (by fun_prop)
  set Φ : sphere (0 : (ℝ ∙ η)ᗮ) 1 → ℝ≥0∞ := fun w => ∫⁻ θ in Ioo (0 : ℝ) π,
    F (geodPolar η hη (w, θ)) * ENNReal.ofReal (Real.sin θ ^ (d - 2)) with hΦdef
  have hFθ : Measurable fun p : sphere (0 : (ℝ ∙ η)ᗮ) 1 × ℝ =>
      F (geodPolar η hη p) * ENNReal.ofReal (Real.sin p.2 ^ (d - 2)) :=
    (hF.comp (measurable_geodPolar hη)).mul
      (((Real.continuous_sin.pow (d - 2)).measurable.comp measurable_snd).ennreal_ofReal)
  have hΦ : Measurable Φ := hFθ.lintegral_prod_right'
  -- (b) the cone integral by polar coordinates in `E d`
  have hb : ∫⁻ x, g x = (∫⁻ u, F u ∂((volume : Measure (E d)).toSphere)) * J := by
    rw [lintegral_eq_lintegral_toSphere hg, finrank_euclideanSpace_fin,
      ← lintegral_mul_const _ hF]
    refine lintegral_congr fun u => ?_
    rw [hJdef, ← lintegral_const_mul _ hind]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    rw [hgdef, aux_gp_g_smul hη F hr u]
    ring
  -- (c) the cone integral through the splitting `ℝ × η^⊥`
  have hswap := (Measurable.lintegral_prod_right' (ν := (volume : Measure ℝ).restrict (Ioi 0))
    (f := fun q : (ℝ × sphere (0 : (ℝ ∙ η)ᗮ) 1) × ℝ =>
      g (q.1.1 • η + q.2 • ((q.1.2 : (ℝ ∙ η)ᗮ) : E d)) * ENNReal.ofReal (q.2 ^ (d - 2)))
    ((hg.comp (by fun_prop)).mul (by fun_prop))).aemeasurable
    (μ := (volume : Measure ℝ).prod (volume : Measure (ℝ ∙ η)ᗮ).toSphere)
  have hc' : c * ∫⁻ x, g x = J * ∫⁻ w, Φ w ∂((volume : Measure (ℝ ∙ η)ᗮ).toSphere) := by
    calc c * ∫⁻ x, g x = ∫⁻ x, g x ∂(c • (volume : Measure (E d))) := by
          rw [lintegral_smul_measure, smul_eq_mul]
      _ = ∫⁻ p, g (splitEquiv η hη0 p) ∂((volume : Measure ℝ).prod
            (volume : Measure (ℝ ∙ η)ᗮ)) := by
          rw [← hc, lintegral_map hg (splitEquiv η hη0).continuous.measurable]
      _ = ∫⁻ t : ℝ, ∫⁻ y : (ℝ ∙ η)ᗮ, g (t • η + (y : E d)) := by
          rw [lintegral_prod (fun p => g (splitEquiv η hη0 p))
            (hg.comp (splitEquiv η hη0).continuous.measurable).aemeasurable]
          simp only [splitEquiv_apply]
      _ = ∫⁻ t : ℝ, ∫⁻ w, (∫⁻ r in Ioi (0 : ℝ), g (t • η + r • ((w : (ℝ ∙ η)ᗮ) : E d)) *
            ENNReal.ofReal (r ^ (d - 2))) ∂((volume : Measure (ℝ ∙ η)ᗮ).toSphere) := by
          refine lintegral_congr fun t => ?_
          rw [lintegral_eq_lintegral_toSphere (h := fun y : (ℝ ∙ η)ᗮ => g (t • η + (y : E d)))
            (hg.comp (by fun_prop)), hfr, Nat.sub_sub]
          simp only [Submodule.coe_smul]
      _ = ∫⁻ w, (∫⁻ t : ℝ, ∫⁻ r in Ioi (0 : ℝ), g (t • η + r • ((w : (ℝ ∙ η)ᗮ) : E d)) *
            ENNReal.ofReal (r ^ (d - 2))) ∂((volume : Measure (ℝ ∙ η)ᗮ).toSphere) := by
          refine lintegral_lintegral_swap ?_
          exact hswap
      _ = ∫⁻ w, (∫⁻ ρ in Ioi (0 : ℝ), ∫⁻ θ in Ioo (0 : ℝ) π,
            g ((ρ * Real.cos θ) • η + (ρ * Real.sin θ) • ((w : (ℝ ∙ η)ᗮ) : E d)) *
            ENNReal.ofReal (ρ ^ (d - 2 + 1) * Real.sin θ ^ (d - 2)))
            ∂((volume : Measure (ℝ ∙ η)ᗮ).toSphere) := by
          refine lintegral_congr fun w => ?_
          exact lintegral_halfplane_polar (d - 2)
            (G := fun q => g (q.1 • η + q.2 • ((w : (ℝ ∙ η)ᗮ) : E d))) (hg.comp (by fun_prop))
      _ = ∫⁻ w, J * Φ w ∂((volume : Measure (ℝ ∙ η)ᗮ).toSphere) := by
          refine lintegral_congr fun w => ?_
          rw [hJdef, ← lintegral_mul_const _ hind]
          refine setLIntegral_congr_fun measurableSet_Ioi fun ρ hρ => ?_
          have hθm : Measurable fun θ : ℝ =>
              F (geodPolar η hη (w, θ)) * ENNReal.ofReal (Real.sin θ ^ (d - 2)) :=
            hFθ.comp measurable_prodMk_left
          rw [hΦdef]
          beta_reduce
          rw [← lintegral_const_mul _ hθm]
          refine setLIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
          have harg : (ρ * Real.cos θ) • η + (ρ * Real.sin θ) • ((w : (ℝ ∙ η)ᗮ) : E d) =
              ρ • ((geodPolar η hη (w, θ) : sphere (0 : E d) 1) : E d) := by
            rw [coe_geodPolar, geod, smul_add, smul_smul, smul_smul]
          rw [harg, hgdef, aux_gp_g_smul hη F hρ, show d - 2 + 1 = d - 1 by omega,
            ENNReal.ofReal_mul (pow_nonneg (le_of_lt hρ) _)]
          ring
      _ = J * ∫⁻ w, Φ w ∂((volume : Measure (ℝ ∙ η)ᗮ).toSphere) := lintegral_const_mul _ hΦ
  have h := hc'
  rw [hb, ← mul_assoc, mul_comm J] at h
  exact (ENNReal.mul_left_inj hJ0 hJtop).1 h

/-- **Geodesic polar coordinates about `η`, `lintegral` form with the unnormalised constants**:
for `d ≥ 2`, a unit `η` and measurable `F : S^{d−1} → [0, ∞]`,
`∫ F dω = (∫_{S_η} ∫_0^π F(geod η w x) sin^{d−2}x dx ds(w)) / ∫_0^π sin^{d−2}`.
The core computation (module docstring); every other statement of this file is a corollary. -/
theorem lintegral_omega_eq_geodPolar {d : ℕ} (hd : 2 ≤ d) {η : E d} (hη : ‖η‖ = 1)
    {F : sphere (0 : E d) 1 → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ u, F u ∂(omega d) =
      ∫⁻ w, (∫⁻ x in Ioo (0 : ℝ) π, F (geodPolar η hη (w, x)) *
        ENNReal.ofReal (Real.sin x ^ (d - 2) / ∫ t in (0 : ℝ)..π, Real.sin t ^ (d - 2)))
        ∂(omegaOf (ℝ ∙ η)ᗮ) := by
  have hη0 : η ≠ 0 := by rintro rfl; simp at hη
  obtain ⟨c, hc0, hctop, hc⟩ := exists_map_splitEquiv_eq_smul η hη0
  have hfr : Module.finrank ℝ (ℝ ∙ η)ᗮ = d - 1 := by
    have : Fact (Module.finrank ℝ (E d) = (d - 1) + 1) :=
      ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
    exact Submodule.finrank_orthogonal_span_singleton hη0
  have : Nontrivial (ℝ ∙ η)ᗮ := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have : Nontrivial (E d) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have hI : 0 < ∫ t in (0 : ℝ)..π, Real.sin t ^ (d - 2) := integral_sin_pow_pos d
  have hi0 : ENNReal.ofReal (∫ t in (0 : ℝ)..π, Real.sin t ^ (d - 2)) ≠ 0 :=
    (ENNReal.ofReal_pos.2 hI).ne'
  have hitop : ENNReal.ofReal (∫ t in (0 : ℝ)..π, Real.sin t ^ (d - 2)) ≠ ⊤ :=
    ENNReal.ofReal_ne_top
  have h1 := aux_gp_core hd hη hη0 hc hF
  have h2 := aux_gp_core hd hη hη0 hc (F := fun _ => 1) measurable_const
  simp only [one_mul, lintegral_one, aux_gp_lintegral_sin_pow, lintegral_const] at h2
  have hinner : ∀ w : sphere (0 : (ℝ ∙ η)ᗮ) 1, ∫⁻ x in Ioo (0 : ℝ) π, F (geodPolar η hη (w, x)) *
      ENNReal.ofReal (Real.sin x ^ (d - 2) / ∫ t in (0 : ℝ)..π, Real.sin t ^ (d - 2)) =
      (∫⁻ x in Ioo (0 : ℝ) π, F (geodPolar η hη (w, x)) * ENNReal.ofReal (Real.sin x ^ (d - 2))) *
        (ENNReal.ofReal (∫ t in (0 : ℝ)..π, Real.sin t ^ (d - 2)))⁻¹ := by
    intro w
    rw [← lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 hi0)]
    refine lintegral_congr fun x => ?_
    rw [ENNReal.ofReal_div_of_pos hI, div_eq_mul_inv, mul_assoc]
  simp_rw [hinner]
  rw [omega_eq_omegaOf, lintegral_omegaOf, lintegral_omegaOf,
    lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 hi0), ← h1]
  set a := (volume : Measure (E d)).toSphere univ
  set b := (volume : Measure (ℝ ∙ η)ᗮ).toSphere univ
  set i := ENNReal.ofReal (∫ t in (0 : ℝ)..π, Real.sin t ^ (d - 2))
  have hb0 : b ≠ 0 := fun h => (volume : Measure (ℝ ∙ η)ᗮ).toSphere_ne_zero
    (Measure.measure_univ_eq_zero.1 h)
  have hbtop : b ≠ ⊤ := measure_ne_top _ _
  have key : b⁻¹ * c * i⁻¹ = a⁻¹ := by
    refine ENNReal.eq_inv_of_mul_eq_one_left ?_
    rw [show b⁻¹ * c * i⁻¹ * a = b⁻¹ * i⁻¹ * (c * a) by ring, h2,
      show b⁻¹ * i⁻¹ * (i * b) = (b⁻¹ * b) * (i⁻¹ * i) by ring,
      ENNReal.inv_mul_cancel hb0 hbtop, ENNReal.inv_mul_cancel hi0 hitop, one_mul]
  rw [← key]
  ring

/-- **The measure identity**: `ω = (s ⊗ ν_d).map geodPolar` (`d ≥ 2`). -/
theorem omega_eq_map_geodPolar {d : ℕ} (hd : 2 ≤ d) {η : E d} (hη : ‖η‖ = 1) :
    omega d = ((omegaOf (ℝ ∙ η)ᗮ).prod (angleLaw d)).map (geodPolar η hη) := by
  ext A hA
  rw [Measure.map_apply (measurable_geodPolar hη) hA, ← lintegral_indicator_one hA,
    lintegral_omega_eq_geodPolar hd hη (measurable_one.indicator hA),
    ← lintegral_indicator_one (hA.preimage (measurable_geodPolar hη)),
    lintegral_prod _
      ((measurable_one.indicator (hA.preimage (measurable_geodPolar hη))).aemeasurable)]
  refine lintegral_congr fun w => ?_
  rw [lintegral_angleLaw d]
  · rfl
  · exact (measurable_one.indicator hA).comp
      ((measurable_geodPolar hη).comp (measurable_const.prodMk measurable_id))

/-! ### Corollaries: lintegral, Bochner and set-measure forms -/

/-- `lintegral` form, iterated with `w` outside. -/
theorem lintegral_geodPolar {d : ℕ} (hd : 2 ≤ d) {η : E d} (hη : ‖η‖ = 1)
    {F : sphere (0 : E d) 1 → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ u, F u ∂(omega d) =
      ∫⁻ w, (∫⁻ x, F (geodPolar η hη (w, x)) ∂(angleLaw d)) ∂(omegaOf (ℝ ∙ η)ᗮ) := by
  rw [omega_eq_map_geodPolar hd hη, lintegral_map hF (measurable_geodPolar hη)]
  exact lintegral_prod (fun p => F (geodPolar η hη p))
    (hF.comp (measurable_geodPolar hη)).aemeasurable

/-- A bounded measurable function on the sphere is integrable against the pulled-back product
measure. -/
theorem integrable_comp_geodPolar {d : ℕ} {η : E d} (hη : ‖η‖ = 1) {F : sphere (0 : E d) 1 → ℝ}
    (hF : Measurable F) {M : ℝ} (hM : ∀ u, |F u| ≤ M) :
    Integrable (fun p => F (geodPolar η hη p)) ((omegaOf (ℝ ∙ η)ᗮ).prod (angleLaw d)) :=
  Integrable.of_bound (hF.comp (measurable_geodPolar hη)).aestronglyMeasurable M
    (Filter.Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hM _)

/-- Bochner integral against `ν_d` as a weighted interval integral over `[0, π]`. -/
private lemma aux_gp_integral_angleLaw (d : ℕ) (f : ℝ → ℝ) :
    ∫ x, f x ∂(angleLaw d) =
      (∫ x in (0 : ℝ)..π, f x * Real.sin x ^ (d - 2)) /
        ∫ t in (0 : ℝ)..π, Real.sin t ^ (d - 2) := by
  have hI := integral_sin_pow_pos d
  have hρ : Measurable fun x => Real.toNNReal
      (Real.sin x ^ (d - 2) / ∫ t in (0 : ℝ)..π, Real.sin t ^ (d - 2)) :=
    (((Real.continuous_sin.pow (d - 2)).div_const _).measurable).real_toNNReal
  have h : angleLaw d = ((volume : Measure ℝ).restrict (Ioo 0 π)).withDensity fun x =>
      ((Real.toNNReal (Real.sin x ^ (d - 2) / ∫ t in (0 : ℝ)..π, Real.sin t ^ (d - 2)) : NNReal) :
        ℝ≥0∞) := rfl
  rw [h, integral_withDensity_eq_integral_smul hρ]
  rw [setIntegral_congr_fun measurableSet_Ioo (g := fun x =>
    f x * Real.sin x ^ (d - 2) / ∫ t in (0 : ℝ)..π, Real.sin t ^ (d - 2)) fun x hx => by
      rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _
        (div_nonneg (pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hx.1.le hx.2.le) _) hI.le)]
      ring]
  rw [integral_div, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le Real.pi_pos.le]

/-- **Bochner form, `w` outside**: for bounded measurable `F`,
`∫ F dω = ∫_{S_η} ( ∫_0^π F(geod η w x) sin^{d−2}x dx / ∫_0^π sin^{d−2} ) ds(w)`. -/
theorem integral_geodPolar {d : ℕ} (hd : 2 ≤ d) {η : E d} (hη : ‖η‖ = 1)
    {F : sphere (0 : E d) 1 → ℝ} (hF : Measurable F) {M : ℝ} (hM : ∀ u, |F u| ≤ M) :
    ∫ u, F u ∂(omega d) =
      ∫ w, (∫ x in (0 : ℝ)..π, F (geodPolar η hη (w, x)) * Real.sin x ^ (d - 2)) /
        (∫ t in (0 : ℝ)..π, Real.sin t ^ (d - 2)) ∂(omegaOf (ℝ ∙ η)ᗮ) := by
  rw [omega_eq_map_geodPolar hd hη, integral_map (measurable_geodPolar hη).aemeasurable
    hF.aestronglyMeasurable, integral_prod _ (integrable_comp_geodPolar hη hF hM)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun w => aux_gp_integral_angleLaw d _)

/-- **Bochner form, `x` outside**: for bounded measurable `F`,
`∫ F dω = ∫_0^π ( ∫_{S_η} F(geod η w x) ds(w) ) sin^{d−2}x dx / ∫_0^π sin^{d−2}`. -/
theorem integral_geodPolar' {d : ℕ} (hd : 2 ≤ d) {η : E d} (hη : ‖η‖ = 1)
    {F : sphere (0 : E d) 1 → ℝ} (hF : Measurable F) {M : ℝ} (hM : ∀ u, |F u| ≤ M) :
    ∫ u, F u ∂(omega d) =
      (∫ x in (0 : ℝ)..π, (∫ w, F (geodPolar η hη (w, x)) ∂(omegaOf (ℝ ∙ η)ᗮ)) *
        Real.sin x ^ (d - 2)) / (∫ t in (0 : ℝ)..π, Real.sin t ^ (d - 2)) := by
  rw [omega_eq_map_geodPolar hd hη, integral_map (measurable_geodPolar hη).aemeasurable
    hF.aestronglyMeasurable, integral_prod_symm _ (integrable_comp_geodPolar hη hF hM)]
  exact aux_gp_integral_angleLaw d _

/-- Bochner integral against `ν_d` as a weighted interval integral over `[0, π]`, for any
`f : ℝ → ℝ` (no integrability needed: both sides vanish together). -/
theorem integral_angleLaw (d : ℕ) (f : ℝ → ℝ) :
    ∫ x, f x ∂(angleLaw d) =
      (∫ x in (0 : ℝ)..π, f x * Real.sin x ^ (d - 2)) /
        ∫ t in (0 : ℝ)..π, Real.sin t ^ (d - 2) :=
  aux_gp_integral_angleLaw d f

/-- For bounded measurable `F` the ray integrals `w ↦ ∫ F(geod η w x) dν_d(x)` form an
`s`-integrable function (Fubini's integrability clause). -/
theorem integrable_integral_angleLaw_geodPolar {d : ℕ} {η : E d} (hη : ‖η‖ = 1)
    {F : sphere (0 : E d) 1 → ℝ} (hF : Measurable F) {M : ℝ} (hM : ∀ u, |F u| ≤ M) :
    Integrable (fun w => ∫ x, F (geodPolar η hη (w, x)) ∂(angleLaw d)) (omegaOf (ℝ ∙ η)ᗮ) :=
  (integrable_comp_geodPolar hη hF hM).integral_prod_left

/-- **Set-measure form**: for measurable `A ⊆ S^{d−1}`,
`ω(A) = ∫_0^π s{w : geod η w x ∈ A} sin^{d−2}x dx / ∫_0^π sin^{d−2}`. -/
theorem measureReal_geodPolar {d : ℕ} (hd : 2 ≤ d) {η : E d} (hη : ‖η‖ = 1)
    {A : Set (sphere (0 : E d) 1)} (hA : MeasurableSet A) :
    (omega d).real A =
      (∫ x in (0 : ℝ)..π, (omegaOf (ℝ ∙ η)ᗮ).real {w | geodPolar η hη (w, x) ∈ A} *
        Real.sin x ^ (d - 2)) / (∫ t in (0 : ℝ)..π, Real.sin t ^ (d - 2)) := by
  have hF : Measurable (A.indicator (1 : sphere (0 : E d) 1 → ℝ)) :=
    measurable_one.indicator hA
  have hM : ∀ u, |A.indicator (1 : sphere (0 : E d) 1 → ℝ) u| ≤ 1 := by
    intro u; by_cases hu : u ∈ A <;> simp [hu]
  have h := integral_geodPolar' hd hη hF hM
  rw [integral_indicator_one hA] at h
  rw [h]
  congr 1
  refine intervalIntegral.integral_congr fun x _ => ?_
  have hS : MeasurableSet {w : sphere (0 : (ℝ ∙ η)ᗮ) 1 | geodPolar η hη (w, x) ∈ A} :=
    hA.preimage ((measurable_geodPolar hη).comp measurable_prodMk_right)
  have he : (fun w : sphere (0 : (ℝ ∙ η)ᗮ) 1 =>
      A.indicator (1 : sphere (0 : E d) 1 → ℝ) (geodPolar η hη (w, x))) =
      {w : sphere (0 : (ℝ ∙ η)ᗮ) 1 | geodPolar η hη (w, x) ∈ A}.indicator 1 := by
    funext w
    by_cases hw : geodPolar η hη (w, x) ∈ A
    · rw [indicator_of_mem hw, indicator_of_mem (show w ∈ {w : sphere (0 : (ℝ ∙ η)ᗮ) 1 |
        geodPolar η hη (w, x) ∈ A} from hw)]
      rfl
    · rw [indicator_of_notMem hw, indicator_of_notMem (show w ∉ {w : sphere (0 : (ℝ ∙ η)ᗮ) 1 |
        geodPolar η hη (w, x) ∈ A} from hw)]
  simp only [he, integral_indicator_one hS]

/-- The sections `x ↦ s{w : geod η w x ∈ A}` of a measurable set are measurable in `x`. -/
theorem measurable_section_geodPolar {d : ℕ} {η : E d} (hη : ‖η‖ = 1)
    {A : Set (sphere (0 : E d) 1)} (hA : MeasurableSet A) :
    Measurable fun x : ℝ => (omegaOf (ℝ ∙ η)ᗮ).real {w | geodPolar η hη (w, x) ∈ A} := by
  have h : MeasurableSet {p : sphere (0 : (ℝ ∙ η)ᗮ) 1 × ℝ | geodPolar η hη p ∈ A} :=
    hA.preimage (measurable_geodPolar hη)
  exact (measurable_measure_prodMk_right (μ := omegaOf (ℝ ∙ η)ᗮ) h).ennreal_toReal

/-- **Cross-check**: the one-variable shadow `integral_angle_eq` re-derived from the product
decomposition — for `f` of the angle alone, `∠(geod η w x, η) = x` collapses the inner integral.
This is the check that the new tool agrees with the old where both apply. -/
theorem integral_geodPolar_angle {d : ℕ} (hd : 2 ≤ d) {η : E d} (hη : ‖η‖ = 1) {f : ℝ → ℝ}
    (hf : Measurable f) {M : ℝ} (hM : ∀ x ∈ Icc (0 : ℝ) π, |f x| ≤ M) :
    ∫ u, f (angle (u : E d) η) ∂(omega d) =
      (∫ x in (0 : ℝ)..π, f x * Real.sin x ^ (d - 2)) /
        (∫ x in (0 : ℝ)..π, Real.sin x ^ (d - 2)) := by
  have hη0 : η ≠ 0 := by rintro rfl; simp at hη
  have hfr : Module.finrank ℝ (ℝ ∙ η)ᗮ = d - 1 := by
    have : Fact (Module.finrank ℝ (E d) = (d - 1) + 1) :=
      ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
    exact Submodule.finrank_orthogonal_span_singleton hη0
  have : Nontrivial (ℝ ∙ η)ᗮ := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hang : Measurable fun y : E d => angle y η := by unfold angle; fun_prop
  have hF : Measurable fun u : sphere (0 : E d) 1 => f (angle (u : E d) η) :=
    hf.comp (hang.comp measurable_subtype_coe)
  have hM' : ∀ u : sphere (0 : E d) 1, |f (angle (u : E d) η)| ≤ M :=
    fun u => hM _ ⟨angle_nonneg _ _, angle_le_pi _ _⟩
  rw [integral_geodPolar' hd hη hF hM']
  congr 1
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le Real.pi_pos.le] at hx
  have hw : ∀ w : sphere (0 : (ℝ ∙ η)ᗮ) 1,
      angle ((geodPolar η hη (w, x) : sphere (0 : E d) 1) : E d) η = x := fun w =>
    angle_geod_left hη (by rw [Submodule.norm_coe]; exact norm_eq_of_mem_sphere w)
      (inner_orthogonal_singleton (w : (ℝ ∙ η)ᗮ)) hx.1 hx.2
  simp only [hw, integral_const, probReal_univ, one_smul]

end Sausage
