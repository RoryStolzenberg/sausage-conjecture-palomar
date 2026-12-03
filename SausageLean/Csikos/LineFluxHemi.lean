module

public import SausageLean.FW
public import SausageLean.Csikos.LineFluxProj

@[expose] public section

/-!
# The hemisphere law: the flux of a constant field through the unit sphere, as a ball integral

For a unit vector `b` of a finite-dimensional real inner product space `W` (`n = dim W ≥ 2`), the
signed weight `⟨ξ, b⟩ dω(ξ)` on the unit sphere is, on each hemisphere, Lebesgue measure of the
unit ball of `b^⊥` divided by `|S^{n−1}|`, with the hemisphere's sign. This is the first step of
the line-jump flux identity (the second half of the variational formula behind Csikós 2001,
Theorem 5.1, which the paper uses through the code-contraction lemma, the profile-rate lemma and the
layer-variation lemma): it turns the section term of the moving-cap derivative into an integral over
chords along `b`. Everything is stated for an arbitrary `W`, because the section term lives on the
sphere of the subspace `a^⊥`.

## The fixed statements

1. `integral_omegaOf_linearIsometryEquiv` (with `sphereHomeomorph`): `∫_{S(V)} G(f u) dω_V =
   ∫_{S(W)} G dω_W` for a linear isometry equivalence `f` and any `G`. Consumed by 2; also the
   rotation transport of a sphere integral from one pole to another.
2. `integral_omegaOf_geod`: geodesic polar coordinates about a unit `b` of `W`,
   `∫_{S(W)} F dω = ∫_{S(b^⊥)} (∫_0^π F(cos θ · b + sin θ · ζ) sin^{n−2}θ dθ / Z_n) dω(ζ)` for
   bounded measurable `F` (`GeodesicPolar`'s `integral_geodPolar` transported along an
   orthonormal basis). Consumed by 5.
3. `integral_indicator_ball_eq`: polar coordinates on the unit ball of `V`,
   `∫_{‖y‖<1} H = |S^{m−1}| ∫_{S(V)} ∫_0^1 H(ρ ζ) ρ^{m−1} dρ dω(ζ)`, `m = dim V`. Consumed by 5.
4. `integral_cos_mul_sin_pow_eq`: `∫_0^π g(cos θ · b + sin θ · z) cos θ sin^k θ dθ
   = ∫_0^1 (g(√(1−ρ²) b + ρ z) − g(−√(1−ρ²) b + ρ z)) ρ^k dρ` (the substitution `ρ = sin θ` on
   each half of `[0, π]`, keeping the sign of `cos θ`). Consumed by 5.
5. `integral_mul_inner_omegaOf_eq` (**the hemisphere law**): for bounded measurable `g`,
   `∫_{S(W)} g(ξ) ⟨ξ, b⟩ dω(ξ) = |S^{n−1}|^{−1} ∫_{z ∈ b^⊥, ‖z‖ < 1}
   (g(z + √(1 − ‖z‖²) b) − g(z − √(1 − ‖z‖²) b)) dz`. Consumed by `integral_halfVec_mul_inner`
   (the line-jump flux identity).

The constant is `|S^{n−1}| = sphereAreaDim n`, through `Z_n |S^{n−2}| = |S^{n−1}|`
(`sinPowInt_mul_sphereAreaDim`).
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace Real ENNReal

noncomputable section

namespace Sausage.Csikos

/-! ### Transport of the normalised sphere measure along a linear isometry -/

section Transport

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W] in
/-- The homeomorphism of unit spheres induced by a linear isometry equivalence. -/
def sphereHomeomorph (f : V ≃ₗᵢ[ℝ] W) : sphere (0 : V) 1 ≃ₜ sphere (0 : W) 1 :=
  f.toHomeomorph.subtype fun _ => by simp

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W] in
@[simp]
theorem coe_sphereHomeomorph (f : V ≃ₗᵢ[ℝ] W) (u : sphere (0 : V) 1) :
    ((sphereHomeomorph f u : sphere (0 : W) 1) : W) = f u := rfl

/-- `∫_{S(V)} G(f u) dω_V = ∫_{S(W)} G dω_W` for a linear isometry equivalence `f` and any `G`. -/
theorem integral_omegaOf_linearIsometryEquiv (f : V ≃ₗᵢ[ℝ] W) (G : sphere (0 : W) 1 → ℝ) :
    ∫ u, G (sphereHomeomorph f u) ∂(omegaOf V) = ∫ w, G w ∂(omegaOf W) := by
  have hemb : MeasurableEmbedding (sphereHomeomorph f) := (sphereHomeomorph f).measurableEmbedding
  have hmap : (omegaOf V).map (sphereHomeomorph f) = omegaOf W := by
    ext s hs
    rw [hemb.map_apply]
    exact omegaOf_preimage_linearIsometryEquiv f hs
  rw [← hmap, hemb.integral_map]

end Transport

/-! ### Geodesic polar coordinates about a pole of an arbitrary space -/

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]

/-- `(ℝ ∙ b)ᗮ` is carried onto `(ℝ ∙ f b)ᗮ` by a linear isometry equivalence `f`. -/
def orthogonalSpanEquiv {W' : Type*} [NormedAddCommGroup W'] [InnerProductSpace ℝ W']
    (f : W ≃ₗᵢ[ℝ] W') (b : W) : (ℝ ∙ b)ᗮ ≃ₗᵢ[ℝ] (ℝ ∙ f b)ᗮ :=
  (LinearIsometryEquiv.submoduleMap (ℝ ∙ b)ᗮ f).trans
    (LinearIsometryEquiv.ofEq _ _ (by
      ext w
      simp only [Submodule.mem_map, Submodule.mem_orthogonal_singleton_iff_inner_right]
      constructor
      · rintro ⟨z, hz, rfl⟩
        change ⟪f b, f z⟫ = 0
        rw [LinearIsometryEquiv.inner_map_map, hz]
      · intro hw
        refine ⟨f.symm w, ?_, f.apply_symm_apply w⟩
        rw [← LinearIsometryEquiv.inner_map_map f, f.apply_symm_apply, hw]))

omit [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] in
theorem coe_orthogonalSpanEquiv {W' : Type*} [NormedAddCommGroup W'] [InnerProductSpace ℝ W']
    (f : W ≃ₗᵢ[ℝ] W') (b : W) (z : (ℝ ∙ b)ᗮ) :
    ((orthogonalSpanEquiv f b z : (ℝ ∙ f b)ᗮ) : W') = f z := rfl

/-- **Geodesic polar coordinates in an arbitrary space** (`GeodesicPolar`'s `integral_geodPolar`
transported along an orthonormal basis): for a unit `b ∈ W`, `n = dim W ≥ 2`, and bounded
measurable `F`,
`∫_{S(W)} F dω = ∫_{S(b^⊥)} (∫_0^π F(cos θ · b + sin θ · ζ) sin^{n−2}θ dθ / Z_n) dω(ζ)`. -/
theorem integral_omegaOf_geod (hn : 2 ≤ Module.finrank ℝ W) {b : W} (hb : ‖b‖ = 1) {F : W → ℝ}
    (hF : Measurable F) {M : ℝ} (hM : ∀ x, ‖x‖ = 1 → |F x| ≤ M) :
    ∫ ξ, F (ξ : W) ∂(omegaOf W) =
      ∫ ζ, (∫ θ in (0 : ℝ)..π, F (Real.cos θ • b + Real.sin θ • ((ζ : (ℝ ∙ b)ᗮ) : W)) *
          Real.sin θ ^ (Module.finrank ℝ W - 2)) / sinPowInt (Module.finrank ℝ W)
        ∂(omegaOf (ℝ ∙ b)ᗮ) := by
  set n := Module.finrank ℝ W with hn_def
  let e : W ≃ₗᵢ[ℝ] E n := (stdOrthonormalBasis ℝ W).repr
  have heb : ‖e b‖ = 1 := by rw [LinearIsometryEquiv.norm_map, hb]
  -- step 1: move to `E n`
  have h1 := integral_omegaOf_linearIsometryEquiv e.symm (fun ξ => F (ξ : W))
  rw [← h1]
  -- step 2: geodesic polar coordinates about `e b`
  have hF' : Measurable fun u : sphere (0 : E n) 1 => F (e.symm u) :=
    hF.comp (e.symm.continuous.measurable.comp measurable_subtype_coe)
  have h2 := integral_geodPolar (d := n) hn heb hF' (M := M) (fun u => hM _ (by
    rw [LinearIsometryEquiv.norm_map]; exact norm_eq_of_mem_sphere u))
  simp only [omega_eq_omegaOf] at h2
  change ∫ u, F (e.symm u) ∂(omegaOf (E n)) = _
  rw [h2]
  -- step 3: move the outer integral back to `b^⊥`
  have h3 := integral_omegaOf_linearIsometryEquiv (orthogonalSpanEquiv e b)
    (fun w => (∫ θ in (0 : ℝ)..π, F (e.symm (geodPolar (e b) heb (w, θ))) *
      Real.sin θ ^ (n - 2)) / ∫ t in (0 : ℝ)..π, Real.sin t ^ (n - 2))
  rw [← h3]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ζ => ?_)
  simp only [sinPowInt]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ => ?_
  simp only [coe_geodPolar, geod, map_add, map_smul, coe_sphereHomeomorph,
    coe_orthogonalSpanEquiv, LinearIsometryEquiv.symm_apply_apply]

/-! ### Polar coordinates in the ball of an arbitrary space -/

section Polar

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [Nontrivial V]

/-- **Polar coordinates on the unit ball**: for bounded measurable `H` on `V`, `m = dim V ≥ 1`,
`∫_{‖y‖ < 1} H = |S^{m−1}| ∫_{S(V)} ∫_0^1 H(ρ ζ) ρ^{m−1} dρ dω(ζ)`. -/
theorem integral_indicator_ball_eq (H : V → ℝ) (hH : Measurable H) {M : ℝ}
    (hM : ∀ y, |H y| ≤ M) :
    ∫ y, (ball (0 : V) 1).indicator H y =
      sphereAreaDim (Module.finrank ℝ V) *
        ∫ ζ, (∫ ρ in Ioo (0 : ℝ) 1, H (ρ • (ζ : V)) * ρ ^ (Module.finrank ℝ V - 1))
          ∂(omegaOf V) := by
  set m := Module.finrank ℝ V with hm
  set f : V → ℝ := (ball (0 : V) 1).indicator H with hf
  have hfm : Measurable f := hH.indicator measurableSet_ball
  -- `f` in polar coordinates
  set g : sphere (0 : V) 1 × Ioi (0 : ℝ) → ℝ := fun p => f ((p.2 : ℝ) • (p.1 : V)) with hg
  have hgm : Measurable g := hfm.comp (by fun_prop)
  have h1 : ∫ y, f y = ∫ p, g p ∂((volume : Measure V).toSphere.prod
      (Measure.volumeIoiPow (m - 1))) := by
    have hmp :=
      (Measure.measurePreserving_homeomorphUnitSphereProd (volume : Measure V)).integral_comp
        (Homeomorph.measurableEmbedding (homeomorphUnitSphereProd V)) g
    rw [← hmp]
    have hc : ∫ y, f y = ∫ y in ({0}ᶜ : Set V), f y := by
      rw [restrict_compl_singleton]
    rw [hc, ← integral_subtype_comap (measurableSet_singleton (0 : V)).compl f]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have hx : (x : V) ≠ 0 := x.2
    simp only [hg, homeomorphUnitSphereProd_apply_snd_coe, homeomorphUnitSphereProd_apply_fst_coe,
      smul_inv_smul₀ (norm_ne_zero_iff.2 hx)]
  -- the inner integral along each ray
  have hray : ∀ ζ : sphere (0 : V) 1, ∫ r, g (ζ, r) ∂(Measure.volumeIoiPow (m - 1)) =
      ∫ ρ in Ioo (0 : ℝ) 1, H (ρ • (ζ : V)) * ρ ^ (m - 1) := by
    intro ζ
    have hζ : ‖(ζ : V)‖ = 1 := norm_eq_of_mem_sphere ζ
    rw [Measure.volumeIoiPow, integral_withDensity_eq_integral_toReal_smul
      ((measurable_subtype_coe.pow_const _).ennreal_ofReal)
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
      integral_subtype_comap measurableSet_Ioi (fun r : ℝ =>
        (ENNReal.ofReal (r ^ (m - 1))).toReal • f (r • (ζ : V))),
      ← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
    by_cases hr0 : 0 < r
    · have hn : ‖r • (ζ : V)‖ = r := by rw [norm_smul, hζ, mul_one, Real.norm_of_nonneg hr0.le]
      by_cases hr1 : r < 1
      · rw [indicator_of_mem (show r ∈ Ioi (0 : ℝ) from hr0),
          indicator_of_mem (show r ∈ Ioo (0 : ℝ) 1 from ⟨hr0, hr1⟩), hf,
          indicator_of_mem (show r • (ζ : V) ∈ ball (0 : V) 1 by
            rw [mem_ball_zero_iff, hn]; exact hr1),
          ENNReal.toReal_ofReal (pow_nonneg hr0.le _), smul_eq_mul, mul_comm]
      · rw [indicator_of_mem (show r ∈ Ioi (0 : ℝ) from hr0),
          indicator_of_notMem (show r ∉ Ioo (0 : ℝ) 1 from fun h => hr1 h.2), hf,
          indicator_of_notMem (show r • (ζ : V) ∉ ball (0 : V) 1 by
            rw [mem_ball_zero_iff, hn]; exact hr1), smul_zero]
    · rw [indicator_of_notMem (show r ∉ Ioi (0 : ℝ) from hr0),
        indicator_of_notMem (show r ∉ Ioo (0 : ℝ) 1 from fun h => hr0 h.1)]
  -- Fubini
  have hint : Integrable g ((volume : Measure V).toSphere.prod (Measure.volumeIoiPow (m - 1))) := by
    have hfin : ((volume : Measure V).toSphere.prod (Measure.volumeIoiPow (m - 1)))
        {p | (p.2 : ℝ) < 1} < ⊤ := by
      have : {p : sphere (0 : V) 1 × Ioi (0 : ℝ) | (p.2 : ℝ) < 1} =
          univ ×ˢ {r : Ioi (0 : ℝ) | (r : ℝ) < 1} := by ext; simp
      rw [this, Measure.prod_prod]
      refine ENNReal.mul_lt_top (measure_lt_top _ _) ?_
      have hI : {r : Ioi (0 : ℝ) | (r : ℝ) < 1} = Iio ⟨1, mem_Ioi.2 one_pos⟩ := by
        ext r; exact Iff.rfl
      rw [hI, Measure.volumeIoiPow_apply_Iio]
      exact ENNReal.ofReal_lt_top
    have hSm : MeasurableSet {p : sphere (0 : V) 1 × Ioi (0 : ℝ) | (p.2 : ℝ) < 1} :=
      measurableSet_lt (measurable_subtype_coe.comp measurable_snd) measurable_const
    refine Integrable.mono' (g := {p : sphere (0 : V) 1 × Ioi (0 : ℝ) | (p.2 : ℝ) < 1}.indicator
      (fun _ => M)) ?_ hgm.aestronglyMeasurable ?_
    · exact (integrableOn_const hfin.ne).integrable_indicator hSm
    · refine Filter.Eventually.of_forall fun p => ?_
      have hp : ‖((p.2 : ℝ) • (p.1 : V))‖ = p.2 := by
        rw [norm_smul, norm_eq_of_mem_sphere p.1, mul_one, Real.norm_of_nonneg p.2.2.out.le]
      by_cases h : (p.2 : ℝ) < 1
      · rw [indicator_of_mem (show p ∈ {p : sphere (0 : V) 1 × Ioi (0 : ℝ) | (p.2 : ℝ) < 1}
          from h), Real.norm_eq_abs]
        simp only [hg, hf]
        by_cases hb : (p.2 : ℝ) • (p.1 : V) ∈ ball (0 : V) 1
        · rw [indicator_of_mem hb]; exact hM _
        · rw [indicator_of_notMem hb, abs_zero]; exact (abs_nonneg _).trans (hM 0)
      · rw [indicator_of_notMem (show p ∉ {p : sphere (0 : V) 1 × Ioi (0 : ℝ) | (p.2 : ℝ) < 1}
          from h)]
        simp only [hg, hf]
        rw [indicator_of_notMem (show (p.2 : ℝ) • (p.1 : V) ∉ ball (0 : V) 1 by
          rw [mem_ball_zero_iff, hp]; exact h), norm_zero]
  rw [h1, integral_prod g hint]
  simp_rw [hray]
  -- normalise the sphere measure
  have hT := toSphere_univ_toReal_eq_sphereAreaDim (W := V)
  rw [omegaOf, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv, hT, ← mul_assoc,
    mul_inv_cancel₀ ?_, one_mul]
  rw [← hT]
  exact (ENNReal.toReal_pos (Measure.measure_univ_ne_zero.2 (Measure.toSphere_ne_zero _))
    (measure_ne_top _ _)).ne'

end Polar

/-! ### The hemisphere law -/

/-- `sin` maps `(0, π/2)` onto `(0, 1)`. -/
theorem sin_image_Ioo_zero_pi_div_two : Real.sin '' Ioo 0 (π / 2) = Ioo 0 1 := by
  ext ρ
  constructor
  · rintro ⟨θ, ⟨h0, h1⟩, rfl⟩
    refine ⟨Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos]), ?_⟩
    rw [← Real.sin_pi_div_two]
    exact Real.strictMonoOn_sin ⟨by linarith, h1.le⟩ ⟨by linarith [Real.pi_pos], le_rfl⟩ h1
  · rintro ⟨h0, h1⟩
    refine ⟨Real.arcsin ρ, ⟨Real.arcsin_pos.2 h0, ?_⟩, Real.sin_arcsin (by linarith) h1.le⟩
    exact Real.arcsin_lt_pi_div_two.2 h1

/-- **The hemisphere law along one ray-circle.** For bounded measurable `g`,
`∫_0^π g(cos θ · b + sin θ · z) cos θ sin^k θ dθ
  = ∫_0^1 (g(√(1 − ρ²) b + ρ z) − g(−√(1 − ρ²) b + ρ z)) ρ^k dρ`
(substitute `ρ = sin θ` on each half of `[0, π]`; the weight `cos θ` keeps its sign). -/
theorem integral_cos_mul_sin_pow_eq (b z : W) {g : W → ℝ} (hg : Measurable g) {M : ℝ}
    (hM : ∀ x, |g x| ≤ M) (k : ℕ) :
    ∫ θ in (0 : ℝ)..π, g (Real.cos θ • b + Real.sin θ • z) * Real.cos θ * Real.sin θ ^ k =
      ∫ ρ in Ioo (0 : ℝ) 1, (g (√(1 - ρ ^ 2) • b + ρ • z) - g (-√(1 - ρ ^ 2) • b + ρ • z)) *
        ρ ^ k := by
  set φ : ℝ → ℝ := fun θ => g (Real.cos θ • b + Real.sin θ • z) * Real.cos θ * Real.sin θ ^ k
    with hφ
  set G : ℝ → ℝ := fun ρ =>
    (g (√(1 - ρ ^ 2) • b + ρ • z) - g (-√(1 - ρ ^ 2) • b + ρ • z)) * ρ ^ k with hG
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hφm : Measurable φ := by
    simp only [hφ]
    exact ((hg.comp (by fun_prop)).mul Real.continuous_cos.measurable).mul
      (Real.continuous_sin.measurable.pow_const _)
  have hφb : ∀ θ, ‖φ θ‖ ≤ ‖M‖ := by
    intro θ
    simp only [hφ, Real.norm_eq_abs, abs_mul, abs_pow]
    rw [abs_of_nonneg hM0]
    have h1 := Real.abs_cos_le_one θ
    have h2 : |Real.sin θ| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one θ)
    have h3 := hM (Real.cos θ • b + Real.sin θ • z)
    calc |g (Real.cos θ • b + Real.sin θ • z)| * |Real.cos θ| * |Real.sin θ| ^ k
        ≤ M * 1 * 1 := by gcongr
      _ = M := by ring
  have hii : ∀ u v : ℝ, IntervalIntegrable φ volume u v := fun u v =>
    (intervalIntegrable_const (c := M)).mono_fun hφm.aestronglyMeasurable
      (Filter.Eventually.of_forall hφb)
  have hii' : ∀ u v : ℝ, IntervalIntegrable (fun θ => φ (π - θ)) volume u v := fun u v =>
    (intervalIntegrable_const (c := M)).mono_fun
      (hφm.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun θ => hφb _)
  -- split `[0, π]` at `π/2` and reflect the upper half
  rw [← intervalIntegral.integral_add_adjacent_intervals (hii 0 (π / 2)) (hii (π / 2) π)]
  have hrefl : ∫ θ in (π / 2)..π, φ θ = ∫ θ in (0 : ℝ)..(π / 2), φ (π - θ) := by
    rw [intervalIntegral.integral_comp_sub_left φ π]
    congr 1 <;> ring
  rw [hrefl, ← intervalIntegral.integral_add (hii 0 (π / 2)) (hii' 0 (π / 2))]
  -- on `[0, π/2]` the sum is `cos θ · G(sin θ)`
  have hcongr : ∫ θ in (0 : ℝ)..(π / 2), (φ θ + φ (π - θ)) =
      ∫ θ in (0 : ℝ)..(π / 2), Real.cos θ * G (Real.sin θ) := by
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [uIcc_of_le (by linarith [Real.pi_pos])] at hθ
    have hc : Real.cos θ = √(1 - Real.sin θ ^ 2) :=
      Real.cos_eq_sqrt_one_sub_sin_sq (by linarith [hθ.1, Real.pi_pos]) hθ.2
    simp only [hφ, hG, Real.cos_pi_sub, Real.sin_pi_sub, ← hc, neg_smul]
    ring
  rw [hcongr, intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    integral_Ioc_eq_integral_Ioo, ← sin_image_Ioo_zero_pi_div_two,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun θ _ => (Real.hasDerivAt_sin θ).hasDerivWithinAt)
      (Real.injOn_sin.mono (show Ioo 0 (π / 2) ⊆ Icc (-(π / 2)) (π / 2) from
        fun θ hθ => ⟨by linarith [hθ.1, Real.pi_pos], hθ.2.le⟩))]
  refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
  rw [abs_of_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩), smul_eq_mul]

/-- **The hemisphere law** (sign-keeping projection of the sphere onto `b^⊥`): for a unit `b`
in `W`, `n = dim W ≥ 2` and bounded measurable `g`,
`∫_{S(W)} g(ξ) ⟨ξ, b⟩ dω(ξ) = |S^{n−1}|^{−1} ∫_{z ∈ b^⊥, ‖z‖ < 1}
  (g(z + √(1 − ‖z‖²) b) − g(z − √(1 − ‖z‖²) b)) dz`.
The weight `⟨ξ, b⟩ dω` is, on each hemisphere, Lebesgue measure of the unit ball of `b^⊥`
divided by `|S^{n−1}|`, with the sign of the hemisphere. -/
theorem integral_mul_inner_omegaOf_eq (hn : 2 ≤ Module.finrank ℝ W) {b : W} (hb : ‖b‖ = 1)
    {g : W → ℝ} (hg : Measurable g) {M : ℝ} (hM : ∀ x, |g x| ≤ M) :
    ∫ ξ, g (ξ : W) * ⟪(ξ : W), b⟫ ∂(omegaOf W) =
      (sphereAreaDim (Module.finrank ℝ W))⁻¹ *
        ∫ z : (ℝ ∙ b)ᗮ, (ball (0 : (ℝ ∙ b)ᗮ) 1).indicator (fun z : (ℝ ∙ b)ᗮ =>
          g ((z : W) + √(1 - ‖z‖ ^ 2) • b) - g ((z : W) - √(1 - ‖z‖ ^ 2) • b)) z := by
  set n := Module.finrank ℝ W with hn_def
  have hb0 : b ≠ 0 := unit_ne_zero hb
  have hbb : ⟪b, b⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hb, one_pow]
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hK : Module.finrank ℝ (ℝ ∙ b)ᗮ = n - 1 := by
    have h := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ b)
    rw [finrank_span_singleton hb0] at h
    omega
  have : Nontrivial (ℝ ∙ b)ᗮ := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  -- polar coordinates about `b`
  have hF : Measurable fun ξ : W => g ξ * ⟪ξ, b⟫ :=
    hg.mul (continuous_id.inner continuous_const).measurable
  rw [integral_omegaOf_geod hn hb hF (M := M) fun x hx => by
    rw [abs_mul]
    calc |g x| * |⟪x, b⟫| ≤ M * 1 := by
          gcongr
          · exact hM x
          · simpa [hx, hb] using abs_real_inner_le_norm x b
      _ = M := mul_one M]
  -- the ray-circle integrals
  set H : (ℝ ∙ b)ᗮ → ℝ := fun z =>
    g ((z : W) + √(1 - ‖z‖ ^ 2) • b) - g ((z : W) - √(1 - ‖z‖ ^ 2) • b) with hH
  have hray : ∀ ζ : sphere (0 : (ℝ ∙ b)ᗮ) 1,
      ∫ θ in (0 : ℝ)..π, g (Real.cos θ • b + Real.sin θ • ((ζ : (ℝ ∙ b)ᗮ) : W)) *
        ⟪Real.cos θ • b + Real.sin θ • ((ζ : (ℝ ∙ b)ᗮ) : W), b⟫ * Real.sin θ ^ (n - 2) =
      ∫ ρ in Ioo (0 : ℝ) 1, H (ρ • (ζ : (ℝ ∙ b)ᗮ)) * ρ ^ (n - 1 - 1) := by
    intro ζ
    have hζb : ⟪((ζ : (ℝ ∙ b)ᗮ) : W), b⟫ = 0 :=
      (Submodule.mem_orthogonal_singleton_iff_inner_left).1 (ζ : (ℝ ∙ b)ᗮ).2
    have hζ : ‖(ζ : (ℝ ∙ b)ᗮ)‖ = 1 := norm_eq_of_mem_sphere ζ
    have h1 : ∀ θ : ℝ, ⟪Real.cos θ • b + Real.sin θ • ((ζ : (ℝ ∙ b)ᗮ) : W), b⟫ = Real.cos θ := by
      intro θ
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hbb, hζb]
      ring
    rw [intervalIntegral.integral_congr (g := fun θ =>
      g (Real.cos θ • b + Real.sin θ • ((ζ : (ℝ ∙ b)ᗮ) : W)) * Real.cos θ * Real.sin θ ^ (n - 2))
      (fun θ _ => by rw [h1]), integral_cos_mul_sin_pow_eq b _ hg hM]
    refine setIntegral_congr_fun measurableSet_Ioo fun ρ hρ => ?_
    have hn' : ‖ρ • (ζ : (ℝ ∙ b)ᗮ)‖ = ρ := by
      rw [norm_smul, hζ, mul_one, Real.norm_of_nonneg hρ.1.le]
    simp only [hH, hn', Submodule.coe_smul, neg_smul, sub_eq_add_neg]
    rw [show n - 1 - 1 = n - 2 by omega, add_comm (ρ • ((ζ : (ℝ ∙ b)ᗮ) : W)),
      add_comm (ρ • ((ζ : (ℝ ∙ b)ᗮ) : W))]
  rw [← hn_def]
  simp_rw [hray]
  -- polar coordinates in the ball of `b^⊥`
  have hHm : Measurable H := by
    simp only [hH]
    exact (hg.comp (by fun_prop)).sub (hg.comp (by fun_prop))
  have hHb : ∀ z, |H z| ≤ 2 * M := fun z => by
    simp only [hH]
    have := abs_sub (g ((z : W) + √(1 - ‖z‖ ^ 2) • b)) (g ((z : W) - √(1 - ‖z‖ ^ 2) • b))
    linarith [hM ((z : W) + √(1 - ‖z‖ ^ 2) • b), hM ((z : W) - √(1 - ‖z‖ ^ 2) • b)]
  have hpolar := integral_indicator_ball_eq H hHm hHb
  rw [hK] at hpolar
  have hS : 0 < sphereAreaDim (n - 1) := by
    rw [← hK, ← toSphere_univ_toReal_eq_sphereAreaDim]
    exact ENNReal.toReal_pos (Measure.measure_univ_ne_zero.2 (Measure.toSphere_ne_zero _))
      (measure_ne_top _ _)
  rw [integral_div, hpolar, ← sinPowInt_mul_sphereAreaDim hn]
  field_simp

end Sausage.Csikos
