module

public import SausageLean.GeodesicPolar

@[expose] public section

/-!
# Theorem FW — the few-walls growth floor

The exact-arity density floor on the nearest-point distribution `G_E` of a `γ`-separated code
of exactly `m` points (FW is exact-arity, not "at least `m`"). Every DP row that
uses it depends on it, and it is what carries the rows at large `d`.

The statement:

> **Theorem FW.** *(i) `G` is absolutely continuous on `[0, π]` with*
> `G′(x) = σ′_cap(x) · Σ_j Ω_j(x)`, `Ω_j(x) := s{w ∈ S_j : q_j(w, x) ∈ V_j}`,
> *and each `Ω_j` is non-increasing. (ii) For `x ∈ (0, π/2)`:*
> `Ω_j(x) ≥ 1 − Σ_{k ≠ j : γ_jk < 2x} s_cap( arccos( tan(γ_jk/2) / tan x ) )`.
> *(iii) Hence, with `α(x) := arccos(tan(γ/2)/tan x)` for `x ∈ (γ/2, π/2)`:*
> `G′(x) ≥ w_FW(x) := m σ′_cap(x) · [ 1 − (m − 1)·s_cap(α(x)) ]₊` *on `(γ/2, π/2)`, and
> `G′(x) = m σ′_cap(x)` on `[0, γ/2]`.*

Here `σ′_cap(x) = sin^{d−2}x / ∫_0^π sin^{d−2}` is the cap density on `S^{d−1}`, `S_j` is the
unit sphere of `η_j^⊥` (`≅ S^{d−2}`) with its normalised measure `s`, `q_j(w, x) = cos x·η_j +
sin x·w`, `V_j` the spherical Voronoi region of `η_j`, and **`s_cap` is the cap measure on
`S^{d−2}`, i.e. `capMeasure (d − 1)`**, one dimension below `σ_cap`.

Formalization choices: (i) is stated in its integrated form (`G(b) − G(a) = ∫_a^b σ′_cap Σ_j Ω_j`), which
is what "absolutely continuous with density" means and what the DP consumes; (iii) is stated as
the pointwise floor `G(x) ≥ m σ_cap(γ/2) + ∫_{γ/2}^x w_FW` the DP applies (its pointwise
form), together with (EX) `G(x) = m σ_cap(x)` on `[0, γ/2]`.
-/

open MeasureTheory Metric Set InnerProductGeometry
open scoped RealInnerProductSpace Real

noncomputable section

namespace Sausage

/-- The spherical Voronoi region `V_η = {u : ∠(u, η) ≤ ∠(u, η′) ∀ η′ ∈ E}` of a code point. -/
def sphVoronoi {d : ℕ} (Ecode : Finset (E d)) (η : E d) : Set (E d) :=
  {u | ∀ η' ∈ Ecode, angle u η ≤ angle u η'}

/-- `Ω_η(x) = s{w ∈ S_η : q_η(w, x) ∈ V_η}`, the fraction of the sphere of radius `x` about `η`
that still lies in `η`'s Voronoi region (`s` the normalised measure on the unit sphere of
`η^⊥`). -/
def Omega {d : ℕ} (Ecode : Finset (E d)) (η : E d) (x : ℝ) : ℝ :=
  (omegaOf ((ℝ ∙ η)ᗮ)).real
    {w : sphere (0 : (ℝ ∙ η)ᗮ) 1 | geod η (w : E d) x ∈ sphVoronoi Ecode η}

/-- `σ′_cap(x) = sin^{d−2}x / ∫_0^π sin^{d−2}`, the cap density (so `∫_0^x σ′_cap = C_d(x)`). -/
def capDensity (d : ℕ) (x : ℝ) : ℝ :=
  Real.sin x ^ (d - 2) / ∫ t in (0 : ℝ)..π, Real.sin t ^ (d - 2)

/-- `w_FW(x) = m σ′_cap(x) [1 − (m − 1) s_cap(arccos(tan(γ/2)/tan x))]₊` with `s_cap` the cap
measure on `S^{d−2}` (`capMeasure (d − 1)`). -/
def wFW (d m : ℕ) (γ x : ℝ) : ℝ :=
  m * capDensity d x *
    max 0 (1 - ((m : ℝ) - 1) * capMeasure (d - 1) (Real.arccos (Real.tan (γ / 2) / Real.tan x)))

/-! ### The Voronoi regions on the sphere, their decomposition of `{α_E ≤ x}`, and `Ω_η` -/

section FWproof

variable {d : ℕ}

/-- For unit vectors, `∠(u, η) ≤ ∠(u, η′) ⟺ ⟨u, η′⟩ ≤ ⟨u, η⟩` (`arccos` is antitone and injective
on `[−1, 1]`). -/
theorem angle_le_angle_iff_inner {u η η' : E d} (hu : ‖u‖ = 1) (hη : ‖η‖ = 1) (hη' : ‖η'‖ = 1) :
    angle u η ≤ angle u η' ↔ ⟪u, η'⟫ ≤ ⟪u, η⟫ := by
  have hb : ∀ v : E d, ‖v‖ = 1 → ⟪u, v⟫ ∈ Icc (-1 : ℝ) 1 := fun v hv => by
    have h := abs_real_inner_le_norm u v
    rw [hu, hv, one_mul] at h
    exact ⟨neg_le_of_abs_le h, le_of_abs_le h⟩
  rw [angle, angle, hu, hη, hη', one_mul, div_one, div_one]
  exact Real.strictAntiOn_arccos.le_iff_ge (hb η hη) (hb η' hη')

/-- The Voronoi region of `η` on unit vectors, in inner-product form. -/
theorem mem_sphVoronoi_iff {Ecode : Finset (E d)} (hE : ∀ η ∈ Ecode, ‖η‖ = 1) {η : E d}
    (hη : ‖η‖ = 1) {u : E d} (hu : ‖u‖ = 1) :
    u ∈ sphVoronoi Ecode η ↔ ∀ η' ∈ Ecode, ⟪u, η'⟫ ≤ ⟪u, η⟫ :=
  ⟨fun h η' hη' => (angle_le_angle_iff_inner hu hη (hE η' hη')).1 (h η' hη'),
    fun h η' hη' => (angle_le_angle_iff_inner hu hη (hE η' hη')).2 (h η' hη')⟩

/-- The Voronoi region of `η` as a subset of the unit sphere. -/
def sphVoronoiS (Ecode : Finset (E d)) (η : E d) : Set (sphere (0 : E d) 1) :=
  {u | (u : E d) ∈ sphVoronoi Ecode η}

theorem measurableSet_sphVoronoiS {Ecode : Finset (E d)} (hE : ∀ η ∈ Ecode, ‖η‖ = 1) {η : E d}
    (hη : ‖η‖ = 1) : MeasurableSet (sphVoronoiS Ecode η) := by
  have h : sphVoronoiS Ecode η =
      ⋂ η' ∈ Ecode, {u : sphere (0 : E d) 1 | ⟪(u : E d), η'⟫ ≤ ⟪(u : E d), η⟫} := by
    ext u
    simp only [mem_iInter]
    exact mem_sphVoronoi_iff hE hη (norm_eq_of_mem_sphere u)
  rw [h]
  exact Finset.measurableSet_biInter Ecode fun η' _ =>
    (isClosed_le (continuous_subtype_val.inner continuous_const)
      (continuous_subtype_val.inner continuous_const)).measurableSet

/-- `Ω_η(x)` is the `s`-measure of the `x`-section of `V_η` in the geodesic chart about `η`. -/
theorem Omega_eq_section (Ecode : Finset (E d)) {η : E d} (hη : ‖η‖ = 1) (x : ℝ) :
    Omega Ecode η x =
      (omegaOf (ℝ ∙ η)ᗮ).real {w | geodPolar η hη (w, x) ∈ sphVoronoiS Ecode η} := rfl

theorem measurable_Omega {Ecode : Finset (E d)} (hE : ∀ η ∈ Ecode, ‖η‖ = 1) {η : E d}
    (hη : ‖η‖ = 1) : Measurable (Omega Ecode η) := by
  rw [show Omega Ecode η = fun x =>
      (omegaOf (ℝ ∙ η)ᗮ).real {w | geodPolar η hη (w, x) ∈ sphVoronoiS Ecode η} from rfl]
  exact measurable_section_geodPolar hη (measurableSet_sphVoronoiS hE hη)

theorem Omega_nonneg (Ecode : Finset (E d)) (η : E d) (x : ℝ) : 0 ≤ Omega Ecode η x :=
  measureReal_nonneg

/-- `s(S) ≤ 1` with no nontriviality hypothesis (the sphere of the zero space is empty). -/
private lemma aux_fw_omegaOf_univ_le {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] : omegaOf V univ ≤ 1 := by
  unfold omegaOf
  rw [Measure.smul_apply, smul_eq_mul]
  by_cases h : (volume : Measure V).toSphere univ = 0
  · rw [h, mul_zero]; exact zero_le_one
  · exact (ENNReal.inv_mul_cancel h (measure_ne_top _ _)).le

private lemma aux_fw_real_le_one {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (s : Set (sphere (0 : V) 1)) :
    (omegaOf V).real s ≤ 1 := by
  refine (measureReal_mono (subset_univ _)).trans ?_
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by rw [ENNReal.ofReal_one]; exact aux_fw_omegaOf_univ_le)

private lemma aux_fw_abs_mul_sin_pow_le {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (s : Set (sphere (0 : V) 1))
    (r : ℝ) {k : ℕ} : |(omegaOf V).real s * Real.sin r ^ k| ≤ 1 := by
  rw [abs_mul, abs_pow, abs_of_nonneg measureReal_nonneg]
  calc (omegaOf V).real s * |Real.sin r| ^ k ≤ 1 * 1 :=
        mul_le_mul (aux_fw_real_le_one s) (pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one r))
          (by positivity) zero_le_one
    _ = 1 := one_mul 1

/-- A bounded measurable function is interval integrable on every interval. -/
private lemma aux_fw_intervalIntegrable {f : ℝ → ℝ} (hf : Measurable f) {M : ℝ}
    (hM : ∀ x, |f x| ≤ M) (a b : ℝ) : IntervalIntegrable f volume a b :=
  (intervalIntegrable_const (c := M)).mono_fun hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by
      simp only [Real.norm_eq_abs]; exact (hM x).trans (le_abs_self M))

private lemma aux_fw_angle_geod {η : E d} (hη : ‖η‖ = 1) (w : sphere (0 : (ℝ ∙ η)ᗮ) 1) {r : ℝ}
    (h0 : 0 ≤ r) (hπ : r ≤ π) : angle (geod η (w : E d) r) η = r :=
  angle_geod_left hη (by rw [Submodule.norm_coe]; exact norm_eq_of_mem_sphere w)
    (inner_orthogonal_singleton (w : (ℝ ∙ η)ᗮ)) h0 hπ

theorem Omega_le_one (Ecode : Finset (E d)) {η : E d} (hη : ‖η‖ = 1) (x : ℝ) :
    Omega Ecode η x ≤ 1 := by
  unfold Omega
  exact aux_fw_real_le_one _

/-- The sublevel set `{α_E ≤ x}` is the union over the code of `V_η ∩ Cap(η, x)` (exactly: the
nearest point of a nonempty code is attained). -/
theorem sublevel_alphaE_eq_biUnion_voronoi_cap {Ecode : Finset (E d)} (hne : Ecode.Nonempty)
    (x : ℝ) : {u : sphere (0 : E d) 1 | alphaE Ecode (u : E d) ≤ x} =
      ⋃ η ∈ Ecode, (sphVoronoiS Ecode η ∩ cap η x) := by
  ext u
  simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, exists_prop]
  constructor
  · intro h
    obtain ⟨η, hη, heq⟩ := Finset.exists_mem_eq_inf' hne (fun η => angle (u : E d) η)
    have hα : alphaE Ecode (u : E d) = angle (u : E d) η := by
      simp only [alphaE, hne, dite_true]; exact heq
    refine ⟨η, hη, ?_, ?_⟩
    · show ∀ η' ∈ Ecode, angle (u : E d) η ≤ angle (u : E d) η'
      intro η' hη'
      rw [← heq]
      exact Finset.inf'_le _ hη'
    · show angle (u : E d) η ≤ x
      rw [← hα]; exact h
  · rintro ⟨η, hη, -, hc⟩
    simp only [alphaE, hne, dite_true]
    exact (Finset.inf'_le _ hη).trans hc

/-- Two distinct Voronoi regions meet in the great subsphere `{⟨u, η − η′⟩ = 0}`, which is
`ω`-null. -/
theorem omega_sphVoronoiS_inter_null {Ecode : Finset (E d)} (hE : ∀ η ∈ Ecode, ‖η‖ = 1)
    {η η' : E d} (hη : η ∈ Ecode) (hη' : η' ∈ Ecode) (hne : η ≠ η') :
    omega d (sphVoronoiS Ecode η ∩ sphVoronoiS Ecode η') = 0 := by
  refine measure_mono_null ?_ (omega_hyperplane_null (sub_ne_zero.2 hne))
  rintro u ⟨h1, h2⟩
  have hu := norm_eq_of_mem_sphere u
  have a := (mem_sphVoronoi_iff hE (hE η hη) hu).1 h1 η' hη'
  have b := (mem_sphVoronoi_iff hE (hE η' hη') hu).1 h2 η hη
  show ⟪(u : E d), η - η'⟫ = 0
  rw [inner_sub_right]; linarith

/-- `G_E(x) = Σ_η ω(V_η ∩ Cap(η, x))`. -/
theorem G_eq_sum_voronoi_cap (hd : 1 ≤ d) {Ecode : Finset (E d)} (hne : Ecode.Nonempty)
    (hE : ∀ η ∈ Ecode, ‖η‖ = 1) (x : ℝ) :
    G Ecode x = ∑ η ∈ Ecode, (omega d).real (sphVoronoiS Ecode η ∩ cap η x) := by
  rw [G, sublevel_alphaE_eq_biUnion_voronoi_cap hne x]
  refine measureReal_biUnion_finset₀ ?_ ?_
  · intro η hη η' hη' hne'
    exact measure_mono_null (inter_subset_inter inter_subset_left inter_subset_left)
      (omega_sphVoronoiS_inter_null hE hη hη' hne')
  · intro η hη
    exact ((measurableSet_sphVoronoiS hE (hE η hη)).inter
      (isClosed_cap η x).measurableSet).nullMeasurableSet

/-- **Fubini in the geodesic chart about `η`**:
`ω(V_η ∩ Cap(η, x)) = ∫_0^x σ′_cap(r) Ω_η(r) dr` for `x ∈ [0, π]`. -/
theorem measureReal_voronoi_cap_eq_integral (hd : 2 ≤ d) {Ecode : Finset (E d)}
    (hE : ∀ η ∈ Ecode, ‖η‖ = 1) {η : E d} (hη : ‖η‖ = 1) {x : ℝ} (hx0 : 0 ≤ x) (hxπ : x ≤ π) :
    (omega d).real (sphVoronoiS Ecode η ∩ cap η x) =
      ∫ r in (0 : ℝ)..x, capDensity d r * Omega Ecode η r := by
  have hA : MeasurableSet (sphVoronoiS Ecode η ∩ cap η x) :=
    (measurableSet_sphVoronoiS hE hη).inter (isClosed_cap η x).measurableSet
  rw [measureReal_geodPolar hd hη hA]
  set f : ℝ → ℝ := fun r => (omegaOf (ℝ ∙ η)ᗮ).real
    {w | geodPolar η hη (w, r) ∈ sphVoronoiS Ecode η ∩ cap η x} * Real.sin r ^ (d - 2) with hf
  have hfm : Measurable f :=
    (measurable_section_geodPolar hη hA).mul (Real.continuous_sin.pow _).measurable
  have hii : ∀ a b, IntervalIntegrable f volume a b :=
    aux_fw_intervalIntegrable hfm fun r => aux_fw_abs_mul_sin_pow_le _ r
  rw [← intervalIntegral.integral_add_adjacent_intervals (hii 0 x) (hii x π)]
  have h2 : ∫ r in x..π, f r = 0 := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ => 0) ?_, intervalIntegral.integral_zero]
    refine Filter.Eventually.of_forall fun r hr => ?_
    rw [uIoc_of_le hxπ] at hr
    have he : {w | geodPolar η hη (w, r) ∈ sphVoronoiS Ecode η ∩ cap η x} = ∅ := by
      ext w
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, mem_inter_iff, not_and]
      intro _ hc
      have hc' : angle (geod η (w : E d) r) η ≤ x := hc
      rw [aux_fw_angle_geod hη w (by linarith [hr.1]) hr.2] at hc'
      exact not_le.2 hr.1 hc'
    simp only [hf, he, measureReal_empty, zero_mul]
  rw [h2, add_zero, ← intervalIntegral.integral_div]
  refine intervalIntegral.integral_congr fun r hr => ?_
  rw [uIcc_of_le hx0] at hr
  have he : {w | geodPolar η hη (w, r) ∈ sphVoronoiS Ecode η ∩ cap η x} =
      {w | geodPolar η hη (w, r) ∈ sphVoronoiS Ecode η} := by
    ext w
    simp only [mem_ofPred_eq, mem_inter_iff, and_iff_left_iff_imp]
    intro _
    show angle (geod η (w : E d) r) η ≤ x
    rw [aux_fw_angle_geod hη w hr.1 (hr.2.trans hxπ)]; exact hr.2
  simp only [hf, he, capDensity]
  rw [Omega_eq_section Ecode hη]
  ring

/-- The pointwise step of `Omega_antitoneOn`: along the geodesic `t ↦ cos t·η + sin t·w`, if the
point at time `r` is at least as close to `η` as to `η′`, so is the point at every `r′ ≤ r`. -/
private lemma aux_fw_antitone_step {η η' w : E d} (hη : ‖η‖ = 1) (hη' : ‖η'‖ = 1)
    (hw : ⟪η, w⟫ = 0) {r r' : ℝ} (hr'0 : 0 ≤ r') (hrπ : r ≤ π) (hle : r' ≤ r)
    (h : ⟪geod η w r, η'⟫ ≤ ⟪geod η w r, η⟫) : ⟪geod η w r', η'⟫ ≤ ⟪geod η w r', η⟫ := by
  have hf : ∀ t, ⟪geod η w t, η⟫ - ⟪geod η w t, η'⟫ =
      (1 - ⟪η, η'⟫) * Real.cos t - ⟪w, η'⟫ * Real.sin t := by
    intro t
    rw [inner_geod_left hη hw]
    simp only [geod, inner_add_left, real_inner_smul_left]
    ring
  have hA : 0 ≤ 1 - ⟪η, η'⟫ := by
    have h1 := real_inner_le_norm η η'
    rw [hη, hη', one_mul] at h1
    linarith
  rw [← sub_nonneg] at h ⊢
  rw [hf] at h
  rw [hf]
  have hid : ((1 - ⟪η, η'⟫) * Real.cos r' - ⟪w, η'⟫ * Real.sin r') * Real.sin r =
      ((1 - ⟪η, η'⟫) * Real.cos r - ⟪w, η'⟫ * Real.sin r) * Real.sin r' +
        (1 - ⟪η, η'⟫) * Real.sin (r - r') := by
    rw [Real.sin_sub]; ring
  have hsr' : 0 ≤ Real.sin r' := Real.sin_nonneg_of_nonneg_of_le_pi hr'0 (hle.trans hrπ)
  have hsd : 0 ≤ Real.sin (r - r') :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hsr : 0 ≤ Real.sin r := Real.sin_nonneg_of_nonneg_of_le_pi (hr'0.trans hle) hrπ
  rcases hsr.lt_or_eq with hpos | hzero
  · have hprod : 0 ≤ ((1 - ⟪η, η'⟫) * Real.cos r' - ⟪w, η'⟫ * Real.sin r') * Real.sin r := by
      rw [hid]; exact add_nonneg (mul_nonneg h hsr') (mul_nonneg hA hsd)
    by_contra hneg
    push Not at hneg
    linarith [mul_neg_of_neg_of_pos hneg hpos]
  · rcases hrπ.lt_or_eq with hlt | heq
    · have hr0 : r = 0 :=
        (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [Real.pi_pos]) hlt).1 hzero.symm
      have hr'0' : r' = 0 := le_antisymm (hle.trans hr0.le) hr'0
      rw [hr'0', Real.cos_zero, Real.sin_zero]; linarith
    · rw [heq, Real.cos_pi, Real.sin_pi] at h
      have h1 : ⟪η, η'⟫ = 1 := by linarith
      have hee : η = η' := (inner_eq_one_iff_of_norm_eq_one hη hη').1 h1
      subst hee
      rw [real_inner_comm η w, hw, h1]
      simp

/-- `Ω_η` is non-increasing on `[0, π]` (along `t ↦ cos t·η + sin t·w` the
function `t ↦ ⟨·, η − η′⟩ = A cos t − B sin t` with `A = 1 − ⟨η, η′⟩ ≥ 0` satisfies
`f(r′) sin r = f(r) sin r′ + A sin(r − r′)`, so `f(r) ≥ 0`, `r′ ≤ r ≤ π` force `f(r′) ≥ 0`). -/
theorem Omega_antitoneOn {Ecode : Finset (E d)} (hE : ∀ η ∈ Ecode, ‖η‖ = 1) {η : E d}
    (hη : η ∈ Ecode) : AntitoneOn (Omega Ecode η) (Icc 0 π) := by
  intro r' hr' r hr hle
  have hη1 := hE η hη
  unfold Omega
  refine measureReal_mono fun w hw => ?_
  have hwη : ⟪η, (w : E d)⟫ = 0 := inner_orthogonal_singleton _
  rw [mem_ofPred_eq, mem_sphVoronoi_iff hE hη1 (norm_geod_of_mem_sphere hη1 w r)] at hw
  rw [mem_ofPred_eq, mem_sphVoronoi_iff hE hη1 (norm_geod_of_mem_sphere hη1 w r')]
  intro η' hη'
  exact aux_fw_antitone_step hη1 (hE η' hη') hwη hr'.1 hr.2 hle (hw η' hη')

/-- The unit vector `w_{ηη′} ∈ S_η` with `η′ = cos γ · η + sin γ · w_{ηη′}`, `γ = ∠(η, η′) ∈ (0, π)`. -/
theorem exists_mem_orthogonal_of_angle {η η' : E d} (hη : ‖η‖ = 1) (hη' : ‖η'‖ = 1)
    (h0 : 0 < angle η η') (hπ : angle η η' < π) :
    ∃ w' : (ℝ ∙ η)ᗮ, ‖w'‖ = 1 ∧ η' = geod η (w' : E d) (angle η η') := by
  set γ := angle η η' with hγ
  have hc : ⟪η, η'⟫ = Real.cos γ := by rw [hγ, cos_angle, hη, hη', one_mul, div_one]
  have hs : 0 < Real.sin γ := Real.sin_pos_of_pos_of_lt_pi h0 hπ
  set v : E d := η' - Real.cos γ • η with hv
  have hvη : ⟪η, v⟫ = 0 := by
    rw [hv, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hη, hc]; ring
  have hvn : ‖v‖ = Real.sin γ := by
    have h2 : ‖v‖ ^ 2 = Real.sin γ ^ 2 := by
      rw [hv, norm_sub_sq_real, real_inner_smul_right, norm_smul, hη, hη', real_inner_comm η η',
        hc, Real.norm_eq_abs, mul_one, sq_abs]
      nlinarith [Real.sin_sq_add_cos_sq γ]
    exact (pow_left_inj₀ (norm_nonneg _) hs.le two_ne_zero).1 h2
  have hmem : (Real.sin γ)⁻¹ • v ∈ (ℝ ∙ η)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_smul_right, hvη, mul_zero]
  refine ⟨⟨_, hmem⟩, ?_, ?_⟩
  · rw [← Submodule.norm_coe]
    show ‖(Real.sin γ)⁻¹ • v‖ = 1
    rw [norm_smul, hvn, Real.norm_eq_abs, abs_inv, abs_of_pos hs, inv_mul_cancel₀ hs.ne']
  · show η' = Real.cos γ • η + Real.sin γ • ((Real.sin γ)⁻¹ • v)
    rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul, hv]
    abel

/-- The half-angle formula `tan(γ/2) = (1 − cos γ)/sin γ` on `(0, π)`. -/
private lemma aux_fw_tan_half {γ : ℝ} (h0 : 0 < γ) (hπ : γ < π) :
    Real.tan (γ / 2) = (1 - Real.cos γ) / Real.sin γ := by
  have hs : 0 < Real.sin (γ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hc : 0 < Real.cos (γ / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  set h := γ / 2 with hh
  have e : γ = 2 * h := by rw [hh]; ring
  rw [e, Real.sin_two_mul, Real.cos_two_mul, Real.tan_eq_sin_div_cos,
    div_eq_div_iff hc.ne' (by positivity)]
  linear_combination (2 * Real.cos h) * Real.sin_sq_add_cos_sq h

/-- `removed_set_eq` with both sides as subsets of the unit sphere `S_η` (the shape every
consumer needs): `{w ∈ S_η : ⟨q_η(w, x), η′⟩ > ⟨q_η(w, x), η⟩} = {w ∈ S_η : ⟨w, w′⟩ >
tan(γ/2)/tan x}`. -/
private lemma aux_fw_removed_set_eq {η η' : E d} (hη : ‖η‖ = 1) {w' : (ℝ ∙ η)ᗮ}
    (hdec : η' = geod η (w' : E d) (angle η η')) (h0 : 0 < angle η η')
    (hπ : angle η η' < π) {x : ℝ} (hx : 0 < x) (hx' : x < π / 2) :
    {w : sphere (0 : (ℝ ∙ η)ᗮ) 1 | ⟪geod η (w : E d) x, η⟫ < ⟪geod η (w : E d) x, η'⟫} =
      {w : sphere (0 : (ℝ ∙ η)ᗮ) 1 |
        Real.tan (angle η η' / 2) / Real.tan x < ⟪(w : (ℝ ∙ η)ᗮ), w'⟫} := by
  set γ := angle η η' with hγ
  have hsγ : 0 < Real.sin γ := Real.sin_pos_of_pos_of_lt_pi h0 hπ
  have hsx : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx (by linarith [Real.pi_pos])
  have hcx : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith, hx'⟩
  have hw'η : ⟪η, (w' : E d)⟫ = 0 := inner_orthogonal_singleton _
  ext w
  simp only [mem_ofPred_eq]
  have hwη : ⟪η, ((w : (ℝ ∙ η)ᗮ) : E d)⟫ = 0 := inner_orthogonal_singleton _
  have h1 : ⟪geod η (w : E d) x, η⟫ = Real.cos x := inner_geod_left hη hwη x
  have h2 : ⟪geod η (w : E d) x, η'⟫ = Real.cos x * Real.cos γ +
      Real.sin x * Real.sin γ * ⟪(w : (ℝ ∙ η)ᗮ), w'⟫ := by
    conv_lhs => rw [hdec]
    rw [Submodule.coe_inner]
    simp only [geod, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hη, hw'η, real_inner_comm η
        ((w : (ℝ ∙ η)ᗮ) : E d), hwη]
    ring
  rw [h1, h2, aux_fw_tan_half h0 hπ, Real.tan_eq_sin_div_cos x]
  have key : (1 - Real.cos γ) / Real.sin γ / (Real.sin x / Real.cos x) =
      (1 - Real.cos γ) * Real.cos x / (Real.sin γ * Real.sin x) := by
    field_simp
  rw [key, div_lt_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

/-- **The removed set is a cap** (an equality of sets): for `x ∈ (0, π/2)` and
`η′ ≠ η` with `γ = ∠(η, η′) < π`, `{w : ⟨q_η(w, x), η′⟩ > ⟨q_η(w, x), η⟩} = {w : ⟨w, w′⟩ >
tan(γ/2)/tan x}`, the open cap of `S_η` about `w′` of radius `arccos(tan(γ/2)/tan x)` (empty
when `γ ≥ 2x`). -/
theorem removed_set_eq {η η' : E d} (hη : ‖η‖ = 1) (hη' : ‖η'‖ = 1) {w' : (ℝ ∙ η)ᗮ}
    (hw' : ‖w'‖ = 1) (hdec : η' = geod η (w' : E d) (angle η η')) (h0 : 0 < angle η η')
    (hπ : angle η η' < π) {x : ℝ} (hx : 0 < x) (hx' : x < π / 2) :
    {w : sphere (0 : (ℝ ∙ η)ᗮ) 1 | ⟪geod η (w : E d) x, η⟫ < ⟪geod η (w : E d) x, η'⟫} =
      {w : sphere (0 : (ℝ ∙ η)ᗮ) 1 |
        Real.tan (angle η η' / 2) / Real.tan x < ⟪(w : (ℝ ∙ η)ᗮ), w'⟫} :=
  -- The sphere binder on the right-hand side is needed: without it this is an
  -- equation of subsets of `η^⊥`, false
  -- (`aux_fw_removed_set_eq_counterexample`); `hη'`, `hw'` are unused.
  aux_fw_removed_set_eq hη hdec h0 hπ hx hx'

/-- REFUTATION of `removed_set_eq` as elaborated: in `d = 2`, `η = e₀`, `η′ = w′ = e₁`, `x = 1`,
the vector `(|c| + 2) • w′` (`c = tan(γ/2)/tan x`) has `⟨·, w′⟩ = |c| + 2 > c` and norm `≠ 1`, so it
lies in the right-hand side (a subset of all of `η^⊥`) and not in the image of the left-hand side
(a subset of the unit sphere). -/
lemma aux_fw_removed_set_eq_counterexample :
    ¬ (∀ (d : ℕ) (η η' : E d), ‖η‖ = 1 → ‖η'‖ = 1 → ∀ w' : (ℝ ∙ η)ᗮ, ‖w'‖ = 1 →
      η' = geod η (w' : E d) (angle η η') → 0 < angle η η' → angle η η' < π →
      ∀ x : ℝ, 0 < x → x < π / 2 →
      {w : sphere (0 : (ℝ ∙ η)ᗮ) 1 | ⟪geod η (w : E d) x, η⟫ < ⟪geod η (w : E d) x, η'⟫} =
        {w | Real.tan (angle η η' / 2) / Real.tan x < ⟪(w : (ℝ ∙ η)ᗮ), w'⟫}) := by
  intro h
  set e0 : E 2 := EuclideanSpace.single 0 1
  set e1 : E 2 := EuclideanSpace.single 1 1
  have he0 : ‖e0‖ = 1 := by simp [e0]
  have he1 : ‖e1‖ = 1 := by simp [e1]
  have h01 : ⟪e0, e1⟫ = 0 := by
    simp [e0, e1, EuclideanSpace.inner_single_left]
  have hang : angle e0 e1 = π / 2 := (inner_eq_zero_iff_angle_eq_pi_div_two e0 e1).1 h01
  have hmem : e1 ∈ (ℝ ∙ e0)ᗮ := Submodule.mem_orthogonal_singleton_iff_inner_right.2 h01
  set w' : (ℝ ∙ e0)ᗮ := ⟨e1, hmem⟩ with hw'def
  have hw' : ‖w'‖ = 1 := he1
  have hdec : e1 = geod e0 (w' : E 2) (angle e0 e1) := by
    rw [hang]; simp [geod, w']
  have hpi : (1 : ℝ) < π / 2 := by linarith [Real.pi_gt_three]
  have hEq := h 2 e0 e1 he0 he1 w' hw' hdec (by rw [hang]; positivity)
    (by rw [hang]; linarith [Real.pi_pos]) 1 one_pos hpi
  set c := Real.tan (angle e0 e1 / 2) / Real.tan 1 with hc
  have hin : (|c| + 2) • w' ∈ {w : (ℝ ∙ e0)ᗮ | c < ⟪w, w'⟫} := by
    show c < ⟪(|c| + 2) • w', w'⟫
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hw']
    linarith [le_abs_self c]
  rw [← hEq] at hin
  obtain ⟨u, -, hu⟩ := hin
  have hn := norm_eq_of_mem_sphere u
  rw [hu, norm_smul, hw', Real.norm_eq_abs, mul_one, abs_of_pos (by positivity)] at hn
  linarith [abs_nonneg c]

open scoped Pointwise in
/-- Transport of `omegaOf` along a linear isometry equivalence between two (possibly
different) spaces: the sphere map `u ↦ f u` pulls `omegaOf W` back to `omegaOf V` (the proof of
`omega_map_linearIsometryEquiv`, with the normalising constants matched by the image of `univ`). -/
private lemma aux_fw_omegaOf_preimage {V W : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W]
    [BorelSpace W] (f : V ≃ₗᵢ[ℝ] W) {s : Set (sphere (0 : W) 1)} (hs : MeasurableSet s) :
    omegaOf V ((fun u : sphere (0 : V) 1 => (⟨f u, by simp⟩ : sphere (0 : W) 1)) ⁻¹' s) =
      omegaOf W s := by
  set F : sphere (0 : V) 1 → sphere (0 : W) 1 := fun u => ⟨f u, by simp⟩ with hFdef
  have hF : Measurable F :=
    ((f.continuous.comp continuous_subtype_val).subtype_mk _).measurable
  have hset : ∀ s : Set (sphere (0 : W) 1),
      Ioo (0 : ℝ) 1 • ((Subtype.val : sphere (0 : V) 1 → V) '' (F ⁻¹' s))
        = f ⁻¹' (Ioo (0 : ℝ) 1 • ((Subtype.val : sphere (0 : W) 1 → W) '' s)) := by
    intro s
    ext x
    simp only [Set.mem_preimage, Set.mem_smul, Set.mem_image]
    constructor
    · rintro ⟨r, hr, _, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨r, hr, _, ⟨_, hu, rfl⟩, by simp [hFdef]⟩
    · rintro ⟨r, hr, _, ⟨w, hw, rfl⟩, hx⟩
      refine ⟨r, hr, _, ⟨⟨f.symm w, by simp⟩, ?_, rfl⟩, ?_⟩
      · convert hw using 1
        ext
        simp [hFdef]
      · apply f.injective
        rw [map_smul, f.apply_symm_apply, hx]
  have hdim : Module.finrank ℝ V = Module.finrank ℝ W := f.toLinearEquiv.finrank_eq
  have htoS : ∀ s : Set (sphere (0 : W) 1), MeasurableSet s →
      (volume : Measure V).toSphere (F ⁻¹' s) = (volume : Measure W).toSphere s := by
    intro s hs
    rw [Measure.toSphere_apply' _ (hF hs), Measure.toSphere_apply' _ hs, hset s,
      f.measurePreserving.measure_preimage_emb f.toHomeomorph.measurableEmbedding, hdim]
  have huniv := htoS univ MeasurableSet.univ
  rw [preimage_univ] at huniv
  unfold omegaOf
  rw [Measure.smul_apply, Measure.smul_apply, huniv, htoS s hs]

/-- **Transport of `omegaOf` along a linear isometry equivalence** `f : V ≃ₗᵢ W` (the map it
induces on unit spheres is measure preserving from `omegaOf V` to `omegaOf W`). -/
theorem omegaOf_preimage_linearIsometryEquiv {V W : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W]
    [BorelSpace W] (f : V ≃ₗᵢ[ℝ] W) {s : Set (sphere (0 : W) 1)} (hs : MeasurableSet s) :
    omegaOf V ((fun u : sphere (0 : V) 1 => (⟨f u, by simp⟩ : sphere (0 : W) 1)) ⁻¹' s) =
      omegaOf W s :=
  aux_fw_omegaOf_preimage f hs

/-- The `s`-measure of a (closed) cap of `S_η ≅ S^{d−2}` of radius `r ∈ [0, π]` is
`C_{d−1}(r)` (`omega_cap` transported along a linear isometry `η^⊥ ≃ E (d − 1)`; `d ≥ 3`). -/
theorem omegaOf_cap_orthogonal (hd : 3 ≤ d) {η : E d} (hη : ‖η‖ = 1) {w' : (ℝ ∙ η)ᗮ}
    (hw' : ‖w'‖ = 1) {r : ℝ} (hr0 : 0 ≤ r) (hrπ : r ≤ π) :
    (omegaOf (ℝ ∙ η)ᗮ).real {w : sphere (0 : (ℝ ∙ η)ᗮ) 1 | angle (w : (ℝ ∙ η)ᗮ) w' ≤ r} =
      capMeasure (d - 1) r := by
  have hη0 : η ≠ 0 := by rintro rfl; simp at hη
  have hfr : Module.finrank ℝ (ℝ ∙ η)ᗮ = d - 1 := by
    have : Fact (Module.finrank ℝ (E d) = (d - 1) + 1) :=
      ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
    exact Submodule.finrank_orthogonal_span_singleton hη0
  set f : (ℝ ∙ η)ᗮ ≃ₗᵢ[ℝ] E (d - 1) :=
    ((stdOrthonormalBasis ℝ (ℝ ∙ η)ᗮ).reindex (finCongr hfr)).repr with hf
  have hfw' : ‖f w'‖ = 1 := by rw [LinearIsometryEquiv.norm_map, hw']
  have hset : {w : sphere (0 : (ℝ ∙ η)ᗮ) 1 | angle (w : (ℝ ∙ η)ᗮ) w' ≤ r} =
      (fun u : sphere (0 : (ℝ ∙ η)ᗮ) 1 => (⟨f u, by simp⟩ : sphere (0 : E (d - 1)) 1)) ⁻¹'
        cap (f w') r := by
    ext u
    have hang := f.toLinearIsometry.angle_map (u : (ℝ ∙ η)ᗮ) w'
    show angle (u : (ℝ ∙ η)ᗮ) w' ≤ r ↔ angle (f (u : (ℝ ∙ η)ᗮ)) (f w') ≤ r
    rw [show angle (f (u : (ℝ ∙ η)ᗮ)) (f w') = angle (u : (ℝ ∙ η)ᗮ) w' from hang]
  rw [hset, measureReal_def, aux_fw_omegaOf_preimage f (isClosed_cap _ r).measurableSet,
    ← measureReal_def, ← omega_eq_omegaOf, omega_cap (by omega) hfw' hr0 hrπ]

/-- The `s`-measure of the removed set of one wall is at most `C_{d−1}(arccos(tan(γ/2)/tan x))`
when `γ < 2x`, and the set is empty when `γ ≥ 2x`. -/
theorem measureReal_removed_le (hd : 3 ≤ d) {η η' : E d} (hη : ‖η‖ = 1) (hη' : ‖η'‖ = 1)
    (hne : η ≠ η') {x : ℝ} (hx : 0 < x) (hx' : x < π / 2) :
    (omegaOf (ℝ ∙ η)ᗮ).real
        {w : sphere (0 : (ℝ ∙ η)ᗮ) 1 | ⟪geod η (w : E d) x, η⟫ < ⟪geod η (w : E d) x, η'⟫} ≤
      if angle η η' < 2 * x then
        capMeasure (d - 1) (Real.arccos (Real.tan (angle η η' / 2) / Real.tan x)) else 0 := by
  have hcap0 : ∀ t, 0 ≤ capMeasure (d - 1) (Real.arccos t) := fun t => by
    rw [← capMeasure_zero (d - 1)]
    exact capMeasure_mono (by omega) ⟨le_rfl, Real.pi_pos.le⟩
      ⟨Real.arccos_nonneg t, Real.arccos_le_pi t⟩ (Real.arccos_nonneg t)
  have hcx : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith, hx'⟩
  have h0 : 0 < angle η η' := by
    rcases (angle_nonneg η η').lt_or_eq with h | h
    · exact h
    · exfalso
      apply hne
      have hc := cos_angle η η'
      rw [← h, Real.cos_zero, hη, hη', one_mul, div_one] at hc
      exact (inner_eq_one_iff_of_norm_eq_one hη hη').1 hc.symm
  rcases (angle_le_pi η η').lt_or_eq with hπ | hπ
  · obtain ⟨w', hw', hdec⟩ := exists_mem_orthogonal_of_angle hη hη' h0 hπ
    rw [aux_fw_removed_set_eq hη hdec h0 hπ hx hx']
    have htx : 0 < Real.tan x := Real.tan_pos_of_pos_of_lt_pi_div_two hx hx'
    split_ifs with h2x
    · calc _ ≤ (omegaOf (ℝ ∙ η)ᗮ).real {w : sphere (0 : (ℝ ∙ η)ᗮ) 1 | angle (w : (ℝ ∙ η)ᗮ) w' ≤
              Real.arccos (Real.tan (angle η η' / 2) / Real.tan x)} := by
            refine measureReal_mono fun w hw => ?_
            show angle (w : (ℝ ∙ η)ᗮ) w' ≤ Real.arccos (Real.tan (angle η η' / 2) / Real.tan x)
            rw [angle, norm_eq_of_mem_sphere w, hw', one_mul, div_one]
            exact Real.arccos_le_arccos (le_of_lt hw)
        _ = _ := omegaOf_cap_orthogonal hd hη hw' (Real.arccos_nonneg _) (Real.arccos_le_pi _)
    · have hc1 : 1 ≤ Real.tan (angle η η' / 2) / Real.tan x := by
        rw [le_div_iff₀ htx, one_mul]
        exact Real.strictMonoOn_tan.monotoneOn ⟨by linarith, by linarith⟩
          ⟨by linarith [Real.pi_pos], by linarith⟩ (by linarith)
      have he : {w : sphere (0 : (ℝ ∙ η)ᗮ) 1 |
          Real.tan (angle η η' / 2) / Real.tan x < ⟪(w : (ℝ ∙ η)ᗮ), w'⟫} = ∅ := by
        ext w
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
        have h1 := real_inner_le_norm (w : (ℝ ∙ η)ᗮ) w'
        rw [norm_eq_of_mem_sphere w, hw', one_mul] at h1
        linarith
      rw [he, measureReal_empty]
  · have hc := cos_angle η η'
    rw [hπ, Real.cos_pi, hη, hη', one_mul, div_one, real_inner_comm] at hc
    have hneg : η' = -η := (inner_eq_neg_one_iff_of_norm_eq_one hη' hη).1 hc.symm
    have he : {w : sphere (0 : (ℝ ∙ η)ᗮ) 1 |
        ⟪geod η (w : E d) x, η⟫ < ⟪geod η (w : E d) x, η'⟫} = ∅ := by
      ext w
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      rw [hneg, inner_neg_right, inner_geod_left hη (inner_orthogonal_singleton _)]
      linarith
    rw [he, measureReal_empty]
    split_ifs
    · exact hcap0 _
    · exact le_rfl

/-- (EX): for `x ≤ γ/2` the cap `Cap(η, x)` lies inside `V_η` (triangle inequality for angles). -/
theorem cap_subset_sphVoronoiS {Ecode : Finset (E d)} (hE : ∀ η ∈ Ecode, ‖η‖ = 1) {γ : ℝ}
    (hsep : ∀ η ∈ Ecode, ∀ η' ∈ Ecode, η ≠ η' → γ ≤ angle η η') {η : E d} (hη : η ∈ Ecode)
    {x : ℝ} (hx : x ≤ γ / 2) : cap η x ⊆ sphVoronoiS Ecode η := by
  intro u hu
  show ∀ η' ∈ Ecode, angle (u : E d) η ≤ angle (u : E d) η'
  intro η' hη'
  have hux : angle (u : E d) η ≤ x := hu
  by_cases h : η = η'
  · rw [h]
  · have h1 := hsep η hη η' hη' h
    have h2 := angle_le_angle_add_angle η (u : E d) η'
    rw [angle_comm η (u : E d)] at h2
    linarith

/-- `C_{d−1}` is monotone in the class step `γ_{ηη′} ≥ γ` of (iii): for `0 < γ ≤ γ′ < 2x < π`,
`C_{d−1}(arccos(tan(γ′/2)/tan x)) ≤ C_{d−1}(arccos(tan(γ/2)/tan x))`. -/
theorem capMeasure_arccos_tan_anti (hd : 3 ≤ d) {γ γ' x : ℝ} (hγ : 0 < γ) (hγγ' : γ ≤ γ')
    (hγ'x : γ' < 2 * x) (hx' : x < π / 2) :
    capMeasure (d - 1) (Real.arccos (Real.tan (γ' / 2) / Real.tan x)) ≤
      capMeasure (d - 1) (Real.arccos (Real.tan (γ / 2) / Real.tan x)) := by
  have hx : 0 < x := by linarith
  have htx : 0 < Real.tan x := Real.tan_pos_of_pos_of_lt_pi_div_two hx hx'
  have htan : Real.tan (γ / 2) ≤ Real.tan (γ' / 2) :=
    Real.strictMonoOn_tan.monotoneOn ⟨by linarith [Real.pi_pos], by linarith⟩
      ⟨by linarith [Real.pi_pos], by linarith⟩ (by linarith)
  exact capMeasure_mono (by omega) ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
    (Real.arccos_le_arccos (div_le_div_of_nonneg_right htan htx.le))

/-! #### Helpers for the theorems below -/

private lemma aux_fw_G_empty {x : ℝ} (hx : x < π) : G (∅ : Finset (E d)) x = 0 := by
  have h : {u : sphere (0 : E d) 1 | alphaE (∅ : Finset (E d)) (u : E d) ≤ x} = ∅ := by
    ext u
    simp only [alphaE, Finset.not_nonempty_empty, dite_false, mem_ofPred_eq,
      mem_empty_iff_false, iff_false, not_le]
    exact hx
  rw [G, h, measureReal_empty]

private lemma aux_fw_capMeasure_arccos_nonneg (hd : 3 ≤ d) (t : ℝ) :
    0 ≤ capMeasure (d - 1) (Real.arccos t) := by
  rw [← capMeasure_zero (d - 1)]
  exact capMeasure_mono (by omega) ⟨le_rfl, Real.pi_pos.le⟩
    ⟨Real.arccos_nonneg t, Real.arccos_le_pi t⟩ (Real.arccos_nonneg t)

private lemma aux_fw_capMeasure_arccos_le_one (hd : 3 ≤ d) (t : ℝ) :
    capMeasure (d - 1) (Real.arccos t) ≤ 1 := by
  rw [← capMeasure_pi (d := d - 1) (by omega)]
  exact capMeasure_mono (by omega) ⟨Real.arccos_nonneg t, Real.arccos_le_pi t⟩
    ⟨Real.pi_pos.le, le_rfl⟩ (Real.arccos_le_pi t)

private lemma aux_fw_abs_capDensity_le (r : ℝ) :
    |capDensity d r| ≤ 1 / ∫ t in (0 : ℝ)..π, Real.sin t ^ (d - 2) := by
  have hI := integral_sin_pow_pos d
  rw [capDensity, abs_div, abs_pow, abs_of_pos hI]
  exact div_le_div_of_nonneg_right (pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one r)) hI.le

private lemma aux_fw_capDensity_nonneg {r : ℝ} (h0 : 0 ≤ r) (hπ : r ≤ π) :
    0 ≤ capDensity d r :=
  div_nonneg (pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0 hπ) _)
    (integral_sin_pow_pos d).le

private lemma aux_fw_measurable_capDensity : Measurable (capDensity d) :=
  (Real.continuous_sin.pow _).measurable.div_const _

private lemma aux_fw_ii_capDensity_mul {g : ℝ → ℝ} (hg : Measurable g) {M : ℝ}
    (hM : ∀ r, |g r| ≤ M) (a b : ℝ) :
    IntervalIntegrable (fun r => capDensity d r * g r) volume a b := by
  have hI := integral_sin_pow_pos d
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  refine aux_fw_intervalIntegrable (aux_fw_measurable_capDensity.mul hg)
    (M := 1 / (∫ t in (0 : ℝ)..π, Real.sin t ^ (d - 2)) * M) (fun r => ?_) a b
  rw [Pi.mul_apply, abs_mul]
  exact mul_le_mul (aux_fw_abs_capDensity_le r) (hM r) (abs_nonneg _) (by positivity)

private lemma aux_fw_measurable_sum_Omega {Ecode : Finset (E d)} (hE : ∀ η ∈ Ecode, ‖η‖ = 1) :
    Measurable fun r => ∑ η ∈ Ecode, Omega Ecode η r :=
  Finset.measurable_sum _ fun η hη => measurable_Omega hE (hE η hη)

private lemma aux_fw_abs_sum_Omega_le {Ecode : Finset (E d)} (hE : ∀ η ∈ Ecode, ‖η‖ = 1)
    (r : ℝ) : |∑ η ∈ Ecode, Omega Ecode η r| ≤ Ecode.card := by
  rw [abs_of_nonneg (Finset.sum_nonneg fun η _ => Omega_nonneg _ _ _)]
  calc _ ≤ ∑ _η ∈ Ecode, (1 : ℝ) := Finset.sum_le_sum fun η hη => Omega_le_one Ecode (hE η hη) r
    _ = Ecode.card := by simp

private lemma aux_fw_measurable_tan : Measurable Real.tan := by
  rw [show Real.tan = fun x => Real.sin x / Real.cos x from funext Real.tan_eq_sin_div_cos]
  exact Real.continuous_sin.measurable.div Real.continuous_cos.measurable

private lemma aux_fw_measurable_wFW (hd : 3 ≤ d) (m : ℕ) (γ : ℝ) : Measurable (wFW d m γ) := by
  have hcapm : Measurable (capMeasure (d - 1)) := (capMeasure_continuous (by omega)).measurable
  unfold wFW
  exact (measurable_const.mul aux_fw_measurable_capDensity).mul (measurable_const.max
    (measurable_const.sub (measurable_const.mul (hcapm.comp (Real.measurable_arccos.comp
      (measurable_const.div aux_fw_measurable_tan))))))

private lemma aux_fw_abs_wFW_le (hd : 3 ≤ d) {m : ℕ} (hm : 1 ≤ m) (γ x : ℝ) :
    |wFW d m γ x| ≤ m * (1 / ∫ t in (0 : ℝ)..π, Real.sin t ^ (d - 2)) := by
  have hI := integral_sin_pow_pos d
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hC0 := aux_fw_capMeasure_arccos_nonneg hd (Real.tan (γ / 2) / Real.tan x)
  have hmax0 : 0 ≤ max 0 (1 - ((m : ℝ) - 1) *
      capMeasure (d - 1) (Real.arccos (Real.tan (γ / 2) / Real.tan x))) := le_max_left _ _
  have hmax1 : max 0 (1 - ((m : ℝ) - 1) *
      capMeasure (d - 1) (Real.arccos (Real.tan (γ / 2) / Real.tan x))) ≤ 1 :=
    max_le zero_le_one (by nlinarith)
  unfold wFW
  rw [abs_mul, abs_mul, abs_of_nonneg hmax0, Nat.abs_cast]
  calc (m : ℝ) * |capDensity d x| * max 0 (1 - ((m : ℝ) - 1) *
        capMeasure (d - 1) (Real.arccos (Real.tan (γ / 2) / Real.tan x)))
      ≤ (m : ℝ) * (1 / ∫ t in (0 : ℝ)..π, Real.sin t ^ (d - 2)) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left (aux_fw_abs_capDensity_le x) (by positivity))
          hmax1 hmax0 (by positivity)
    _ = _ := mul_one _

private lemma aux_fw_nontrivial (hd : 2 ≤ d) {η : E d} (hη : ‖η‖ = 1) : Nontrivial (ℝ ∙ η)ᗮ := by
  have hη0 : η ≠ 0 := by rintro rfl; simp at hη
  have hfr : Module.finrank ℝ (ℝ ∙ η)ᗮ = d - 1 := by
    have : Fact (Module.finrank ℝ (E d) = (d - 1) + 1) :=
      ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
    exact Submodule.finrank_orthogonal_span_singleton hη0
  exact Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)

end FWproof

/-! ### Theorem FW -/

/-- REFUTATION of Theorem FW (i) without nonemptiness of the code: for `E = ∅` the
junk value `α_∅ ≡ π` gives `G_∅(π) − G_∅(0) = 1 − 0`, while the density `Σ_{η ∈ ∅} Ω_η = 0`
integrates to `0`. The paper's code has `m ≥ 1` points. -/
lemma aux_fw_density_counterexample :
    ¬ (∀ (d : ℕ), 3 ≤ d → ∀ (Ecode : Finset (E d)), (∀ η ∈ Ecode, ‖η‖ = 1) →
      ∀ (γ : ℝ), 0 < γ → (∀ η ∈ Ecode, ∀ η' ∈ Ecode, η ≠ η' → γ ≤ angle η η') →
      ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ π →
        G Ecode b - G Ecode a = ∫ x in a..b, capDensity d x * ∑ η ∈ Ecode, Omega Ecode η x) := by
  intro h
  have h1 := h 3 le_rfl ∅ (by simp) 1 one_pos (by simp) 0 π le_rfl Real.pi_pos.le le_rfl
  rw [G_pi (by norm_num), aux_fw_G_empty Real.pi_pos] at h1
  simp at h1

/-- **Theorem FW (i)**: `G` is absolutely continuous with density `σ′_cap(x) Σ_j Ω_j(x)`, and each
`Ω_j` is non-increasing. `Ecode.Nonempty` is needed: the empty code refutes the density identity through the
junk value `α_∅ ≡ π` (`aux_fw_density_counterexample`); the paper's code has `m ≥ 1` points. -/
theorem fw_density {d : ℕ} (hd : 3 ≤ d) (Ecode : Finset (E d)) (hne : Ecode.Nonempty)
    (hE : ∀ η ∈ Ecode, ‖η‖ = 1)
    {γ : ℝ} (hγ : 0 < γ) (hsep : ∀ η ∈ Ecode, ∀ η' ∈ Ecode, η ≠ η' → γ ≤ angle η η') :
    (∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ π →
      G Ecode b - G Ecode a = ∫ x in a..b, capDensity d x * ∑ η ∈ Ecode, Omega Ecode η x) ∧
    ∀ η ∈ Ecode, AntitoneOn (Omega Ecode η) (Icc 0 π) := by
  have hd2 : 2 ≤ d := by omega
  have hiiη : ∀ η ∈ Ecode, ∀ a b : ℝ,
      IntervalIntegrable (fun r => capDensity d r * Omega Ecode η r) volume a b :=
    fun η hη => aux_fw_ii_capDensity_mul (measurable_Omega hE (hE η hη))
      (fun r => by
        rw [abs_of_nonneg (Omega_nonneg _ _ _)]; exact Omega_le_one Ecode (hE η hη) r)
  have hii : ∀ a b : ℝ, IntervalIntegrable
      (fun r => capDensity d r * ∑ η ∈ Ecode, Omega Ecode η r) volume a b :=
    aux_fw_ii_capDensity_mul (aux_fw_measurable_sum_Omega hE) (aux_fw_abs_sum_Omega_le hE)
  have hGx : ∀ x, 0 ≤ x → x ≤ π →
      G Ecode x = ∫ r in (0 : ℝ)..x, capDensity d r * ∑ η ∈ Ecode, Omega Ecode η r := by
    intro x hx0 hxπ
    rw [G_eq_sum_voronoi_cap (by omega) hne hE x,
      Finset.sum_congr rfl fun η hη =>
        measureReal_voronoi_cap_eq_integral hd2 hE (hE η hη) hx0 hxπ,
      ← intervalIntegral.integral_finsetSum fun η hη => hiiη η hη 0 x]
    simp only [Finset.mul_sum]
  refine ⟨fun a b ha hab hb => ?_, fun η hη => Omega_antitoneOn hE hη⟩
  rw [hGx b (ha.trans hab) hb, hGx a ha (hab.trans hb)]
  exact intervalIntegral.integral_interval_sub_left (hii 0 b) (hii 0 a)

/-- **Theorem FW (ii)**: for `x ∈ (0, π/2)`, the removed set `{w : q_j(w, x) ∉ V_j}` is exactly the
union over the walls `k ≠ j` with `γ_jk < 2x` of the open caps of `S_j` of radius
`arccos(tan(γ_jk/2)/tan x)` (an equality of sets), and Boole's inequality gives
the floor. -/
theorem fw_cap_bound {d : ℕ} (hd : 3 ≤ d) (Ecode : Finset (E d)) (hE : ∀ η ∈ Ecode, ‖η‖ = 1)
    {γ : ℝ} (hγ : 0 < γ) (hsep : ∀ η ∈ Ecode, ∀ η' ∈ Ecode, η ≠ η' → γ ≤ angle η η')
    {η : E d} (hη : η ∈ Ecode) {x : ℝ} (hx : 0 < x) (hx' : x < π / 2) :
    1 - ∑ η' ∈ (Ecode.erase η).filter (fun η' => angle η η' < 2 * x),
        capMeasure (d - 1) (Real.arccos (Real.tan (angle η η' / 2) / Real.tan x))
      ≤ Omega Ecode η x := by
  have hη1 := hE η hη
  have := aux_fw_nontrivial (by omega) hη1
  have hS : MeasurableSet
      {w : sphere (0 : (ℝ ∙ η)ᗮ) 1 | geodPolar η hη1 (w, x) ∈ sphVoronoiS Ecode η} :=
    (measurableSet_sphVoronoiS hE hη1).preimage
      ((measurable_geodPolar hη1).comp measurable_prodMk_right)
  rw [Omega_eq_section Ecode hη1]
  set S := {w : sphere (0 : (ℝ ∙ η)ᗮ) 1 | geodPolar η hη1 (w, x) ∈ sphVoronoiS Ecode η}
    with hSdef
  have hsub : Sᶜ ⊆ ⋃ η' ∈ Ecode.erase η, {w : sphere (0 : (ℝ ∙ η)ᗮ) 1 |
      ⟪geod η (w : E d) x, η⟫ < ⟪geod η (w : E d) x, η'⟫} := by
    intro w hw
    have hw' : ¬ ∀ η' ∈ Ecode, ⟪geod η (w : E d) x, η'⟫ ≤ ⟪geod η (w : E d) x, η⟫ := fun h =>
      hw ((mem_sphVoronoi_iff hE hη1 (norm_geod_of_mem_sphere hη1 w x)).2 h)
    push Not at hw'
    obtain ⟨η', hη', hlt⟩ := hw'
    simp only [mem_iUnion]
    refine ⟨η', Finset.mem_erase.2 ⟨?_, hη'⟩, hlt⟩
    rintro rfl
    exact lt_irrefl _ hlt
  have hbound : (omegaOf (ℝ ∙ η)ᗮ).real Sᶜ ≤
      ∑ η' ∈ (Ecode.erase η).filter (fun η' => angle η η' < 2 * x),
        capMeasure (d - 1) (Real.arccos (Real.tan (angle η η' / 2) / Real.tan x)) := by
    rw [Finset.sum_filter]
    calc _ ≤ _ := measureReal_mono hsub (measure_ne_top _ _)
      _ ≤ _ := measureReal_biUnion_finset_le _ _
      _ ≤ _ := Finset.sum_le_sum fun η' hη' => by
          obtain ⟨hne, hmem⟩ := Finset.mem_erase.1 hη'
          exact measureReal_removed_le hd hη1 (hE η' hmem) (Ne.symm hne) hx hx'
  have hcompl : (omegaOf (ℝ ∙ η)ᗮ).real Sᶜ = 1 - (omegaOf (ℝ ∙ η)ᗮ).real S := by
    rw [measureReal_compl hS, probReal_univ]
  linarith

/-- REFUTATION of Theorem FW (iii)'s (EX) clause without an upper bound on `γ`: for
`E = ∅` and `γ = 2π`, `x = π ∈ [0, γ/2]` has `G_∅(π) = 1 ≠ 0 = 0 · C_d(π)`. The paper's `γ` is an
angle, `γ ≤ π`. -/
lemma aux_fw_floor_counterexample :
    ¬ (∀ (d : ℕ), 3 ≤ d → ∀ (Ecode : Finset (E d)), (∀ η ∈ Ecode, ‖η‖ = 1) →
      ∀ (γ : ℝ), 0 < γ → (∀ η ∈ Ecode, ∀ η' ∈ Ecode, η ≠ η' → γ ≤ angle η η') →
      ∀ x : ℝ, 0 ≤ x → x ≤ γ / 2 → G Ecode x = Ecode.card * capMeasure d x) := by
  intro h
  have h1 := h 3 le_rfl ∅ (by simp) (2 * π) (by positivity) (by simp) π Real.pi_pos.le
    (by linarith)
  rw [G_pi (by norm_num)] at h1
  simp at h1

/-- The pointwise floor of (iii): on `[γ/2, x] ⊂ (0, π/2)`, `w_FW ≤ σ′_cap · Σ_η Ω_η` (from
(ii), the class step `capMeasure_arccos_tan_anti`, and `≤ m − 1` walls per point). -/
private lemma aux_fw_wFW_le {d : ℕ} (hd : 3 ≤ d) {Ecode : Finset (E d)}
    (hE : ∀ η ∈ Ecode, ‖η‖ = 1) {γ : ℝ} (hγ : 0 < γ)
    (hsep : ∀ η ∈ Ecode, ∀ η' ∈ Ecode, η ≠ η' → γ ≤ angle η η') (hne : Ecode.Nonempty)
    {x t : ℝ} (ht : t ∈ Icc (γ / 2) x) (hxπ2 : x < π / 2) :
    wFW d Ecode.card γ t ≤ capDensity d t * ∑ η ∈ Ecode, Omega Ecode η t := by
  have ht0 : 0 < t := by linarith [ht.1]
  have htπ : t < π / 2 := lt_of_le_of_lt ht.2 hxπ2
  have hm1 : 1 ≤ Ecode.card := Finset.card_pos.2 hne
  set C := capMeasure (d - 1) (Real.arccos (Real.tan (γ / 2) / Real.tan t)) with hC
  have hC0 : 0 ≤ C := aux_fw_capMeasure_arccos_nonneg hd _
  have hΩ : ∀ η ∈ Ecode, max 0 (1 - ((Ecode.card : ℝ) - 1) * C) ≤ Omega Ecode η t := by
    intro η hη
    refine max_le (Omega_nonneg _ _ _) ?_
    have hb := fw_cap_bound hd Ecode hE hγ hsep hη ht0 htπ
    have hcard : (((Ecode.erase η).filter (fun η' => angle η η' < 2 * t)).card : ℝ) ≤
        (Ecode.card : ℝ) - 1 := by
      have h1 := Finset.card_filter_le (Ecode.erase η) (fun η' => angle η η' < 2 * t)
      rw [Finset.card_erase_of_mem hη] at h1
      have h2 : (((Ecode.erase η).filter (fun η' => angle η η' < 2 * t)).card : ℝ) ≤
          ((Ecode.card - 1 : ℕ) : ℝ) := by exact_mod_cast h1
      rwa [Nat.cast_sub hm1, Nat.cast_one] at h2
    have hsum : ∑ η' ∈ (Ecode.erase η).filter (fun η' => angle η η' < 2 * t),
        capMeasure (d - 1) (Real.arccos (Real.tan (angle η η' / 2) / Real.tan t)) ≤
          ((Ecode.card : ℝ) - 1) * C := by
      calc _ ≤ ∑ _η' ∈ (Ecode.erase η).filter (fun η' => angle η η' < 2 * t), C :=
            Finset.sum_le_sum fun η' hη' => by
              obtain ⟨hmem, hlt⟩ := Finset.mem_filter.1 hη'
              obtain ⟨hne', hmem'⟩ := Finset.mem_erase.1 hmem
              exact capMeasure_arccos_tan_anti hd hγ (hsep η hη η' hmem' (Ne.symm hne')) hlt htπ
        _ = (((Ecode.erase η).filter (fun η' => angle η η' < 2 * t)).card : ℝ) * C := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((Ecode.card : ℝ) - 1) * C := mul_le_mul_of_nonneg_right hcard hC0
    linarith
  have hsumΩ : (Ecode.card : ℝ) * max 0 (1 - ((Ecode.card : ℝ) - 1) * C) ≤
      ∑ η ∈ Ecode, Omega Ecode η t := by
    calc _ = ∑ _η ∈ Ecode, max 0 (1 - ((Ecode.card : ℝ) - 1) * C) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum hΩ
  have hcd : 0 ≤ capDensity d t := aux_fw_capDensity_nonneg ht0.le (by linarith [Real.pi_pos])
  unfold wFW
  rw [← hC]
  calc (Ecode.card : ℝ) * capDensity d t * max 0 (1 - ((Ecode.card : ℝ) - 1) * C) =
        capDensity d t * ((Ecode.card : ℝ) * max 0 (1 - ((Ecode.card : ℝ) - 1) * C)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsumΩ hcd

/-- **Theorem FW (iii)**, in the pointwise form the DP consumes: (EX)
`G(x) = m σ_cap(x)` on `[0, γ/2]`, and `G(x) ≥ m σ_cap(γ/2) + ∫_{γ/2}^x w_FW` on `[γ/2, π/2)`.
exact arity: `m = |E|` (the floor is not monotone in `m`, so a row at `m` bounds
no code of `m′ ≠ m` points). Monotone in `γ` (longer exact segment, smaller `α`), so a row at
`γ_row` bounds every code separated by at least `γ_row`. The hypothesis
`γ ≤ π` is needed: (EX) is refuted at `γ ≥ 2π` by the junk value `α_∅ ≡ π`
(`aux_fw_floor_counterexample`); `γ` is an angle. From (i), (ii) by integration. -/
theorem fw_floor {d : ℕ} (hd : 3 ≤ d) (Ecode : Finset (E d)) (hE : ∀ η ∈ Ecode, ‖η‖ = 1)
    {γ : ℝ} (hγ : 0 < γ) (hγπ : γ ≤ π)
    (hsep : ∀ η ∈ Ecode, ∀ η' ∈ Ecode, η ≠ η' → γ ≤ angle η η') :
    (∀ x : ℝ, 0 ≤ x → x ≤ γ / 2 → G Ecode x = Ecode.card * capMeasure d x) ∧
    ∀ x : ℝ, γ / 2 ≤ x → x < π / 2 →
      Ecode.card * capMeasure d (γ / 2) + (∫ t in (γ / 2)..x, wFW d Ecode.card γ t)
        ≤ G Ecode x := by
  have hd2 : 2 ≤ d := by omega
  have hEX : ∀ x : ℝ, 0 ≤ x → x ≤ γ / 2 → G Ecode x = Ecode.card * capMeasure d x := by
    intro x hx0 hx
    have hxπ : x ≤ π := by linarith [Real.pi_pos]
    by_cases hne : Ecode.Nonempty
    · rw [G_eq_sum_voronoi_cap (by omega) hne hE x,
        Finset.sum_congr rfl fun η hη => by
          rw [inter_eq_right.2 (cap_subset_sphVoronoiS hE hsep hη hx),
            omega_cap hd2 (hE η hη) hx0 hxπ],
        Finset.sum_const, nsmul_eq_mul]
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne, aux_fw_G_empty (by linarith [Real.pi_pos])]
      simp
  refine ⟨hEX, fun x hx hxπ2 => ?_⟩
  by_cases hne : Ecode.Nonempty
  · obtain ⟨hdens, -⟩ := fw_density hd Ecode hne hE hγ hsep
    have hγ2 : 0 < γ / 2 := by positivity
    have hint := hdens (γ / 2) x hγ2.le hx (by linarith [Real.pi_pos])
    rw [← hEX (γ / 2) hγ2.le le_rfl]
    have hm1 : 1 ≤ Ecode.card := Finset.card_pos.2 hne
    have hmono : ∫ t in (γ / 2)..x, wFW d Ecode.card γ t ≤
        ∫ t in (γ / 2)..x, capDensity d t * ∑ η ∈ Ecode, Omega Ecode η t := by
      refine intervalIntegral.integral_mono_on hx
        (aux_fw_intervalIntegrable (aux_fw_measurable_wFW hd _ γ)
          (aux_fw_abs_wFW_le hd hm1 γ) _ _)
        (aux_fw_ii_capDensity_mul (aux_fw_measurable_sum_Omega hE)
          (aux_fw_abs_sum_Omega_le hE) _ _) fun t ht => ?_
      exact aux_fw_wFW_le hd hE hγ hsep hne ht hxπ2
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne]
    simp only [Finset.card_empty, CharP.cast_eq_zero, zero_mul, wFW,
      intervalIntegral.integral_zero, add_zero]
    exact measureReal_nonneg

end Sausage
