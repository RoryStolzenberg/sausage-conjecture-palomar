module

public import SausageLean.Caps

@[expose] public section

/-!
# Polar coordinates about a pole: integrating a function of the angle (FLM (2.1) as a density)

The one integral-geometric fact behind every one-variable closed form of the proof: for a unit
vector `e` and a function `f` of the angle to `e`,
`∫ f(∠(u, e)) dω(u) = ∫_0^π f(x) sin^{d−2}x dx / ∫_0^π sin^{d−2}x dx`.
Its distribution-function form is `omega_cap` (`Caps.lean`: `ω(Cap(e, x)) = C_d(x)`); the density
form follows because a Borel measure on `[0, π]` is determined by its values on the intervals
`[0, x]` (the pushforward of `ω` under `u ↦ ∠(u, e)` has distribution function `C_d`, hence is the
measure with density `sin^{d−2}/∫ sin^{d−2}` on `[0, π]`), and then `integral_map`.

Consumers: the END identity `Mnear_singleton_two` (`EndCell.lean`, equivalently
`J(90°) = π/K_d`), `Mcap_single_far_eq` (`Peel.lean`), `kernel_by_parts` (`HighArity.lean`) and,
through geodesic polar coordinates, the per-ray reductions of far-claimant monotonicity and Theorem FW.
-/

open MeasureTheory Metric Set InnerProductGeometry
open scoped RealInnerProductSpace Real

noncomputable section

namespace Sausage

/-- `∫_0^π sin^{d−2} > 0` for `d ≥ 2`. -/
theorem integral_sin_pow_pos (d : ℕ) : 0 < ∫ t in (0 : ℝ)..π, Real.sin t ^ (d - 2) :=
  _root_.integral_sin_pow_pos (d - 2)

/-- `C_d(π − r) = 1 − C_d(r)` for every `r` and `d` (no hypotheses needed: the substitution
`t ↦ π − t` and additivity of the interval integral). -/
private lemma aux_polar_pi_sub (d : ℕ) (r : ℝ) :
    capMeasure d (π - r) = 1 - capMeasure d r := by
  have hI := (integral_sin_pow_pos d).ne'
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun t => Real.sin t ^ (d - 2)) volume a b :=
    fun a b => (Real.continuous_sin.pow _).intervalIntegrable a b
  have hsub : ∫ t in (0 : ℝ)..(π - r), Real.sin t ^ (d - 2) =
      ∫ t in r..π, Real.sin t ^ (d - 2) := by
    have h := intervalIntegral.integral_comp_sub_left (fun t => Real.sin t ^ (d - 2))
      (a := r) (b := π) π
    simp only [Real.sin_pi_sub, sub_self] at h
    exact h.symm
  have hadd := intervalIntegral.integral_add_adjacent_intervals (hint 0 r) (hint r π)
  unfold capMeasure
  rw [hsub, eq_sub_iff_add_eq, ← add_div, add_comm, hadd, div_self hI]

/-- On the unit sphere, `u ↦ ∠(u, e)` is continuous (re-proved privately; `Caps.lean`'s copy is
private). -/
private lemma aux_polar_angle_continuous {d : ℕ} (e : E d) :
    Continuous fun u : sphere (0 : E d) 1 => angle (u : E d) e := by
  have h : (fun u : sphere (0 : E d) 1 => angle (u : E d) e) =
      fun u : sphere (0 : E d) 1 => Real.arccos (⟪(u : E d), e⟫ / (1 * ‖e‖)) := by
    funext u
    rw [angle, norm_eq_of_mem_sphere u]
  rw [h]
  exact Real.continuous_arccos.comp
    ((continuous_subtype_val.inner continuous_const).div_const _)

/-- The density `sin^{d−2} x / ∫_0^π sin^{d−2}` as an `ℝ≥0`-valued function. -/
private def aux_polar_rho (d : ℕ) (x : ℝ) : NNReal :=
  Real.toNNReal (Real.sin x ^ (d - 2) / ∫ t in (0 : ℝ)..π, Real.sin t ^ (d - 2))

private lemma aux_polar_rho_measurable (d : ℕ) : Measurable (aux_polar_rho d) :=
  (((Real.continuous_sin.pow (d - 2)).div_const _).measurable).real_toNNReal

/-- The law of the angle on `[0, π]`: Lebesgue measure on `[0, π]` with density `aux_polar_rho`. -/
private def aux_polar_mu (d : ℕ) : Measure ℝ :=
  (volume.restrict (Icc 0 π)).withDensity (fun x => (aux_polar_rho d x : ENNReal))

private lemma aux_polar_mu_Iic (d : ℕ) (a : ℝ) :
    aux_polar_mu d (Iic a) = ∫⁻ x in Iic a ∩ Icc 0 π, (aux_polar_rho d x : ENNReal) := by
  rw [aux_polar_mu, withDensity_apply _ measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic]

/-- The distribution function of the density: `∫_{[0, y]} ρ = C_d(y)` for `y ∈ [0, π]`. -/
private lemma aux_polar_lintegral_Icc (d : ℕ) {y : ℝ} (hy0 : 0 ≤ y) (hyπ : y ≤ π) :
    ∫⁻ x in Icc 0 y, (aux_polar_rho d x : ENNReal) = ENNReal.ofReal (capMeasure d y) := by
  set I := ∫ t in (0 : ℝ)..π, Real.sin t ^ (d - 2)
  have hI : 0 < I := integral_sin_pow_pos d
  have hcont : Continuous fun x => Real.sin x ^ (d - 2) / I :=
    (Real.continuous_sin.pow (d - 2)).div_const _
  have h1 : ∫⁻ x in Icc 0 y, (aux_polar_rho d x : ENNReal) =
      ∫⁻ x in Icc 0 y, ENNReal.ofReal (Real.sin x ^ (d - 2) / I) := rfl
  rw [h1, ← ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_Icc)]
  · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hy0,
      intervalIntegral.integral_div, capMeasure]
  · refine (ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall fun x hx => ?_)
    exact div_nonneg (pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hx.1
      (hx.2.trans hyπ)) _) hI.le

/-- **Polar coordinates about `e`, density form**: for `d ≥ 2`, a unit vector `e` and a bounded
measurable `f : ℝ → ℝ`,
`∫ f(∠(u, e)) dω(u) = (∫_0^π f(x) sin^{d−2}x dx) / (∫_0^π sin^{d−2}x dx)`. -/
theorem integral_angle_eq {d : ℕ} (hd : 2 ≤ d) {e : E d} (he : ‖e‖ = 1) {f : ℝ → ℝ}
    (hf : Measurable f) {M : ℝ} (hM : ∀ x ∈ Icc (0 : ℝ) π, |f x| ≤ M) :
    ∫ u, f (angle (u : E d) e) ∂(omega d) =
      (∫ x in (0 : ℝ)..π, f x * Real.sin x ^ (d - 2)) /
        (∫ x in (0 : ℝ)..π, Real.sin x ^ (d - 2)) := by
  set g : sphere (0 : E d) 1 → ℝ := fun u => angle (u : E d) e with hgdef
  have hg : Measurable g := (aux_polar_angle_continuous e).measurable
  have hd1 : 1 ≤ d := by omega
  have hcap : ∀ a, (omega d).map g (Iic a) = omega d (cap e a) := fun a => by
    rw [Measure.map_apply hg measurableSet_Iic]; rfl
  have hν : ∀ a, (omega d).map g (Iic a) = aux_polar_mu d (Iic a) := by
    intro a
    rw [hcap, aux_polar_mu_Iic]
    rcases lt_or_ge a 0 with ha | ha
    · have h1 : cap e a = ∅ := eq_empty_of_forall_notMem fun u hu =>
        absurd (show angle (u : E d) e ≤ a from hu) (not_le.2 (ha.trans_le (angle_nonneg _ _)))
      have h2 : Iic a ∩ Icc 0 π = ∅ := eq_empty_of_forall_notMem fun x hx =>
        absurd (hx.1.trans_lt ha) (not_lt.2 hx.2.1)
      rw [h1, h2]; simp
    rcases le_or_gt a π with haπ | haπ
    · rw [← ofReal_measureReal, omega_cap hd he ha haπ,
        show Iic a ∩ Icc 0 π = Icc 0 a by
          ext x; simp only [mem_inter_iff, mem_Iic, mem_Icc]
          constructor
          · rintro ⟨h1, h2, -⟩; exact ⟨h2, h1⟩
          · rintro ⟨h1, h2⟩; exact ⟨h2, h1, h2.trans haπ⟩,
        aux_polar_lintegral_Icc d ha haπ]
    · have h1 : cap e a = univ := eq_univ_of_forall fun u =>
        (angle_le_pi (u : E d) e).trans haπ.le
      have h2 : Iic a ∩ Icc 0 π = Icc 0 π := inter_eq_right.2 fun x hx => hx.2.trans haπ.le
      rw [h1, h2, aux_polar_lintegral_Icc d Real.pi_pos.le le_rfl, capMeasure_pi hd,
        omega_univ hd1, ENNReal.ofReal_one]
  have hlaw : (omega d).map g = aux_polar_mu d := Measure.ext_of_Iic _ _ hν
  have hmap : ∫ u, f (angle (u : E d) e) ∂(omega d) = ∫ x, f x ∂(aux_polar_mu d) := by
    rw [← hlaw, integral_map hg.aemeasurable hf.aestronglyMeasurable]
  rw [hmap, aux_polar_mu, integral_withDensity_eq_integral_smul (aux_polar_rho_measurable d)]
  set I := ∫ t in (0 : ℝ)..π, Real.sin t ^ (d - 2)
  have hI : 0 < I := integral_sin_pow_pos d
  have hcongr : ∫ x in Icc 0 π, aux_polar_rho d x • f x =
      ∫ x in Icc 0 π, f x * Real.sin x ^ (d - 2) / I := by
    refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
    rw [NNReal.smul_def, smul_eq_mul, aux_polar_rho, Real.coe_toNNReal _
      (div_nonneg (pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hx.1 hx.2) _) hI.le)]
    ring
  rw [hcongr, integral_div, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le Real.pi_pos.le]

/-- The measure of the open hemisphere `{∠(u, e) < π/2}` is `½` (`d ≥ 2`): `C_d(π/2) = ½` by the
symmetry `sin(π − t) = sin t`, and the equator is null. -/
theorem omega_hemisphere {d : ℕ} (hd : 2 ≤ d) {e : E d} (he : ‖e‖ = 1) :
    (omega d).real {u : sphere (0 : E d) 1 | angle (u : E d) e < π / 2} = 1 / 2 := by
  have he0 : e ≠ 0 := by rintro rfl; simp at he
  have hhalf : capMeasure d (π / 2) = 1 / 2 := by
    have h := aux_polar_pi_sub d (π / 2)
    rw [show π - π / 2 = π / 2 by ring] at h
    linarith
  have hsub : cap e (π / 2) ⊆ {u : sphere (0 : E d) 1 | angle (u : E d) e < π / 2} ∪
      {u : sphere (0 : E d) 1 | ⟪(u : E d), e⟫ = 0} := by
    intro u hu
    rcases (show angle (u : E d) e ≤ π / 2 from hu).lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr ((inner_eq_zero_iff_angle_eq_pi_div_two _ _).2 h)
  have hle : {u : sphere (0 : E d) 1 | angle (u : E d) e < π / 2} ⊆ cap e (π / 2) :=
    fun u hu => le_of_lt (show angle (u : E d) e < π / 2 from hu)
  have heq : omega d {u : sphere (0 : E d) 1 | angle (u : E d) e < π / 2} =
      omega d (cap e (π / 2)) := by
    refine le_antisymm (measure_mono hle) ?_
    calc omega d (cap e (π / 2))
        ≤ omega d ({u : sphere (0 : E d) 1 | angle (u : E d) e < π / 2} ∪
          {u : sphere (0 : E d) 1 | ⟪(u : E d), e⟫ = 0}) := measure_mono hsub
      _ ≤ _ := measure_union_le _ _
      _ = _ := by rw [omega_hyperplane_null he0, add_zero]
  rw [measureReal_def, heq, ← measureReal_def,
    omega_cap hd he (by positivity) (by linarith [Real.pi_pos]), hhalf]

/-- `C_d(π − r) = 1 − C_d(r)` for `r ∈ [0, π]`, `d ≥ 2` (the symmetry `sin(π − t) = sin t`). -/
theorem capMeasure_pi_sub {d : ℕ} (hd : 2 ≤ d) {r : ℝ} (hr0 : 0 ≤ r) (hrπ : r ≤ π) :
    capMeasure d (π - r) = 1 - capMeasure d r :=
  aux_polar_pi_sub d r

/-- `C_d` is strictly increasing on `[0, π]` for `d ≥ 2`. -/
theorem capMeasure_strictMonoOn {d : ℕ} (hd : 2 ≤ d) : StrictMonoOn (capMeasure d) (Icc 0 π) := by
  intro a ha b hb hab
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun t => Real.sin t ^ (d - 2)) volume a b :=
    fun a b => (Real.continuous_sin.pow _).intervalIntegrable a b
  have hpos : 0 < ∫ t in a..b, Real.sin t ^ (d - 2) :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (hint a b)
      (fun t ht => pow_pos (Real.sin_pos_of_pos_of_lt_pi (ha.1.trans_lt ht.1)
        (ht.2.trans_le hb.2)) _) hab
  have hadd := intervalIntegral.integral_add_adjacent_intervals (hint 0 a) (hint a b)
  unfold capMeasure
  refine div_lt_div_of_pos_right ?_ (integral_sin_pow_pos d)
  rw [← hadd]
  linarith

/-- `C_d` is continuous (`d ≥ 2`). -/
theorem capMeasure_continuous {d : ℕ} (hd : 2 ≤ d) : Continuous (capMeasure d) :=
  (intervalIntegral.continuous_primitive
    (fun a b => (Real.continuous_sin.pow (d - 2)).intervalIntegrable a b) 0).div_const _

end Sausage
