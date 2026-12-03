module

public import SausageLean.Cert.Psi1Defs

@[expose] public section

/-!
# The three antiderivatives and the integrability facts for `Ψ₁` at `d = 5`

`J1`, `J2`, `J3` are defined in `Psi1Defs.lean`. Each identity below is a fundamental-theorem
computation (`intervalIntegral.integral_eq_sub_of_hasDerivAt`), as `KeyProp.lean`'s
`aux_kp_piece_sec`/`aux_kp_piece_csc` do it.

Proof outline. `J3`: with `w(x) = sin x / sin(x+δ)`, `w' = sin δ / sin²(x+δ)` (`Real.sin_sub` after
the quotient rule), so `d/dx [w⁴ / (4 sin δ)] = w³ / sin²(x+δ) = sin³x / sin⁵(x+δ)`.
Integrability: the integrands are measurable (`measurable_cscCap`, `measurable_wRad`,
`Real.measurable_sin/cos`, `Measurable.ite`, `Measurable.min`) and bounded on the stated
ranges (`one_le_cscCap`, `cscCap_le_sqrt_two`, `one_le_wRad`, `wRad_le_sqrt_two`, and
`secCap ∈ [1, √2]` on `[0, π/2]` from `Psi1Pieces.lean`, or directly), so
`Measure.integrableOn_of_bounded` applies as in `KeyProp.lean`'s `aux_kp_intervalIntegrable`.
-/

open Real Sausage MeasureTheory Set

namespace Sausage.Cert

/-- `∫_a^b sin³ = J1 a b` (antiderivative `−cos x + cos³ x / 3`, any `a, b`). -/
theorem integral_sin_cube (a b : ℝ) : ∫ x in a..b, sin x ^ 3 = J1 a b := by
  have hderiv : ∀ x ∈ uIcc a b, HasDerivAt (fun y => -cos y + cos y ^ 3 / 3) (sin x ^ 3) x := by
    intro x _
    have h := ((Real.hasDerivAt_cos x).neg).add (((Real.hasDerivAt_cos x).pow 3).div_const 3)
    convert h using 1
    push_cast
    linear_combination sin x * Real.sin_sq_add_cos_sq x
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Real.continuous_sin.pow 3).intervalIntegrable _ _)]
  rfl

/-- `∫_a^b 1/sin² = J2 a b` on `0 < a ≤ b < π` (the provable range of `integral_inv_sin_sq`). -/
theorem aux_pi_integral_inv_sin_sq_lt {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < π) :
    ∫ x in a..b, 1 / sin x ^ 2 = J2 a b := by
  have hsin : ∀ x ∈ uIcc a b, 0 < sin x := by
    intro x hx
    rw [uIcc_of_le hab] at hx
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2])
  have hderiv : ∀ x ∈ uIcc a b, HasDerivAt
      (fun y => -(cos y / sin y)) (1 / sin x ^ 2) x := by
    intro x hx
    have hs := (hsin x hx).ne'
    have h := ((Real.hasDerivAt_cos x).div (Real.hasDerivAt_sin x) hs).neg
    convert h using 1
    field_simp
    nlinarith [Real.sin_sq_add_cos_sq x]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv]
  · unfold J2; ring
  · refine ContinuousOn.intervalIntegrable ?_
    exact continuousOn_const.div (Real.continuous_sin.continuousOn.pow 2)
      fun x hx => pow_ne_zero 2 (hsin x hx).ne'

/-- `1 / sin² x` is not interval integrable on `[π/4, π]`: near `π`,
`1 / sin² x ≥ 1 / (π (π − x))` since `0 < sin x ≤ π − x < π`. -/
theorem aux_pi_not_intervalIntegrable_inv_sin_sq :
    ¬ IntervalIntegrable (fun x => 1 / sin x ^ 2) volume (π / 4) π := by
  intro h
  have hpi := Real.pi_pos
  have h2 : IntervalIntegrable (fun x => (x - π)⁻¹) volume (π / 4) π := by
    refine IntervalIntegrable.mono_fun' (h.const_mul π) (by fun_prop) ?_
    rw [uIoc_of_le (by linarith)]
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun x hx => ?_)
    rcases hx.2.lt_or_eq with hlt | heq
    · have hs : 0 < sin x := Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) hlt
      have hsle : sin x ≤ π - x := by
        have := Real.sin_le (show 0 ≤ π - x by linarith)
        rwa [Real.sin_pi_sub] at this
      have hd : 0 < π - x := by linarith
      change ‖(x - π)⁻¹‖ ≤ π * (1 / sin x ^ 2)
      rw [Real.norm_eq_abs, show x - π = -(π - x) by ring, inv_neg, abs_neg,
        abs_of_pos (inv_pos.2 hd)]
      rw [inv_eq_one_div, div_le_iff₀ hd]
      rw [mul_one_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      have : sin x ^ 2 ≤ (π - x) ^ 2 := pow_le_pow_left₀ hs.le hsle 2
      nlinarith [mul_le_mul_of_nonneg_left (show π - x ≤ π by linarith [hx.1]) hd.le]
    · subst heq; simp
  rw [intervalIntegrable_sub_inv_iff] at h2
  rcases h2 with h2 | h2
  · linarith
  · exact h2 (by rw [uIcc_of_le (by linarith)]; exact ⟨by linarith, le_rfl⟩)

/-- REFUTATION of `integral_inv_sin_sq` as stated, at the endpoint `b = π` it admits:
for `a = π/4, b = π` the integral is `0` (non-integrable, `intervalIntegral.integral_undef`)
while `J2 (π/4) π = cot(π/4) − cos π / sin π = 1 − (−1)/0 = 1`. True for `b < π`
(`aux_pi_integral_inv_sin_sq_lt`), which covers every use (`b ≤ π/2`). -/
theorem aux_pi_integral_inv_sin_sq_counterexample :
    ¬ (∀ a b : ℝ, 0 < a → a ≤ b → b ≤ π → ∫ x in a..b, 1 / sin x ^ 2 = J2 a b) := by
  intro H
  have h := H (π / 4) π (by positivity) (by linarith [Real.pi_pos]) le_rfl
  rw [intervalIntegral.integral_undef aux_pi_not_intervalIntegrable_inv_sin_sq] at h
  unfold J2 at h
  rw [Real.cos_pi_div_four, Real.sin_pi_div_four, Real.sin_pi, div_zero, sub_zero,
    div_self (by positivity)] at h
  norm_num at h

/-- `∫_a^b 1/sin² = J2 a b` on `0 < a ≤ b < π` (antiderivative `−cos x / sin x`). The
identity fails at `b = π`, where `1/sin²` is not integrable (Lean's integral is `0`) and
`J2 a π = cos a / sin a ≠ 0` (`aux_pi_integral_inv_sin_sq_counterexample`); hence `b < π`, which
every consumer satisfies (`b ≤ π/2`). -/
theorem integral_inv_sin_sq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < π) :
    ∫ x in a..b, 1 / sin x ^ 2 = J2 a b :=
  aux_pi_integral_inv_sin_sq_lt ha hab hb

/-- `∫_a^b sin³x / sin⁵(x+δ) dx = J3 a b δ` for `0 < δ`, `0 ≤ a ≤ b`, `b + δ ≤ π/2`. -/
theorem integral_J3 {a b δ : ℝ} (hδ : 0 < δ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b + δ ≤ π / 2) :
    ∫ x in a..b, sin x ^ 3 / sin (x + δ) ^ 5 = J3 a b δ := by
  have hsinpos : ∀ x ∈ uIcc a b, 0 < sin (x + δ) := by
    intro x hx
    rw [uIcc_of_le hab] at hx
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1])
      (by linarith [hx.2, Real.pi_pos])
  have hsd : 0 < sin δ :=
    Real.sin_pos_of_pos_of_lt_pi hδ (by linarith [Real.pi_pos])
  have hderiv : ∀ x ∈ uIcc a b, HasDerivAt
      (fun y => (sin y / sin (y + δ)) ^ 4 / (4 * sin δ))
      (sin x ^ 3 / sin (x + δ) ^ 5) x := by
    intro x hx
    have hs := (hsinpos x hx).ne'
    have hsh : HasDerivAt (fun y => sin (y + δ)) (cos (x + δ)) x := by
      have := ((hasDerivAt_id' x).add_const δ).sin
      simpa using this
    have h := (((Real.hasDerivAt_sin x).div hsh hs).pow 4).div_const (4 * sin δ)
    convert h using 1
    have hid : cos x * sin (x + δ) - sin x * cos (x + δ) = sin δ := by
      have := Real.sin_sub (x + δ) x
      rw [show x + δ - x = δ by ring] at this
      rw [this]; ring
    simp only [Pi.div_apply]
    rw [hid]
    push_cast
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv]
  · unfold J3; ring
  · refine ContinuousOn.intervalIntegrable ?_
    refine (Real.continuous_sin.continuousOn.pow 3).div
      ((Real.continuous_sin.comp (continuous_id.add continuous_const)).continuousOn.pow 5) ?_
    intro x hx
    exact pow_ne_zero 5 (hsinpos x hx).ne'

/-- The `gcap` integrand of `Psi1 5 x₁` is interval integrable on every `[a, b] ⊆ [0, π/2]`,
for `x₁ ∈ [0, π/2]` (so that `p = π/2 − x₁ + x ∈ [0, π]`). -/
theorem intervalIntegrable_gcap_sin_cube {x₁ a b : ℝ} (hx₁ : 0 ≤ x₁) (hx₁' : x₁ ≤ π / 2)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ π / 2) :
    IntervalIntegrable (fun x => gcap 5 x (π / 2 - x₁ + x) * sin x ^ 3) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  have hmeas : Measurable (fun x => gcap 5 x (π / 2 - x₁ + x) * sin x ^ 3) := by
    unfold gcap
    have hsec : Measurable secCap :=
      Measurable.ite measurableSet_Iio
        ((measurable_const.div Real.measurable_cos).min measurable_const) measurable_const
    have hp : Measurable (fun x : ℝ => π / 2 - x₁ + x) := measurable_const.add measurable_id
    refine Measurable.mul (measurable_const.mul (Measurable.sub ?_ ?_))
      (Real.measurable_sin.pow_const 3)
    · exact ((hsec.comp hp).min measurable_cscCap).pow_const 5
    · exact ((measurable_wRad 2).comp hp).pow_const 5
  refine Measure.integrableOn_of_bounded
    (M := |K 5| * (Real.sqrt 2 ^ 5 + Real.sqrt 2 ^ 5)) measure_Icc_lt_top.ne
    hmeas.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall fun x hx => ?_)
  have hx0 : 0 ≤ x := ha.trans hx.1
  have hxb : x ≤ π / 2 := hx.2.trans hb
  set p := π / 2 - x₁ + x with hpdef
  have hp0 : 0 ≤ p := by linarith
  have hpπ : p ≤ π := by linarith
  have hsec0 : 0 ≤ secCap p := by
    unfold secCap
    split_ifs with h
    · have hc : 0 < cos p :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h⟩
      exact le_min (by positivity) (Real.sqrt_nonneg 2)
    · exact Real.sqrt_nonneg 2
  have hm0 : 0 ≤ min (secCap p) (cscCap x) :=
    le_min hsec0 (zero_le_one.trans (one_le_cscCap hx0 (by linarith [Real.pi_pos])))
  have hm1 : min (secCap p) (cscCap x) ≤ Real.sqrt 2 :=
    (min_le_right _ _).trans (cscCap_le_sqrt_two x)
  have hh0 : 1 ≤ hRad p := one_le_wRad le_rfl hp0 hpπ
  have hh1 : hRad p ≤ Real.sqrt 2 := wRad_le_sqrt_two hp0
  have hA : |min (secCap p) (cscCap x) ^ 5| ≤ Real.sqrt 2 ^ 5 := by
    rw [abs_pow, abs_of_nonneg hm0]
    exact pow_le_pow_left₀ hm0 hm1 5
  have hB : |hRad p ^ 5| ≤ Real.sqrt 2 ^ 5 := by
    rw [abs_pow, abs_of_nonneg (by linarith)]
    exact pow_le_pow_left₀ (by linarith) hh1 5
  have hS : |sin x ^ 3| ≤ 1 := by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one x)
  simp only [gcap]
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  have hD : |min (secCap p) (cscCap x) ^ 5 - hRad p ^ 5| ≤
      Real.sqrt 2 ^ 5 + Real.sqrt 2 ^ 5 :=
    (abs_sub _ _).trans (add_le_add hA hB)
  calc |K 5| * |min (secCap p) (cscCap x) ^ 5 - hRad p ^ 5| * |sin x ^ 3|
      ≤ |K 5| * (Real.sqrt 2 ^ 5 + Real.sqrt 2 ^ 5) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hD (abs_nonneg _)) hS (abs_nonneg _)
          (by positivity)
    _ = |K 5| * (Real.sqrt 2 ^ 5 + Real.sqrt 2 ^ 5) := mul_one _

/-- The `fcap` integrand of `Psi1 5` is interval integrable on every `[a, b] ⊆ [0, π/2]`. -/
theorem intervalIntegrable_fcap_sin_cube {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ π / 2) :
    IntervalIntegrable (fun x => fcap 5 x * sin x ^ 3) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  have hmeas : Measurable (fun x => fcap 5 x * sin x ^ 3) := by
    unfold fcap
    exact ((measurable_const.mul (measurable_cscCap.pow_const 5)).sub measurable_const).mul
      (Real.measurable_sin.pow_const 3)
  refine Measure.integrableOn_of_bounded
    (M := |K 5| * Real.sqrt 2 ^ 5 + 2) measure_Icc_lt_top.ne
    hmeas.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall fun x hx => ?_)
  have hx0 : 0 ≤ x := ha.trans hx.1
  have hc1 : 1 ≤ cscCap x := one_le_cscCap hx0 (by linarith [hx.2, Real.pi_pos])
  have hc2 : cscCap x ≤ Real.sqrt 2 := cscCap_le_sqrt_two x
  have hA : |cscCap x ^ 5| ≤ Real.sqrt 2 ^ 5 := by
    rw [abs_pow, abs_of_nonneg (by linarith)]
    exact pow_le_pow_left₀ (by linarith) hc2 5
  have hS : |sin x ^ 3| ≤ 1 := by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one x)
  have hF : |K 5 * cscCap x ^ 5 - 2| ≤ |K 5| * Real.sqrt 2 ^ 5 + 2 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_two]
    exact add_le_add (mul_le_mul_of_nonneg_left hA (abs_nonneg _)) le_rfl
  rw [Real.norm_eq_abs, abs_mul]
  calc |K 5 * cscCap x ^ 5 - 2| * |sin x ^ 3| ≤ (|K 5| * Real.sqrt 2 ^ 5 + 2) * 1 :=
        mul_le_mul hF hS (abs_nonneg _) (by positivity)
    _ = |K 5| * Real.sqrt 2 ^ 5 + 2 := mul_one _

end Sausage.Cert
