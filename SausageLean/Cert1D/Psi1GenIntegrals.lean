module

public import SausageLean.Cert1D.Psi1GenDefs
public import SausageLean.Cert.Psi1Pieces
public import SausageLean.Cert.Psi1Integrals

@[expose] public section

/-!
# The antiderivatives and integrability facts for `Ψ₁` at general `d`

Generalises `Cert/Psi1Integrals.lean` (`d = 5`). The closed form, the tail and the checker use
these statements verbatim.

* `integral_sin_pow_eq_Jsin`: `∫_a^b sin^n = Jsin n a b`, by induction with Mathlib's
  `integral_sin_pow` (the recursion `Jsin` is written to match it literally), `integral_const`
  (`n = 0`) and `integral_sin` (`n = 1`).
* `integral_J3n`: `∫_a^b sin^{n−2} x / sin^n (x+δ) dx = J3n n a b δ` for `n ≥ 2`. Antiderivative
  `(sin x / sin(x+δ))^{n−1} / ((n−1) sin δ)`: with `w = sin x / sin(x+δ)`, `w′ = sin δ / sin²(x+δ)`
  (`Real.sin_sub` after the quotient rule), so `d/dx [w^{n−1}/((n−1) sin δ)] = w^{n−2}/sin²(x+δ)
  = sin^{n−2} x / sin^n (x+δ)`. `Cert/Psi1Integrals.lean`'s `integral_J3` is the case `n = 5`,
  and its proof is the template (write `n = m + 2`).
* The two integrability facts are `Cert/Psi1Integrals.lean`'s with `5` replaced by `d` and
  `sin x ^ 3` by `sin x ^ (d − 2)` (same proofs: measurable and bounded, `|sin|^(d−2) ≤ 1`).
-/

open Real Sausage MeasureTheory Set

namespace Sausage.Cert1D

/-- `∫_a^b sin^n = Jsin n a b` (any `a, b`, any `n`). -/
theorem integral_sin_pow_eq_Jsin (n : ℕ) (a b : ℝ) : ∫ x in a..b, sin x ^ n = Jsin n a b := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp [Jsin]
    | 1, _ => simp [Jsin, integral_sin]
    | k + 2, ih =>
      rw [integral_sin_pow, ih k (by omega), Jsin]

/-- `∫_a^b sin^{n−2} x / sin^n (x+δ) dx = J3n n a b δ` for `n ≥ 2`, `0 < δ`, `0 ≤ a ≤ b`,
`b + δ ≤ π/2`. -/
theorem integral_J3n {n : ℕ} (hn : 2 ≤ n) {a b δ : ℝ} (hδ : 0 < δ) (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b + δ ≤ π / 2) :
    ∫ x in a..b, sin x ^ (n - 2) / sin (x + δ) ^ n = J3n n a b δ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hsinpos : ∀ x ∈ uIcc a b, 0 < sin (x + δ) := by
    intro x hx
    rw [uIcc_of_le hab] at hx
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1])
      (by linarith [hx.2, Real.pi_pos])
  have hsd : 0 < sin δ :=
    Real.sin_pos_of_pos_of_lt_pi hδ (by linarith [Real.pi_pos])
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hderiv : ∀ x ∈ uIcc a b, HasDerivAt
      (fun y => (sin y / sin (y + δ)) ^ (m + 1) / (((m : ℝ) + 1) * sin δ))
      (sin x ^ m / sin (x + δ) ^ (m + 2)) x := by
    intro x hx
    have hs := (hsinpos x hx).ne'
    have hsh : HasDerivAt (fun y => sin (y + δ)) (cos (x + δ)) x := by
      have := ((hasDerivAt_id' x).add_const δ).sin
      simpa using this
    have h := (((Real.hasDerivAt_sin x).div hsh hs).pow (m + 1)).div_const
      (((m : ℝ) + 1) * sin δ)
    convert h using 1
    have hid : cos x * sin (x + δ) - sin x * cos (x + δ) = sin δ := by
      have := Real.sin_sub (x + δ) x
      rw [show x + δ - x = δ by ring] at this
      rw [this]; ring
    simp only [Pi.div_apply, Nat.add_sub_cancel]
    rw [hid]
    push_cast
    field_simp
    rw [div_pow, pow_add]
    field_simp
  simp only [Nat.add_sub_cancel]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv]
  · unfold J3n
    rw [show m + 2 - 1 = m + 1 by omega]
    push_cast
    ring_nf
  · refine ContinuousOn.intervalIntegrable ?_
    refine (Real.continuous_sin.continuousOn.pow m).div
      ((Real.continuous_sin.comp (continuous_id.add continuous_const)).continuousOn.pow (m + 2)) ?_
    intro x hx
    exact pow_ne_zero (m + 2) (hsinpos x hx).ne'

/-- The `gcap` integrand of `Psi1 d x₁` is interval integrable on every `[a, b] ⊆ [0, π/2]`,
for `x₁ ∈ [0, π/2]` (so that `p = π/2 − x₁ + x ∈ [0, π]`). -/
theorem intervalIntegrable_gcap_sin_pow (d : ℕ) {x₁ a b : ℝ} (hx₁ : 0 ≤ x₁) (hx₁' : x₁ ≤ π / 2)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ π / 2) :
    IntervalIntegrable (fun x => gcap d x (π / 2 - x₁ + x) * sin x ^ (d - 2)) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  have hmeas : Measurable (fun x => gcap d x (π / 2 - x₁ + x) * sin x ^ (d - 2)) := by
    unfold gcap
    have hsec : Measurable secCap :=
      Measurable.ite measurableSet_Iio
        ((measurable_const.div Real.measurable_cos).min measurable_const) measurable_const
    have hp : Measurable (fun x : ℝ => π / 2 - x₁ + x) := measurable_const.add measurable_id
    refine Measurable.mul (measurable_const.mul (Measurable.sub ?_ ?_))
      (Real.measurable_sin.pow_const (d - 2))
    · exact ((hsec.comp hp).min measurable_cscCap).pow_const d
    · exact ((measurable_wRad 2).comp hp).pow_const d
  refine Measure.integrableOn_of_bounded
    (M := |K d| * (Real.sqrt 2 ^ d + Real.sqrt 2 ^ d)) measure_Icc_lt_top.ne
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
  have hA : |min (secCap p) (cscCap x) ^ d| ≤ Real.sqrt 2 ^ d := by
    rw [abs_pow, abs_of_nonneg hm0]
    exact pow_le_pow_left₀ hm0 hm1 d
  have hB : |hRad p ^ d| ≤ Real.sqrt 2 ^ d := by
    rw [abs_pow, abs_of_nonneg (by linarith)]
    exact pow_le_pow_left₀ (by linarith) hh1 d
  have hS : |sin x ^ (d - 2)| ≤ 1 := by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one x)
  simp only [gcap]
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  have hD : |min (secCap p) (cscCap x) ^ d - hRad p ^ d| ≤
      Real.sqrt 2 ^ d + Real.sqrt 2 ^ d :=
    (abs_sub _ _).trans (add_le_add hA hB)
  calc |K d| * |min (secCap p) (cscCap x) ^ d - hRad p ^ d| * |sin x ^ (d - 2)|
      ≤ |K d| * (Real.sqrt 2 ^ d + Real.sqrt 2 ^ d) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hD (abs_nonneg _)) hS (abs_nonneg _)
          (by positivity)
    _ = |K d| * (Real.sqrt 2 ^ d + Real.sqrt 2 ^ d) := mul_one _

/-- The `fcap` integrand of `Psi1 d` is interval integrable on every `[a, b] ⊆ [0, π/2]`. -/
theorem intervalIntegrable_fcap_sin_pow (d : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ π / 2) :
    IntervalIntegrable (fun x => fcap d x * sin x ^ (d - 2)) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  have hmeas : Measurable (fun x => fcap d x * sin x ^ (d - 2)) := by
    unfold fcap
    exact ((measurable_const.mul (measurable_cscCap.pow_const d)).sub measurable_const).mul
      (Real.measurable_sin.pow_const (d - 2))
  refine Measure.integrableOn_of_bounded
    (M := |K d| * Real.sqrt 2 ^ d + 2) measure_Icc_lt_top.ne
    hmeas.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall fun x hx => ?_)
  have hx0 : 0 ≤ x := ha.trans hx.1
  have hc1 : 1 ≤ cscCap x := one_le_cscCap hx0 (by linarith [hx.2, Real.pi_pos])
  have hc2 : cscCap x ≤ Real.sqrt 2 := cscCap_le_sqrt_two x
  have hA : |cscCap x ^ d| ≤ Real.sqrt 2 ^ d := by
    rw [abs_pow, abs_of_nonneg (by linarith)]
    exact pow_le_pow_left₀ (by linarith) hc2 d
  have hS : |sin x ^ (d - 2)| ≤ 1 := by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one x)
  have hF : |K d * cscCap x ^ d - 2| ≤ |K d| * Real.sqrt 2 ^ d + 2 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_two]
    exact add_le_add (mul_le_mul_of_nonneg_left hA (abs_nonneg _)) le_rfl
  rw [Real.norm_eq_abs, abs_mul]
  calc |K d * cscCap x ^ d - 2| * |sin x ^ (d - 2)| ≤ (|K d| * Real.sqrt 2 ^ d + 2) * 1 :=
        mul_le_mul hF hS (abs_nonneg _) (by positivity)
    _ = |K d| * Real.sqrt 2 ^ d + 2 := mul_one _

#print axioms integral_sin_pow_eq_Jsin
#print axioms integral_J3n
#print axioms intervalIntegrable_gcap_sin_pow
#print axioms intervalIntegrable_fcap_sin_pow

end Sausage.Cert1D
