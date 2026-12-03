module

public import SausageLean.Cert.Psi1Pieces
public import SausageLean.Cert.Psi1Integrals

@[expose] public section

/-!
# `Psi1 5 x₁ = Psi1cf x₁` on `[0, π/2)`

Assemble the closed form from the pieces (`Psi1Pieces.lean`) and the antiderivatives
(`Psi1Integrals.lean`).

Proof plan. Write `δ = π/2 − x₁ > 0`, `p(x) = x + δ`, `s = sin³`. Split
`Psi1 5 x₁ = ∫_0^{x₁} gcap 5 x (π/2 − x₁ + x) s + ∫_{x₁}^{π/2} fcap 5 x s` with
`intervalIntegral.integral_add_adjacent_intervals` (integrability from `Psi1Integrals.lean`)
at `π/4` and at the hole `a_h = x₁ − π/4` (second branch), and rewrite each piece by
`intervalIntegral.integral_congr` on `uIcc` using:
* `x ≤ p ≤ π/4` (`x ∈ [0, a_h]`): `gcap_eq_zero_of_le_quarter`;
* `π/4 ≤ p ≤ π/2`: `gcap_eq_of_quarter_le`, then `cscCap_eq_sqrt_two` (`x ≤ π/4`) or
  `cscCap_eq_inv_sin` (`x ≥ π/4`); note `√2 ^ 5 = 4√2` and `(1/sin x)^5 · sin³ x = 1/sin² x`,
  `(1/sin p)^5 · sin³ x = sin³ x / sin⁵ p`;
* `fcap 5 x = (16/15) √2^5 − 2` on `[0, π/4]`, `= (16/15)/sin⁵ x − 2` on `[π/4, π/2]`;
then `integral_sin_cube`, `integral_inv_sin_sq`, `integral_J3`, `K_five`, and `ring`.
In the first branch (`x₁ ≤ π/4`) `a_h = 0` and `p ≥ δ ≥ π/4` on all of `[0, x₁]`.
-/

open Real Sausage

namespace Sausage.Cert

open MeasureTheory

/-- `√2 ^ 5 = 4√2`. -/
private lemma aux_cf_sqrt_two_pow_five : √2 ^ 5 = 4 * √2 := by
  have h : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  calc √2 ^ 5 = (√2 ^ 2) ^ 2 * √2 := by ring
    _ = 4 * √2 := by rw [h]; norm_num

private lemma aux_cf_sin_pos {y : ℝ} (h0 : 0 < y) (h1 : y ≤ π / 2) : 0 < sin y :=
  Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])

private lemma aux_cf_ii_sin_cube (a b : ℝ) :
    IntervalIntegrable (fun x => sin x ^ 3) volume a b :=
  (Real.continuous_sin.pow 3).intervalIntegrable a b

private lemma aux_cf_ii_inv_sin_sq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ π / 2) :
    IntervalIntegrable (fun x => 1 / sin x ^ 2) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hab]
  apply ContinuousOn.div continuousOn_const (Real.continuous_sin.pow 2).continuousOn
  intro x hx
  exact pow_ne_zero _ (aux_cf_sin_pos (by linarith [hx.1]) (by linarith [hx.2])).ne'

private lemma aux_cf_ii_J3 {a b δ : ℝ} (hδ : 0 < δ) (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b + δ ≤ π / 2) :
    IntervalIntegrable (fun x => sin x ^ 3 / sin (x + δ) ^ 5) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hab]
  apply ContinuousOn.div (by fun_prop) (by fun_prop)
  intro x hx
  exact pow_ne_zero _ (aux_cf_sin_pos (by linarith [hx.1]) (by linarith [hx.2])).ne'

/-- The `gcap` piece in the hole: `p = δ + x ≤ π/4`, so the integrand vanishes. -/
private lemma aux_cf_g_zero {a b δ : ℝ} (hδ : 0 ≤ δ) (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b + δ ≤ π / 4) :
    ∫ x in a..b, gcap 5 x (δ + x) * sin x ^ 3 = 0 := by
  have heq : Set.EqOn (fun x => gcap 5 x (δ + x) * sin x ^ 3) (fun _ => (0 : ℝ))
      (Set.uIcc a b) := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    simp only
    rw [gcap_eq_zero_of_le_quarter (by linarith [hx.1]) (by linarith) (by linarith [hx.2]),
      zero_mul]
  rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_zero]

/-- The `gcap` piece with `x ≤ π/4 ≤ p`: integrand `K (4√2 sin³x − sin³x / sin⁵(x+δ))`. -/
private lemma aux_cf_g_lo {a b δ : ℝ} (hδ : 0 < δ) (ha : 0 ≤ a) (hab : a ≤ b) (hb4 : b ≤ π / 4)
    (haδ : π / 4 ≤ a + δ) (hbδ : b + δ ≤ π / 2) :
    ∫ x in a..b, gcap 5 x (δ + x) * sin x ^ 3 = 16 / 15 * (4 * √2 * J1 a b - J3 a b δ) := by
  have heq : Set.EqOn (fun x => gcap 5 x (δ + x) * sin x ^ 3)
      (fun x => 16 / 15 * (4 * √2) * sin x ^ 3 - 16 / 15 * (sin x ^ 3 / sin (x + δ) ^ 5))
      (Set.uIcc a b) := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    simp only
    rw [gcap_eq_of_quarter_le (by linarith [hx.1]) (by linarith) (by linarith [hx.1])
        (by linarith [hx.2]),
      cscCap_eq_sqrt_two (by linarith [hx.1]) (by linarith [hx.2]), K_five,
      aux_cf_sqrt_two_pow_five, add_comm δ x]
    ring
  rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_sub,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_sin_cube,
    integral_J3 hδ ha hab hbδ]
  · ring
  · exact (aux_cf_ii_sin_cube a b).const_mul _
  · exact (aux_cf_ii_J3 hδ ha hab hbδ).const_mul _

/-- The `gcap` piece with `π/4 ≤ x ≤ p`: integrand `K (1/sin²x − sin³x / sin⁵(x+δ))`. -/
private lemma aux_cf_g_hi {a b δ : ℝ} (hδ : 0 < δ) (ha : π / 4 ≤ a) (hab : a ≤ b)
    (hbδ : b + δ ≤ π / 2) :
    ∫ x in a..b, gcap 5 x (δ + x) * sin x ^ 3 = 16 / 15 * (J2 a b - J3 a b δ) := by
  have hpi := Real.pi_pos
  have heq : Set.EqOn (fun x => gcap 5 x (δ + x) * sin x ^ 3)
      (fun x => 16 / 15 * (1 / sin x ^ 2) - 16 / 15 * (sin x ^ 3 / sin (x + δ) ^ 5))
      (Set.uIcc a b) := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    simp only
    have hs : sin x ≠ 0 := (aux_cf_sin_pos (by linarith [hx.1]) (by linarith [hx.2])).ne'
    rw [gcap_eq_of_quarter_le (by linarith [hx.1]) (by linarith) (by linarith [hx.1])
        (by linarith [hx.2]),
      cscCap_eq_inv_sin (by linarith [hx.1]) (by linarith [hx.2]), K_five, add_comm δ x]
    field_simp
  rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_sub,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_inv_sin_sq (by linarith) hab (by linarith), integral_J3 hδ (by linarith) hab hbδ]
  · ring
  · exact (aux_cf_ii_inv_sin_sq (by linarith) hab (by linarith)).const_mul _
  · exact (aux_cf_ii_J3 hδ (by linarith) hab hbδ).const_mul _

/-- The `fcap` piece on `[0, π/4]`: integrand `(4√2 K − 2) sin³x`. -/
private lemma aux_cf_f_lo {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ π / 4) :
    ∫ x in a..b, fcap 5 x * sin x ^ 3 = (4 * √2 * (16 / 15) - 2) * J1 a b := by
  have heq : Set.EqOn (fun x => fcap 5 x * sin x ^ 3)
      (fun x => (4 * √2 * (16 / 15) - 2) * sin x ^ 3) (Set.uIcc a b) := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    simp only
    rw [fcap, cscCap_eq_sqrt_two (by linarith [hx.1]) (by linarith [hx.2]), K_five,
      aux_cf_sqrt_two_pow_five]
    ring
  rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const_mul, integral_sin_cube]

/-- The `fcap` piece on `[π/4, π/2]`: integrand `K / sin²x − 2 sin³x`. -/
private lemma aux_cf_f_hi {a b : ℝ} (ha : π / 4 ≤ a) (hab : a ≤ b) (hb : b ≤ π / 2) :
    ∫ x in a..b, fcap 5 x * sin x ^ 3 = 16 / 15 * J2 a b - 2 * J1 a b := by
  have hpi := Real.pi_pos
  have heq : Set.EqOn (fun x => fcap 5 x * sin x ^ 3)
      (fun x => 16 / 15 * (1 / sin x ^ 2) - 2 * sin x ^ 3) (Set.uIcc a b) := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    simp only
    have hs : sin x ≠ 0 := (aux_cf_sin_pos (by linarith [hx.1]) (by linarith [hx.2])).ne'
    rw [fcap, cscCap_eq_inv_sin (by linarith [hx.1]) (by linarith [hx.2]), K_five]
    field_simp
  rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_sub,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_inv_sin_sq (by linarith) hab (by linarith), integral_sin_cube]
  · exact (aux_cf_ii_inv_sin_sq (by linarith) hab hb).const_mul _
  · exact (aux_cf_ii_sin_cube a b).const_mul _

theorem Psi1_eq_cf {x₁ : ℝ} (h0 : 0 ≤ x₁) (h1 : x₁ < π / 2) : Psi1 5 x₁ = Psi1cf x₁ := by
  have hpi := Real.pi_pos
  have hδ : 0 < π / 2 - x₁ := by linarith
  unfold Psi1 Psi1cf
  rw [show (5 : ℕ) - 2 = 3 from rfl]
  split_ifs with hq
  · -- `x₁ ≤ π/4`: no hole; split the `fcap` integral at `π/4`.
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := π / 4)
        (intervalIntegrable_fcap_sin_cube h0 hq (by linarith))
        (intervalIntegrable_fcap_sin_cube (by linarith) (by linarith) le_rfl),
      aux_cf_g_lo hδ le_rfl h0 hq (by linarith) (by linarith), aux_cf_f_lo h0 hq,
      aux_cf_f_hi le_rfl (by linarith) le_rfl]
    · ring
    · exact le_rfl
  · -- `π/4 < x₁`: hole `[0, x₁ − π/4]`; split the `gcap` integral there and at `π/4`.
    replace hq : π / 4 < x₁ := not_le.mp hq
    have hg : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ π / 2 →
        IntervalIntegrable (fun x => gcap 5 x (π / 2 - x₁ + x) * sin x ^ 3) volume a b :=
      fun ha hab hb => intervalIntegrable_gcap_sin_cube h0 h1.le ha hab hb
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := π / 4)
        (hg le_rfl (by linarith) (by linarith)) (hg (by linarith) hq.le h1.le),
      ← intervalIntegral.integral_add_adjacent_intervals (b := x₁ - π / 4)
        (hg le_rfl (by linarith) (by linarith)) (hg (by linarith) (by linarith) (by linarith)),
      aux_cf_g_zero hδ.le le_rfl (by linarith) (by linarith),
      aux_cf_g_lo hδ (by linarith) (by linarith) le_rfl (by linarith) (by linarith),
      aux_cf_g_hi hδ le_rfl hq.le (by linarith),
      aux_cf_f_hi hq.le h1.le le_rfl]
    simp only [J3]
    ring

end Sausage.Cert
