module

public import SausageLean.Cert1D.Psi1GenIntegrals

@[expose] public section

/-!
# `Psi1 d x₁ = Psi1cfG d x₁` on `[0, π/2)`, `d ≥ 2`

Generalises `Cert/Psi1ClosedForm.lean` (`d = 5`), whose proof is the template: every step there is
already generic in `d` except where `5` is spelled out (`sin x ^ 3`, `K_five`, `√2 ^ 5 = 4√2`,
`J1`, `J3`).

Proof plan (as `Cert/Psi1ClosedForm.lean`). Write `δ = π/2 − x₁ > 0`, `p(x) = δ + x`,
`s = sin^{d−2}`. Split `Psi1 d x₁ = ∫_0^{x₁} gcap d x (π/2 − x₁ + x) s + ∫_{x₁}^{π/2} fcap d x s`
with `intervalIntegral.integral_add_adjacent_intervals` (integrability from
`Psi1GenIntegrals.lean`) at `π/4` and at the hole `a_h = x₁ − π/4` (second branch), and rewrite
each piece by `intervalIntegral.integral_congr` on `uIcc` using (all from `Cert/Psi1Pieces.lean`,
stated for every `d`):
* `x ≤ p ≤ π/4` (`x ∈ [0, a_h]`): `gcap_eq_zero_of_le_quarter`;
* `π/4 ≤ p ≤ π/2`: `gcap_eq_of_quarter_le`, then `cscCap_eq_sqrt_two` (`x ≤ π/4`) or
  `cscCap_eq_inv_sin` (`x ≥ π/4`); note `(1/sin x)^d · sin^{d−2} x = 1/sin² x` and
  `(1/sin p)^d · sin^{d−2} x = sin^{d−2} x / sin^d p` (`d ≥ 2`; `field_simp` after writing
  `d = m + 2`, or `pow_sub`-style rewriting);
* `fcap d x · s = (K d √2^d − 2) sin^{d−2} x` on `[0, π/4]`, `= K d / sin² x − 2 sin^{d−2} x` on
  `[π/4, π/2]`;
then `integral_sin_pow_eq_Jsin`, `integral_inv_sin_sq` (`Cert/Psi1Integrals.lean`),
`integral_J3n`, and `ring`. In the first branch (`x₁ ≤ π/4`) `a_h = 0` and `p ≥ δ ≥ π/4` on all
of `[0, x₁]`. `K d` stays symbolic throughout (no `K_five`).
-/

open Real Sausage MeasureTheory

namespace Sausage.Cert1D

open Sausage.Cert

private lemma aux_cf_sin_pos {y : ℝ} (h0 : 0 < y) (h1 : y ≤ π / 2) : 0 < sin y :=
  Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])

private lemma aux_cf_ii_sin_pow (n : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun x => sin x ^ n) volume a b :=
  (Real.continuous_sin.pow n).intervalIntegrable a b

private lemma aux_cf_ii_inv_sin_sq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ π / 2) :
    IntervalIntegrable (fun x => 1 / sin x ^ 2) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hab]
  apply ContinuousOn.div continuousOn_const (Real.continuous_sin.pow 2).continuousOn
  intro x hx
  exact pow_ne_zero _ (aux_cf_sin_pos (by linarith [hx.1]) (by linarith [hx.2])).ne'

private lemma aux_cf_ii_J3n (d : ℕ) {a b δ : ℝ} (hδ : 0 < δ) (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b + δ ≤ π / 2) :
    IntervalIntegrable (fun x => sin x ^ (d - 2) / sin (x + δ) ^ d) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hab]
  apply ContinuousOn.div (by fun_prop) (by fun_prop)
  intro x hx
  exact pow_ne_zero _ (aux_cf_sin_pos (by linarith [hx.1]) (by linarith [hx.2])).ne'

/-- `(1/s)^d · s^{d−2} = 1/s²` for `s ≠ 0`, `d ≥ 2`. -/
private lemma aux_cf_inv_pow_mul {d : ℕ} (hd : 2 ≤ d) {s : ℝ} (hs : s ≠ 0) :
    (1 / s) ^ d * s ^ (d - 2) = 1 / s ^ 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
  rw [Nat.add_sub_cancel, one_div_pow, pow_add]
  have hm : s ^ m ≠ 0 := pow_ne_zero _ hs
  field_simp

/-- The `gcap` piece in the hole: `p = δ + x ≤ π/4`, so the integrand vanishes. -/
private lemma aux_cf_g_zero (d : ℕ) {a b δ : ℝ} (hδ : 0 ≤ δ) (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b + δ ≤ π / 4) :
    ∫ x in a..b, gcap d x (δ + x) * sin x ^ (d - 2) = 0 := by
  have heq : Set.EqOn (fun x => gcap d x (δ + x) * sin x ^ (d - 2)) (fun _ => (0 : ℝ))
      (Set.uIcc a b) := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    simp only
    rw [gcap_eq_zero_of_le_quarter (by linarith [hx.1]) (by linarith) (by linarith [hx.2]),
      zero_mul]
  rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_zero]

/-- The `gcap` piece with `x ≤ π/4 ≤ p`: integrand
`K (√2^d sin^{d−2}x − sin^{d−2}x / sin^d(x+δ))`. -/
private lemma aux_cf_g_lo {d : ℕ} (hd : 2 ≤ d) {a b δ : ℝ} (hδ : 0 < δ) (ha : 0 ≤ a)
    (hab : a ≤ b) (hb4 : b ≤ π / 4) (haδ : π / 4 ≤ a + δ) (hbδ : b + δ ≤ π / 2) :
    ∫ x in a..b, gcap d x (δ + x) * sin x ^ (d - 2)
      = K d * (√2 ^ d * Jsin (d - 2) a b - J3n d a b δ) := by
  have heq : Set.EqOn (fun x => gcap d x (δ + x) * sin x ^ (d - 2))
      (fun x => K d * √2 ^ d * sin x ^ (d - 2)
        - K d * (sin x ^ (d - 2) / sin (x + δ) ^ d))
      (Set.uIcc a b) := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    simp only
    rw [gcap_eq_of_quarter_le (by linarith [hx.1]) (by linarith) (by linarith [hx.1])
        (by linarith [hx.2]),
      cscCap_eq_sqrt_two (by linarith [hx.1]) (by linarith [hx.2]), add_comm δ x,
      one_div_pow]
    ring
  rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_sub,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_sin_pow_eq_Jsin, integral_J3n hd hδ ha hab hbδ]
  · ring
  · exact (aux_cf_ii_sin_pow _ a b).const_mul _
  · exact (aux_cf_ii_J3n d hδ ha hab hbδ).const_mul _

/-- The `gcap` piece with `π/4 ≤ x ≤ p`: integrand `K (1/sin²x − sin^{d−2}x / sin^d(x+δ))`. -/
private lemma aux_cf_g_hi {d : ℕ} (hd : 2 ≤ d) {a b δ : ℝ} (hδ : 0 < δ) (ha : π / 4 ≤ a)
    (hab : a ≤ b) (hbδ : b + δ ≤ π / 2) :
    ∫ x in a..b, gcap d x (δ + x) * sin x ^ (d - 2) = K d * (J2 a b - J3n d a b δ) := by
  have hpi := Real.pi_pos
  have heq : Set.EqOn (fun x => gcap d x (δ + x) * sin x ^ (d - 2))
      (fun x => K d * (1 / sin x ^ 2) - K d * (sin x ^ (d - 2) / sin (x + δ) ^ d))
      (Set.uIcc a b) := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    simp only
    have hs : sin x ≠ 0 := (aux_cf_sin_pos (by linarith [hx.1]) (by linarith [hx.2])).ne'
    rw [gcap_eq_of_quarter_le (by linarith [hx.1]) (by linarith) (by linarith [hx.1])
        (by linarith [hx.2]),
      cscCap_eq_inv_sin (by linarith [hx.1]) (by linarith [hx.2]), add_comm δ x,
      ← aux_cf_inv_pow_mul hd hs]
    ring
  rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_sub,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_inv_sin_sq (by linarith) hab (by linarith), integral_J3n hd hδ (by linarith) hab hbδ]
  · ring
  · exact (aux_cf_ii_inv_sin_sq (by linarith) hab (by linarith)).const_mul _
  · exact (aux_cf_ii_J3n d hδ (by linarith) hab hbδ).const_mul _

/-- The `fcap` piece on `[0, π/4]`: integrand `(K √2^d − 2) sin^{d−2}x`. -/
private lemma aux_cf_f_lo (d : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ π / 4) :
    ∫ x in a..b, fcap d x * sin x ^ (d - 2) = (K d * √2 ^ d - 2) * Jsin (d - 2) a b := by
  have heq : Set.EqOn (fun x => fcap d x * sin x ^ (d - 2))
      (fun x => (K d * √2 ^ d - 2) * sin x ^ (d - 2)) (Set.uIcc a b) := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    simp only
    rw [fcap, cscCap_eq_sqrt_two (by linarith [hx.1]) (by linarith [hx.2])]
  rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const_mul,
    integral_sin_pow_eq_Jsin]

/-- The `fcap` piece on `[π/4, π/2]`: integrand `K / sin²x − 2 sin^{d−2}x`. -/
private lemma aux_cf_f_hi {d : ℕ} (hd : 2 ≤ d) {a b : ℝ} (ha : π / 4 ≤ a) (hab : a ≤ b)
    (hb : b ≤ π / 2) :
    ∫ x in a..b, fcap d x * sin x ^ (d - 2) = K d * J2 a b - 2 * Jsin (d - 2) a b := by
  have hpi := Real.pi_pos
  have heq : Set.EqOn (fun x => fcap d x * sin x ^ (d - 2))
      (fun x => K d * (1 / sin x ^ 2) - 2 * sin x ^ (d - 2)) (Set.uIcc a b) := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    simp only
    have hs : sin x ≠ 0 := (aux_cf_sin_pos (by linarith [hx.1]) (by linarith [hx.2])).ne'
    rw [fcap, cscCap_eq_inv_sin (by linarith [hx.1]) (by linarith [hx.2]), sub_mul, mul_assoc,
      aux_cf_inv_pow_mul hd hs]
  rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_sub,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_inv_sin_sq (by linarith) hab (by linarith), integral_sin_pow_eq_Jsin]
  · exact (aux_cf_ii_inv_sin_sq (by linarith) hab hb).const_mul _
  · exact (aux_cf_ii_sin_pow _ a b).const_mul _

/-- **The closed form of `Psi1 d` on `[0, π/2)`**, `d ≥ 2`. -/
theorem Psi1_eq_cfG {d : ℕ} (hd : 2 ≤ d) {x₁ : ℝ} (h0 : 0 ≤ x₁) (h1 : x₁ < π / 2) :
    Psi1 d x₁ = Psi1cfG d x₁ := by
  have hpi := Real.pi_pos
  have hδ : 0 < π / 2 - x₁ := by linarith
  unfold Psi1 Psi1cfG
  split_ifs with hq
  · -- `x₁ ≤ π/4`: no hole; split the `fcap` integral at `π/4`.
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := π / 4)
        (intervalIntegrable_fcap_sin_pow d h0 hq (by linarith))
        (intervalIntegrable_fcap_sin_pow d (by linarith) (by linarith) le_rfl),
      aux_cf_g_lo hd hδ le_rfl h0 hq (by linarith) (by linarith), aux_cf_f_lo d h0 hq,
      aux_cf_f_hi hd le_rfl (by linarith) le_rfl]
    · ring
    · exact le_rfl
  · -- `π/4 < x₁`: hole `[0, x₁ − π/4]`; split the `gcap` integral there and at `π/4`.
    replace hq : π / 4 < x₁ := not_le.mp hq
    have hg : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ π / 2 →
        IntervalIntegrable (fun x => gcap d x (π / 2 - x₁ + x) * sin x ^ (d - 2)) volume a b :=
      fun ha hab hb => intervalIntegrable_gcap_sin_pow d h0 h1.le ha hab hb
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := π / 4)
        (hg le_rfl (by linarith) (by linarith)) (hg (by linarith) hq.le h1.le),
      ← intervalIntegral.integral_add_adjacent_intervals (b := x₁ - π / 4)
        (hg le_rfl (by linarith) (by linarith)) (hg (by linarith) (by linarith) (by linarith)),
      aux_cf_g_zero d hδ.le le_rfl (by linarith) (by linarith),
      aux_cf_g_lo hd hδ (by linarith) (by linarith) le_rfl (by linarith) (by linarith),
      aux_cf_g_hi hd hδ le_rfl hq.le (by linarith),
      aux_cf_f_hi hd hq.le h1.le le_rfl]
    simp only [J3n]
    ring

#print axioms Psi1_eq_cfG

end Sausage.Cert1D
