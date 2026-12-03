module

public import SausageLean.Analytic
public import SausageLean.Cert.Psi1Defs

@[expose] public section

/-!
# Bounds on `K_d`: `(d + 2) K_d > 4`, and `K_d ≤ 2(d − 1)/d` for `d ≥ 3`

The paper's lemma on the constants `K_d` reads, in this part: "`(d+2)K_d > 4`, and for `d ≥ 3`,
`K_d ≤ 2(d−1)/d`" (its standing range is "every `d ≥ 2`"). Both halves come from the two-sided bound
`2π/(d+1) ≤ K_d² ≤ 2π/d`, which is the product identity `K_{d−1} K_d = 2π/d` (`K_mul_succ`)
together with the monotonicity of `K` (`K_succ_le`):

* `(d + 2)² K_d² ≥ (d + 2)² K_d K_{d+1} = 2π (d + 2)²/(d + 1) ≥ 8π > 16`, using
  `(d + 2)² ≥ 4(d + 1)`;
* `K_d² ≤ K_d K_{d−1} = 2π/d ≤ 4(d − 1)²/d²`, the last step being `π d ≤ 2(d − 1)²`, true for
  `d ≥ 4`; at `d = 3` the claim is the equality `K_3 = 4/3` (`K_three`), which this route misses
  (`3π > 8`).

The first half is proved here for every `d ≥ 1`, which contains the paper's range `d ≥ 2`
(`K_1 = 2`). `four_lt_add_two_mul_K` is stated as in the paper and is not used here.
`K_le_two_mul_pred_div` is used for `Ψ_d > 0` on `[0, π/4]`. The two-sided bound is stated too,
NON-strictly (`mul_K_sq_le`, `two_pi_le_mul_K_sq`): the strict form needs the strict monotonicity
of `K`, and no consumer here needs it.

Two calculus facts shared by the proofs of `Φ_d > 0` on `(π/4, π/2]` and of `Ψ_d > 0` close the
file: `integral_sin_pow_mul_cos` and `J2_quarter_half`.
-/

open Real

noncomputable section

namespace Sausage.AllD

/-- **The two-sided bound on `K_d²`, upper half** (non-strict): `d K_d² ≤ 2π` for `d ≥ 2`, from
`K_d² ≤ K_d K_{d−1} = 2π/d`. -/
theorem mul_K_sq_le {d : ℕ} (hd : 2 ≤ d) : (d : ℝ) * K d ^ 2 ≤ 2 * π := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := ⟨d - 2, by omega⟩
  have hp := K_mul_succ n
  have hm := K_succ_le n
  have hK2 := K_pos (n + 2)
  have hd0 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have : 2 * π = ((n : ℝ) + 2) * (K (n + 2) * K (n + 1)) := by
    rw [hp]; field_simp
  rw [this]
  push_cast
  exact mul_le_mul_of_nonneg_left (by nlinarith) hd0.le

/-- **The two-sided bound on `K_d²`, lower half** (non-strict): `2π ≤ (d + 1) K_d²` for `d ≥ 1`,
from `K_d² ≥ K_d K_{d+1} = 2π/(d + 1)`. -/
theorem two_pi_le_mul_K_sq {d : ℕ} (hd : 1 ≤ d) : 2 * π ≤ ((d : ℝ) + 1) * K d ^ 2 := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have hp := K_mul_succ n
  have hm := K_succ_le n
  have hK := K_pos (n + 1)
  have hK2 := K_pos (n + 2)
  have : 2 * π = ((n : ℝ) + 2) * (K (n + 2) * K (n + 1)) := by
    rw [hp]; field_simp
  rw [this]
  push_cast
  rw [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring]
  exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)

/-- **Lower bound**: `(d + 2) K_d > 4` (here for every `d ≥ 1`). -/
theorem four_lt_add_two_mul_K {d : ℕ} (hd : 1 ≤ d) : 4 < ((d : ℝ) + 2) * K d := by
  have h1 := two_pi_le_mul_K_sq hd
  have hK := K_pos d
  have hpi := Real.pi_gt_three
  have hd0 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  -- `((d + 2) K_d)² (d + 1) ≥ 2π (d + 2)² ≥ 8π (d + 1)`, so `((d + 2) K_d)² ≥ 8π > 16`
  have h2 : (16 : ℝ) < (((d : ℝ) + 2) * K d) ^ 2 := by
    have h3 : (((d : ℝ) + 2) * K d) ^ 2 * ((d : ℝ) + 1) ≥ ((d : ℝ) + 2) ^ 2 * (2 * π) := by
      nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg ((d : ℝ) + 2))]
    have h4 : ((d : ℝ) + 2) ^ 2 ≥ 4 * ((d : ℝ) + 1) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h4 (by positivity : (0 : ℝ) ≤ 2 * π)]
  have h5 : (0 : ℝ) < ((d : ℝ) + 2) * K d := by positivity
  nlinarith

/-- **Upper bound**: `K_d ≤ 2(d − 1)/d` for `d ≥ 3` (equality at `d = 3`). -/
theorem K_le_two_mul_pred_div {d : ℕ} (hd : 3 ≤ d) : K d ≤ 2 * ((d : ℝ) - 1) / d := by
  rcases hd.lt_or_eq with hd | rfl
  swap
  · rw [K_three]; norm_num
  have h1 := mul_K_sq_le (d := d) (by omega)
  have hK := K_pos d
  have hpi := Real.pi_lt_four
  have hd4 : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  -- `π d ≤ 2 (d − 1)²` at `d ≥ 4`, so `(d K_d)² ≤ 2π d ≤ (2 (d − 1))²`
  have h2 : ((d : ℝ) * K d) ^ 2 ≤ (2 * ((d : ℝ) - 1)) ^ 2 := by
    have h3 : π * (d : ℝ) ≤ 2 * ((d : ℝ) - 1) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h1 hd0.le]
  have h4 : (d : ℝ) * K d ≤ 2 * ((d : ℝ) - 1) :=
    (pow_le_pow_iff_left₀ (by positivity) (by linarith) two_ne_zero).1 h2
  rw [le_div_iff₀ hd0]
  linarith

/-- `∫_0^x sin^n cos = sin^{n+1} x/(n + 1)`. -/
theorem integral_sin_pow_mul_cos (n : ℕ) (x : ℝ) :
    ∫ t in (0 : ℝ)..x, sin t ^ n * cos t = sin x ^ (n + 1) / ((n : ℝ) + 1) := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) x, HasDerivAt
      (fun t => sin t ^ (n + 1) / ((n : ℝ) + 1)) (sin t ^ n * cos t) t := by
    intro t _
    have h := ((Real.hasDerivAt_sin t).pow (n + 1)).div_const ((n : ℝ) + 1)
    convert h using 1
    have : (n : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun t => sin t ^ n * cos t).intervalIntegrable _ _)]
  simp

/-- `∫_{π/4}^{π/2} csc² = cot(π/4) − cot(π/2) = 1`. -/
theorem J2_quarter_half : Cert.J2 (π / 4) (π / 2) = 1 := by
  rw [Cert.J2, Real.cos_pi_div_four, Real.sin_pi_div_four, Real.cos_pi_div_two,
    Real.sin_pi_div_two, div_self (by positivity), zero_div, sub_zero]

end Sausage.AllD
