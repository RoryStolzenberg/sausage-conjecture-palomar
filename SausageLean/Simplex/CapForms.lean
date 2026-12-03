module

public import SausageLean.Small.DPRow
public import SausageLean.Small.DPRowFW

@[expose] public section

/-!
# `C_n` in closed form for `n = 2, 3`, and the reduction step up to `n = 13`

`capMeasure n x = ∫_0^x sin^{n−2} / ∫_0^π sin^{n−2}` (the cap-volume formulas). The forms for
`n = 4` (`capMeasure_four`, `Small/DPRowFW.lean`) and `n = 5, 6, 7` (`capMeasure_five/six/seven`,
`Small/DPRow.lean`) exist; the simplex recursion descends to `n = 2` (and to `S^0`, `n = 1`, where
there is no `C_n`), so `C_2 = x/π` and `C_3 = (1 − cos x)/2` are added here. For `8 ≤ n ≤ 13` (the
cells at `d ∈ [8, 13]`) `C_n` is reached from `C_6`/`C_7` by the reduction formula
`C_{k+4} = C_{k+2} − cos x sin^{k+1} x / ((k+1) ∫_0^π sin^k)` (`capMeasure_step`, from Mathlib's
`integral_sin_pow`).
-/

namespace Sausage.Simplex

open Real

theorem capMeasure_two (x : ℝ) : capMeasure 2 x = x / π := by
  simp [capMeasure]

theorem capMeasure_three (x : ℝ) : capMeasure 3 x = (1 - cos x) / 2 := by
  simp [capMeasure, integral_sin]
  ring

/-- `C_n(b) − C_n(a) = ∫_a^b C_n′`, `C_n′ = capDensity n`. -/
theorem capMeasure_sub_eq_integral (n : ℕ) (a b : ℝ) :
    capMeasure n b - capMeasure n a = ∫ x in a..b, capDensity n x := by
  unfold capMeasure capDensity
  rw [intervalIntegral.integral_div, ← sub_div]
  congr 1
  exact intervalIntegral.integral_interval_sub_left (f := fun t => sin t ^ (n - 2))
    ((Real.continuous_sin.pow _).intervalIntegrable _ _)
    ((Real.continuous_sin.pow _).intervalIntegrable _ _)

/-- `∫_0^π sin^{k+2} = (k+1)/(k+2) ∫_0^π sin^k`. -/
theorem Zsin_step (k : ℕ) :
    ∫ x in (0 : ℝ)..π, sin x ^ (k + 2) = (k + 1) / (k + 2) * ∫ x in (0 : ℝ)..π, sin x ^ k := by
  rw [integral_sin_pow]; simp

theorem Zsin_four : ∫ x in (0 : ℝ)..π, sin x ^ 4 = 3 * π / 8 := by
  have := Sausage.Small.DP.Z_six; simpa using this
theorem Zsin_five : ∫ x in (0 : ℝ)..π, sin x ^ 5 = 16 / 15 := by
  have := Sausage.Small.DP.Z_seven; simpa using this
theorem Zsin_six : ∫ x in (0 : ℝ)..π, sin x ^ 6 = 5 * π / 16 := by
  rw [Zsin_step 4, Zsin_four]; push_cast; ring
theorem Zsin_seven : ∫ x in (0 : ℝ)..π, sin x ^ 7 = 32 / 35 := by
  rw [Zsin_step 5, Zsin_five]; push_cast; ring
theorem Zsin_eight : ∫ x in (0 : ℝ)..π, sin x ^ 8 = 35 * π / 128 := by
  rw [Zsin_step 6, Zsin_six]; push_cast; ring
theorem Zsin_nine : ∫ x in (0 : ℝ)..π, sin x ^ 9 = 256 / 315 := by
  rw [Zsin_step 7, Zsin_seven]; push_cast; ring

/-- **The step of the reduction formula**: `C_{k+4} = C_{k+2} − cos x sin^{k+1} x / ((k+1) Z_k)`,
`Z_k = ∫_0^π sin^k` (Mathlib's `integral_sin_pow` at both ends of `[0, x]` and `[0, π]`). -/
theorem capMeasure_step (k : ℕ) (x : ℝ) :
    capMeasure (k + 4) x = capMeasure (k + 2) x -
      cos x * sin x ^ (k + 1) / ((k + 1) * ∫ t in (0 : ℝ)..π, sin t ^ k) := by
  unfold capMeasure
  rw [show k + 4 - 2 = k + 2 by omega, show k + 2 - 2 = k by omega, integral_sin_pow, Zsin_step k]
  have hZ : 0 < ∫ t in (0 : ℝ)..π, sin t ^ k := _root_.integral_sin_pow_pos k
  simp only [sin_zero, cos_zero, zero_pow (Nat.succ_ne_zero k), zero_mul, zero_sub]
  field_simp
  ring

theorem capMeasure_eight (x : ℝ) :
    capMeasure 8 x = capMeasure 6 x - cos x * sin x ^ 5 * 8 / (15 * π) := by
  rw [capMeasure_step 4, Zsin_four]; push_cast; field_simp; ring
theorem capMeasure_nine (x : ℝ) :
    capMeasure 9 x = capMeasure 7 x - cos x * sin x ^ 6 * 5 / 32 := by
  rw [capMeasure_step 5, Zsin_five]; push_cast; field_simp; ring
theorem capMeasure_ten (x : ℝ) :
    capMeasure 10 x = capMeasure 8 x - cos x * sin x ^ 7 * 16 / (35 * π) := by
  rw [capMeasure_step 6, Zsin_six]; push_cast; field_simp; ring
theorem capMeasure_eleven (x : ℝ) :
    capMeasure 11 x = capMeasure 9 x - cos x * sin x ^ 8 * 35 / 256 := by
  rw [capMeasure_step 7, Zsin_seven]; push_cast; field_simp; ring
theorem capMeasure_twelve (x : ℝ) :
    capMeasure 12 x = capMeasure 10 x - cos x * sin x ^ 9 * 128 / (315 * π) := by
  rw [capMeasure_step 8, Zsin_eight]; push_cast; field_simp; ring
theorem capMeasure_thirteen (x : ℝ) :
    capMeasure 13 x = capMeasure 11 x - cos x * sin x ^ 10 * 63 / 512 := by
  rw [capMeasure_step 9, Zsin_nine]; push_cast; field_simp; ring

end Sausage.Simplex
