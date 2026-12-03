module

public import SausageLean.Cert1D.PhiClosed
public import SausageLean.AllD.Constants

@[expose] public section

/-!
# `Φ_d > 0` on `(π/4, π/2]` for every `d ≥ 4`

The paper's proof, transcribed. For `π/4 < R ≤ π/2` the closed form of `Φ_d`
(`Sausage.Cert1D.phi_integral_eq`) loses its `C_d(R − π/2)` and `max{0, −cos R}^{d−1}` terms, and
with `x = R − π/4 ∈ (0, π/4]` (so `sin R − cos R = √2 sin x`)

`Z_d Φ_d(R) = (√2 sin x)^{d−1}/((d − 1) sin R) − T_d ∫_0^x sin^{d−2}`.

The integral is at most `sin^{d−1}x/((d − 1) cos x)` (`cos t ≥ cos x` on `[0, x]` against the
exact `∫_0^x sin^{d−2} cos = sin^{d−1}x/(d − 1)`), hence at most `√2 sin^{d−1}x/(d − 1)`; and
`sin R ≤ 1`. So `Φ_d(R) > 0` once `√2^{d−2} > T_d`, i.e. `2^{d−2} > T_d²`, which follows from
`T_d² ≤ 2(d + 1)/π` (`T_sq_le`) and `π 2^{d−2} > 2(d + 1)` for `d ≥ 4`.
-/

open Real Sausage MeasureTheory Set

noncomputable section

namespace Sausage.AllD

/-- `∫_0^x sin^n ≤ sin^{n+1} x/((n + 1) cos x)` for `0 ≤ x < π/2` (the bound on `Z_d C_d(x)` in
the proof). -/
theorem integral_sin_pow_le_div_cos (n : ℕ) {x : ℝ} (h0 : 0 ≤ x) (h1 : x < π / 2) :
    ∫ t in (0 : ℝ)..x, sin t ^ n ≤ sin x ^ (n + 1) / (((n : ℝ) + 1) * cos x) := by
  have hcx : 0 < cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h1⟩
  have hmono : ∫ t in (0 : ℝ)..x, sin t ^ n ≤ ∫ t in (0 : ℝ)..x, sin t ^ n * cos t / cos x := by
    refine intervalIntegral.integral_mono_on h0
      ((by fun_prop : Continuous fun t => sin t ^ n).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun t => sin t ^ n * cos t / cos x).intervalIntegrable _ _)
      fun t ht => ?_
    have hs : 0 ≤ sin t ^ n :=
      pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2, Real.pi_pos])) n
    have hc : cos x ≤ cos t :=
      Real.cos_le_cos_of_nonneg_of_le_pi ht.1 (by linarith [Real.pi_pos]) ht.2
    rw [le_div_iff₀ hcx]
    exact mul_le_mul_of_nonneg_left hc hs
  rw [intervalIntegral.integral_div, integral_sin_pow_mul_cos, div_div] at hmono
  exact hmono

/-- `π 2^n > 2(n + 3)` for `n ≥ 2` (the `d = n + 2 ≥ 4` step of the proof). -/
private lemma aux_pl_pow_gt {n : ℕ} (hn : 2 ≤ n) : 2 * ((n : ℝ) + 3) < π * 2 ^ n := by
  have hpow : (n : ℝ) + 2 ≤ 2 ^ n := by
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ k hk ih => rw [pow_succ]; push_cast; linarith
  have hpi := Real.pi_gt_three
  nlinarith

/-- **`Φ_d > 0` on `(π/4, π/2]`**: "For every `d ≥ 4`, `Φ_d > 0` on `(π/4, π/2]`"; the same
statement as `Sausage.AllD.Phi_pos_left` of the full formalization. -/
theorem Phi_pos_left_aux {d : ℕ} (hd : 4 ≤ d) {R : ℝ} (h1 : π / 4 < R) (h2 : R ≤ π / 2) :
    0 < Phi d R := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := ⟨d - 2, by omega⟩
  have hn : 2 ≤ n := by omega
  have hpi := Real.pi_pos
  set x := R - π / 4 with hxdef
  have hx0 : 0 < x := by linarith
  have hx1 : x ≤ π / 4 := by linarith
  have hsx : 0 < sin x := Real.sin_pos_of_pos_of_lt_pi hx0 (by linarith)
  have hcx : √2 / 2 ≤ cos x := by
    rw [← Real.cos_pi_div_four]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hx0.le (by linarith) hx1
  have hsR : 0 < sin R := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsR1 : sin R ≤ 1 := Real.sin_le_one R
  have hs2 : (0 : ℝ) < √2 := by positivity
  have hs2sq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set N := Cert1D.Jsin n 0 π with hN
  have hN0 : 0 < N := Cert1D.Jsin_pi_pos n
  set J := Cert1D.Jsin n 0 x with hJ
  -- The closed form at `π/4 < R ≤ π/2`.
  have hclamp1 : capClamp (n + 2) (R - π / 4) = J / N := by
    unfold capClamp
    rw [min_eq_right (by linarith), max_eq_right hx0.le, Cert1D.capMeasure_eq_Jsin,
      show n + 2 - 2 = n by omega]
  have hclamp2 : capClamp (n + 2) (R - π / 2) = 0 := by
    unfold capClamp
    rw [min_eq_right (by linarith), max_eq_left (by linarith), capMeasure_zero]
  have hJ3 : Cert1D.J3n (n + 2) (max 0 (R - π / 2)) (R - π / 4) (π - R) =
      (√2 * sin x) ^ (n + 1) / (((n : ℝ) + 1) * sin R) := by
    rw [max_eq_left (by linarith)]
    unfold Cert1D.J3n
    rw [show R - π / 4 + (π - R) = π - π / 4 by ring, Real.sin_pi_sub, Real.sin_pi_div_four,
      Real.sin_pi_sub, Real.sin_zero, zero_div, show n + 2 - 1 = n + 1 by omega,
      zero_pow (by omega), sub_zero, ← hxdef]
    congr 1
    · congr 1
      field_simp
      rw [hs2sq]
    · push_cast; ring
  have hPhi : Phi (n + 2) R = ((√2 * sin x) ^ (n + 1) / (((n : ℝ) + 1) * sin R) -
      T (n + 2) * J) / N := by
    unfold Phi
    rw [Cert1D.phi_integral_eq (by omega) h1.le (by linarith), hclamp1, hclamp2, hJ3,
      show n + 2 - 2 = n by omega, ← hN]
    field_simp
    ring
  rw [hPhi]
  refine div_pos (sub_pos.2 ?_) hN0
  -- `T J ≤ T √2 sin^{n+1} x/(n + 1) < √2^{n+1} sin^{n+1} x/(n + 1)`
  -- `  ≤ (√2 sin x)^{n+1}/((n + 1) sin R)`
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hT := T_pos (n + 2)
  have hsp : 0 < sin x ^ (n + 1) := pow_pos hsx _
  have hJle : J ≤ √2 * sin x ^ (n + 1) / ((n : ℝ) + 1) := by
    have h := integral_sin_pow_le_div_cos n hx0.le (by linarith)
    rw [Cert1D.integral_sin_pow_eq_Jsin] at h
    refine h.trans ?_
    have hcx0 : 0 < cos x := by linarith
    rw [div_le_div_iff₀ (by positivity) hn1]
    have : 1 ≤ √2 * cos x := by nlinarith
    have hw : (0 : ℝ) ≤ sin x ^ (n + 1) * ((n : ℝ) + 1) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left this hw]
  -- `T_d < √2^n`: `T_d² ≤ 2(n + 3)/π < 2^n = (√2^n)²`
  have hTlt : T (n + 2) < √2 ^ n := by
    have hsq := T_sq_le (d := n + 2) (by omega)
    have hgt := aux_pl_pow_gt hn
    have h2n : (√2 ^ n) ^ 2 = 2 ^ n := by rw [← pow_mul, mul_comm, pow_mul, hs2sq]
    have : T (n + 2) ^ 2 < (√2 ^ n) ^ 2 := by
      rw [h2n]
      refine hsq.trans_lt ?_
      rw [div_lt_iff₀ hpi]
      push_cast
      linarith
    exact (pow_lt_pow_iff_left₀ hT.le (by positivity) two_ne_zero).1 this
  calc T (n + 2) * J ≤ T (n + 2) * (√2 * sin x ^ (n + 1) / ((n : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hJle hT.le
    _ < √2 ^ n * (√2 * sin x ^ (n + 1) / ((n : ℝ) + 1)) :=
        mul_lt_mul_of_pos_right hTlt (by positivity)
    _ = (√2 * sin x) ^ (n + 1) / ((n : ℝ) + 1) := by rw [mul_pow, pow_succ]; ring
    _ ≤ (√2 * sin x) ^ (n + 1) / (((n : ℝ) + 1) * sin R) := by
        rw [div_le_div_iff₀ hn1 (by positivity)]
        exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)

end Sausage.AllD
