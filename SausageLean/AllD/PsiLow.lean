module

public import SausageLean.Cert1D.Psi1GenClosedForm
public import SausageLean.AllD.Constants

@[expose] public section

/-!
# `Ψ_d` on `[0, π/4]`: `Ψ_d(0) ≥ (√2 − 1) K_d/(d − 1)`, and `Ψ_d` non-decreasing

The first half of the paper's proof of `Ψ_d > 0`, transcribed. With `S(a, b) = ∫_a^b sin^{d−2}`,
the closed form of `Ψ_d` (`Sausage.Cert1D.Psi1_eq_cfG`) reads on `[0, π/4]`

`Ψ_d(x) = K_d (√2^d S(0, x) − sin^{d−1}x/((d − 1) cos x)) + (K_d √2^d − 2) S(x, π/4) + K_d
  − 2 S(π/4, π/2)`

(`psiF`), since there `J3n d 0 x (π/2 − x) = sin^{d−1}x/((d − 1) cos x)` and `∫_{π/4}^{π/2} csc² = 1`.

* **`Ψ_d(0)`.** `Ψ_d(0) = K_d √2^d S(0, π/4) + K_d − 2 S(0, π/2)`; here `2 S(0, π/2) = Z_d =
  d K_d/(d − 1)` (from `K_eq_integral_sin_pow` and Mathlib's
  `integral_sin_pow`), and `S(0, π/4) ≥ ∫_0^{π/4} sin^{d−2} cos = 2^{−(d−1)/2}/(d − 1)`; so
  `Ψ_d(0) ≥ (√2 − 1) K_d/(d − 1)` (`Psi1_zero_ge`, the second clause of the lemma, every `d ≥ 2`).
* **Monotonicity.** The paper's formula for `Ψ_d'`, with the closed form of `I_d` at
  `t = cot x ≥ 1`:
  `Ψ_d'(x) = sin^{d−2}x (2 − K_d − K_d tan²x/(d − 1)) ≥ sin^{d−2}x (2 − d K_d/(d − 1)) ≥ 0` on
  `(0, π/4)` by `K_le_two_mul_pred_div` (`d ≥ 3`); so `Ψ_d(0) ≤ Ψ_d(x)` for
  `0 ≤ x ≤ π/4` (`Psi1_zero_le_of_le_quarter`). The derivative is taken on the closed form, not
  on the parametric integral defining `Ψ_d`.
-/

open Real Sausage MeasureTheory Set

noncomputable section

namespace Sausage.AllD

/-- `∫_0^{π/2} sin^n = ∫_{π/2}^π sin^n` (the substitution `x ↦ π − x`). -/
private lemma aux_psl_half (n : ℕ) :
    ∫ x in (0 : ℝ)..(π / 2), sin x ^ n = ∫ x in (π / 2)..π, sin x ^ n := by
  have h := intervalIntegral.integral_comp_sub_left (f := fun x => sin x ^ n) (a := 0)
    (b := π / 2) π
  simp only [Real.sin_pi_sub, sub_zero, show π - π / 2 = π / 2 by ring] at h
  exact h

/-- **The product identity for `K`** in the form used here: `2 ∫_0^{π/2} sin^{d−2} = d K_d/(d − 1)`
for
`d ≥ 2` (`Z_d = ∫_0^π sin^{d−2} = 2 ∫_0^{π/2} sin^{d−2}`, and `K_d = Z_{d+2} = (d − 1) Z_d/d`). -/
theorem two_mul_integral_sin_pow_half {d : ℕ} (hd : 2 ≤ d) :
    2 * ∫ x in (0 : ℝ)..(π / 2), sin x ^ (d - 2) = (d : ℝ) / ((d : ℝ) - 1) * K d := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
  rw [Nat.add_sub_cancel]
  have hc : Continuous fun x : ℝ => sin x ^ m := by fun_prop
  have hfull : ∫ x in (0 : ℝ)..π, sin x ^ m = 2 * ∫ x in (0 : ℝ)..(π / 2), sin x ^ m := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := π / 2)
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _), ← aux_psl_half]
    ring
  have hK := K_eq_integral_sin_pow (d := m + 2) (by omega)
  rw [integral_sin_pow] at hK
  simp only [Real.sin_zero, Real.sin_pi, zero_pow (Nat.succ_ne_zero m), zero_mul, sub_zero,
    zero_div, zero_add] at hK
  rw [← hfull, hK]
  have h1 : ((m : ℝ) + 2 - 1) ≠ 0 := by
    rw [show (m : ℝ) + 2 - 1 = (m : ℝ) + 1 by ring]; positivity
  push_cast
  field_simp
  ring

/-- `Ψ_d(0) = K_d √2^d ∫_0^{π/4} sin^{d−2} + K_d − 2 ∫_0^{π/2} sin^{d−2}` (`d ≥ 2`): the closed form
at `x₁ = 0`. -/
theorem Psi1_zero_eq {d : ℕ} (hd : 2 ≤ d) :
    Psi1 d 0 = K d * √2 ^ d * (∫ x in (0 : ℝ)..(π / 4), sin x ^ (d - 2)) + K d
      - 2 * ∫ x in (0 : ℝ)..(π / 2), sin x ^ (d - 2) := by
  have hpi := Real.pi_pos
  have hc : Continuous fun x : ℝ => sin x ^ (d - 2) := by fun_prop
  have h4 : (0 : ℝ) ≤ π / 4 := by positivity
  rw [Cert1D.Psi1_eq_cfG hd le_rfl (by positivity), Cert1D.Psi1cfG]
  simp only [h4, ↓reduceIte, ← Cert1D.integral_sin_pow_eq_Jsin, intervalIntegral.integral_same]
  have hJ3 : Cert1D.J3n d 0 0 (π / 2 - 0) = 0 := by simp [Cert1D.J3n]
  rw [hJ3, J2_quarter_half, ← intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := π / 4)
    (c := π / 2) (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  ring

/-- **Second clause**: `Ψ_d(0) ≥ (√2 − 1) K_d/(d − 1)`, here for every `d ≥ 2`. -/
theorem Psi1_zero_ge {d : ℕ} (hd : 2 ≤ d) : (√2 - 1) * K d / ((d : ℝ) - 1) ≤ Psi1 d 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
  have hpi := Real.pi_pos
  have hK := K_pos (m + 2)
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  rw [Psi1_zero_eq (by omega), Nat.add_sub_cancel]
  have hhalf := two_mul_integral_sin_pow_half (d := m + 2) (by omega)
  rw [Nat.add_sub_cancel] at hhalf
  set S4 := ∫ x in (0 : ℝ)..(π / 4), sin x ^ m with hS4
  set S2 := ∫ x in (0 : ℝ)..(π / 2), sin x ^ m with hS2
  -- `S(0, π/4) ≥ ∫_0^{π/4} sin^m cos = (√2/2)^{m+1}/(m + 1)`
  have hlow : (√2 / 2) ^ (m + 1) / ((m : ℝ) + 1) ≤ S4 := by
    rw [← Real.sin_pi_div_four, ← integral_sin_pow_mul_cos, hS4]
    refine intervalIntegral.integral_mono_on (by positivity)
      ((by fun_prop : Continuous fun t => sin t ^ m * cos t).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun t => sin t ^ m).intervalIntegrable _ _) fun t ht => ?_
    exact mul_le_of_le_one_right
      (pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2])) m)
      (Real.cos_le_one t)
  -- `√2^{m+2} (√2/2)^{m+1} = √2`
  have h2 : √2 ^ (m + 2) * (√2 / 2) ^ (m + 1) = √2 := by
    have hs : √2 * (√2 / 2) = 1 := by
      rw [mul_div_assoc', Real.mul_self_sqrt (by norm_num)]; norm_num
    calc √2 ^ (m + 2) * (√2 / 2) ^ (m + 1) = (√2 * (√2 / 2)) ^ (m + 1) * √2 := by ring
      _ = √2 := by rw [hs, one_pow, one_mul]
  have hX : √2 / ((m : ℝ) + 1) ≤ √2 ^ (m + 2) * S4 := by
    calc √2 / ((m : ℝ) + 1) = (√2 ^ (m + 2) * (√2 / 2) ^ (m + 1)) / ((m : ℝ) + 1) := by rw [h2]
      _ = √2 ^ (m + 2) * ((√2 / 2) ^ (m + 1) / ((m : ℝ) + 1)) := by ring
      _ ≤ √2 ^ (m + 2) * S4 := mul_le_mul_of_nonneg_left hlow (by positivity)
  have hKX := mul_le_mul_of_nonneg_left hX hK.le
  have hh2 : 2 * S2 = K (m + 2) + K (m + 2) / ((m : ℝ) + 1) := by
    rw [hhalf]
    push_cast
    have h1 : ((m : ℝ) + 2 - 1) ≠ 0 := by
      rw [show (m : ℝ) + 2 - 1 = (m : ℝ) + 1 by ring]; positivity
    field_simp
    ring
  push_cast
  calc (√2 - 1) * K (m + 2) / ((m : ℝ) + 2 - 1)
      = K (m + 2) * (√2 / ((m : ℝ) + 1)) - K (m + 2) / ((m : ℝ) + 1) := by
        rw [show (m : ℝ) + 2 - 1 = (m : ℝ) + 1 by ring]; field_simp
    _ ≤ K (m + 2) * (√2 ^ (m + 2) * S4) - K (m + 2) / ((m : ℝ) + 1) := by linarith [hKX]
    _ = K (m + 2) * √2 ^ (m + 2) * S4 + K (m + 2) - 2 * S2 := by rw [hh2]; ring

/-- The closed form of `Ψ_d` on `[0, π/4]` (`Psi1_eq_psiF`). -/
def psiF (d : ℕ) (x : ℝ) : ℝ :=
  K d * (√2 ^ d * (∫ t in (0 : ℝ)..x, sin t ^ (d - 2)) - sin x ^ (d - 1) / (((d : ℝ) - 1) * cos x))
    + (K d * √2 ^ d - 2) * (∫ t in x..(π / 4), sin t ^ (d - 2)) + K d
    - 2 * ∫ t in (π / 4)..(π / 2), sin t ^ (d - 2)

/-- `Ψ_d = psiF d` on `[0, π/4]` (`d ≥ 2`): the first branch of `Psi1cfG`, with
`J3n d 0 x (π/2 − x) = sin^{d−1}x/((d − 1) cos x)` and `∫_{π/4}^{π/2} csc² = 1`. -/
theorem Psi1_eq_psiF {d : ℕ} (hd : 2 ≤ d) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ π / 4) :
    Psi1 d x = psiF d x := by
  have hpi := Real.pi_pos
  rw [Cert1D.Psi1_eq_cfG hd h0 (by linarith), Cert1D.Psi1cfG, psiF]
  simp only [h1, ↓reduceIte, ← Cert1D.integral_sin_pow_eq_Jsin]
  have hJ3 : Cert1D.J3n d 0 x (π / 2 - x) = sin x ^ (d - 1) / (((d : ℝ) - 1) * cos x) := by
    rw [Cert1D.J3n, show x + (π / 2 - x) = π / 2 by ring, Real.sin_pi_div_two, div_one, zero_add,
      Real.sin_zero, zero_div, zero_pow (by omega), sub_zero, Real.sin_pi_div_two_sub]
  rw [hJ3, J2_quarter_half]
  ring

/-- **The formula for `Ψ_d'` on `[0, π/4]`**: `psiF d` has derivative
`sin^{d−2}x (2 − K_d) − K_d sin^d x/((d − 1) cos²x)` wherever `cos x ≠ 0`, i.e.
`σ(x₁)(2 − K_d − K_d tan²x₁/(d − 1))`, the paper's `Ψ_d'` at `t = cot x₁ ≥ 1` (the closed form of
`I_d` gives `I_d = K_d σ tan²x₁/(d − 1)` there). -/
theorem hasDerivAt_psiF {d : ℕ} (hd : 2 ≤ d) {x : ℝ} (hx : cos x ≠ 0) :
    HasDerivAt (psiF d)
      (sin x ^ (d - 2) * (2 - K d) - K d * sin x ^ d / (((d : ℝ) - 1) * cos x ^ 2)) x := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
  have e1 : m + 2 - 1 = m + 1 := by omega
  have hm1 : ((m : ℝ) + 2 - 1) ≠ 0 := by
    rw [show (m : ℝ) + 2 - 1 = (m : ℝ) + 1 by ring]; positivity
  have hc : Continuous fun t : ℝ => sin t ^ m := by fun_prop
  have hI1 : HasDerivAt (fun y => ∫ t in (0 : ℝ)..y, sin t ^ m) (sin x ^ m) x :=
    (hc.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hI2 : HasDerivAt (fun y => ∫ t in y..(π / 4), sin t ^ m) (-(sin x ^ m)) x :=
    intervalIntegral.integral_hasDerivAt_left (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have hQ := ((Real.hasDerivAt_sin x).pow (m + 1)).div
    ((Real.hasDerivAt_cos x).const_mul ((m : ℝ) + 2 - 1)) (mul_ne_zero hm1 hx)
  have h := ((((hI1.const_mul (√2 ^ (m + 2))).sub hQ).const_mul (K (m + 2))).add
    (hI2.const_mul (K (m + 2) * √2 ^ (m + 2) - 2))).add_const (K (m + 2)) |>.sub_const
    (2 * ∫ t in (π / 4)..(π / 2), sin t ^ m)
  convert h using 1
  · funext y
    simp only [psiF, Nat.add_sub_cancel, e1, Pi.add_apply, Pi.sub_apply, Pi.div_apply,
      Pi.pow_apply]
    push_cast
    ring
  · simp only [Nat.add_sub_cancel, Pi.pow_apply]
    push_cast
    field_simp
    ring

/-- `0 ≤ Ψ_d'` on `(0, π/4)` for `d ≥ 3`: `K_d sin^d x/((d − 1) cos²x) ≤ K_d sin^{d−2}x/(d − 1)`
(as `tan x ≤ 1`) `≤ (2 − K_d) sin^{d−2}x` (as `K_d ≤ 2(d − 1)/d`, `K_le_two_mul_pred_div`). -/
private lemma aux_psl_deriv_nonneg {d : ℕ} (hd : 3 ≤ d) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) (π / 4)) :
    0 ≤ sin y ^ (d - 2) * (2 - K d) - K d * sin y ^ d / (((d : ℝ) - 1) * cos y ^ 2) := by
  have hpi := Real.pi_pos
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
  have hy1 := hy.1
  have hy2 := hy.2
  have hs : 0 < sin y := Real.sin_pos_of_pos_of_lt_pi hy1 (by linarith)
  have hc : 0 < cos y := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsc : sin y ≤ cos y := by
    rw [← Real.sin_pi_div_two_sub]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have hK := K_pos (m + 2)
  have hKle := K_le_two_mul_pred_div (d := m + 2) hd
  have hm1 : (0 : ℝ) < (m : ℝ) + 2 - 1 := by
    rw [show (m : ℝ) + 2 - 1 = (m : ℝ) + 1 by ring]; positivity
  push_cast at hKle ⊢
  rw [sub_nonneg, div_le_iff₀ (by positivity)]
  have hsm : 0 ≤ sin y ^ m := by positivity
  have hs2 : sin y ^ 2 ≤ cos y ^ 2 := pow_le_pow_left₀ hs.le hsc 2
  have hKd : K (m + 2) ≤ (2 - K (m + 2)) * ((m : ℝ) + 2 - 1) := by
    rw [le_div_iff₀ (by positivity)] at hKle
    linarith
  calc K (m + 2) * sin y ^ (m + 2) = K (m + 2) * sin y ^ m * sin y ^ 2 := by ring
    _ ≤ K (m + 2) * sin y ^ m * cos y ^ 2 := by gcongr
    _ ≤ (2 - K (m + 2)) * ((m : ℝ) + 2 - 1) * sin y ^ m * cos y ^ 2 := by gcongr
    _ = sin y ^ m * (2 - K (m + 2)) * (((m : ℝ) + 2 - 1) * cos y ^ 2) := by ring

/-- **`Ψ_d` on `[0, π/4]`**: `Ψ_d` is non-decreasing there for `d ≥ 3`, so
`Ψ_d(0) ≤ Ψ_d(x)` for `0 ≤ x ≤ π/4`. -/
theorem Psi1_zero_le_of_le_quarter {d : ℕ} (hd : 3 ≤ d) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ π / 4) :
    Psi1 d 0 ≤ Psi1 d x := by
  have hpi := Real.pi_pos
  have hd2 : 2 ≤ d := by omega
  rw [Psi1_eq_psiF hd2 le_rfl (by positivity), Psi1_eq_psiF hd2 h0 h1]
  have hder : ∀ y ∈ Icc (0 : ℝ) (π / 4), HasDerivAt (psiF d)
      (sin y ^ (d - 2) * (2 - K d) - K d * sin y ^ d / (((d : ℝ) - 1) * cos y ^ 2)) y :=
    fun y hy => hasDerivAt_psiF hd2
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [hy.1], by linarith [hy.2]⟩).ne'
  have hmono : MonotoneOn (psiF d) (Icc 0 (π / 4)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun y hy => (hder y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hder y (interior_subset hy)).differentiableAt.differentiableWithinAt)
      fun y hy => ?_
    rw [interior_Icc] at hy
    rw [(hder y (Ioo_subset_Icc_self hy)).deriv]
    exact aux_psl_deriv_nonneg hd hy
  exact hmono ⟨le_rfl, by positivity⟩ ⟨h0, h1⟩ h0

end Sausage.AllD
