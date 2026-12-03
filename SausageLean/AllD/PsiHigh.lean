module

public import SausageLean.Cert1D.Psi1GenClosedForm
public import SausageLean.AllD.Constants

@[expose] public section

/-!
# `Ψ_d > 0` on `[π/4, π/2)`: `Ψ_d > 0` there once `Ψ_d(π/4) > 0`

The second half of the paper's proof of `Ψ_d > 0`, transcribed with three changes of form: `R_d`
in geometric-sum form (the function), `q_d` evaluated rather than integrated (the derivative), and
a sign argument without `δ*` (the sign).

**The function.** On `[π/4, π/2)` the closed form of `Ψ_d` (`Sausage.Cert1D.Psi1_eq_cfG`) is, with
`S(a, b) = ∫_a^b sin^{d−2}`,

`Ψ_d(x) = K_d √2^d S(x − π/4, π/4) + K_d − K_d R_d(x) − 2 S(x, π/2)`   (`psiG`),

where `R_d(x) = J3n d (x − π/4) x (π/2 − x) = (sin^{d−1}x − (sin x − cos x)^{d−1})/((d − 1) cos x)`
(`J3n_eq_psiR`, `psiR_eq_quot`). The quotient is `0/0` at `x = π/2`, so `R_d` is defined by the
geometric-sum form `(1/(d − 1)) Σ_{k<d−1} sin^k x (sin x − cos x)^{d−2−k}` (`psiR`), which is a
polynomial in `sin x, cos x`; then `psiG` is continuous on all of `ℝ`, and `psiG d (π/2) = 0`
directly (`psiG_half_pi`; this is `Ψ_d(π/2) = 0` reached from the left).

**The derivative** (the paper's formula for `Ψ_d'` and closed form of `I_d`, with `δ = π/2 − x`,
`t = tan δ = cot x ≤ 1`):
`Ψ_d'(x) = sin^{d−2}x ((2 − K_d) − K_d q_d(cot x))`, `q_d(t) = d ∫_0^1 v (1 − tv)^{d−2} dv`
(`hasDerivAt_psiG`). The paper's `q_d` is strictly decreasing in `t`; here it is evaluated,
`q_d(t) = (1 − (1 − t)^{d−1}(1 + (d − 1) t))/((d − 1) t²) = (1/(d − 1)) Σ_{k<d−1} (k + 1)(1 − t)^k`
(`psiQ`, and `aux_psh_sum_identity` for `1 − (n + 1)u^n + n u^{n+1} = (1 − u)² Σ_{k<n} (k + 1) u^k`),
and the sum is visibly non-decreasing in `x` on `[π/4, π/2)` (`psiQ_mono`, as `1 − cot x` is).

**The sign** (`psiG_pos`). The paper takes `δ* = sup {δ : λ(δ) > 0}` with
`λ(δ) = K_d q_d(tan δ) − (2 − K_d)`, and uses `λ(0⁺) = (d + 2) K_d/2 − 2 > 0`. Neither is needed:
at a given `x ∈ [π/4, π/2)`, either `λ(x) > 0`, and then `λ > 0` on `[x, π/2)`, `Ψ_d' < 0` there,
and `Ψ_d(x) > Ψ_d(π/2) = 0`; or `λ(x) ≤ 0`, and then `λ ≤ 0` on `[π/4, x]`, `Ψ_d' ≥ 0` there, and
`Ψ_d(x) ≥ Ψ_d(π/4) > 0`. Only `λ` non-decreasing in `x` is used, and no hypothesis on `d` beyond
`d ≥ 2`; `Ψ_d(π/4) > 0` is the input (from the `[0, π/4]` half of the lemma, at `d ≥ 3`).
-/

open Real Sausage MeasureTheory Set

noncomputable section

namespace Sausage.AllD

/-- `R_d(x) = (1/(d − 1)) Σ_{k<d−1} sin^k x (sin x − cos x)^{d−2−k}`: the `J3n` term of the closed
form of `Ψ_d` on `[π/4, π/2)` (`J3n_eq_psiR`), in a form that is a polynomial in `sin x, cos x` and
so continuous through `x = π/2`. -/
def psiR (d : ℕ) (x : ℝ) : ℝ :=
  (∑ k ∈ Finset.range (d - 1), sin x ^ k * (sin x - cos x) ^ (d - 2 - k)) / ((d : ℝ) - 1)

/-- `Ψ_d` on `[π/4, π/2)` (`Psi1_eq_psiG`), continued to `x = π/2` where it is `0`
(`psiG_half_pi`): `K_d √2^d ∫_{x−π/4}^{π/4} sin^{d−2} + K_d − K_d R_d(x) − 2 ∫_x^{π/2} sin^{d−2}`. -/
def psiG (d : ℕ) (x : ℝ) : ℝ :=
  K d * √2 ^ d * (∫ t in (x - π / 4)..(π / 4), sin t ^ (d - 2)) + K d - K d * psiR d x
    - 2 * ∫ t in x..(π / 2), sin t ^ (d - 2)

/-- `q_d(cot x)` of the paper's proof, `q_d(t) = d ∫_0^1 v (1 − tv)^{d−2} dv`, evaluated:
`(1/(d − 1)) Σ_{k<d−1} (k + 1)(1 − cot x)^k`. Non-decreasing in `x` on `[π/4, π/2)` (`psiQ_mono`). -/
def psiQ (d : ℕ) (x : ℝ) : ℝ :=
  (∑ k ∈ Finset.range (d - 1), ((k : ℝ) + 1) * (1 - cos x / sin x) ^ k) / ((d : ℝ) - 1)

/-- `(Σ_{k<n} (k + 1) u^k)(1 − u)² = 1 − (n + 1) u^n + n u^{n+1}`. -/
private lemma aux_psh_sum_identity (n : ℕ) (u : ℝ) :
    (∑ k ∈ Finset.range n, ((k : ℝ) + 1) * u ^ k) * (1 - u) ^ 2
      = 1 - ((n : ℝ) + 1) * u ^ n + n * u ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    push_cast
    ring

/-- `R_d(x) = (sin^{d−1}x − (sin x − cos x)^{d−1})/((d − 1) cos x)` where `cos x ≠ 0`
(`a^n − b^n = (a − b) Σ a^k b^{n−1−k}` with `a − b = cos x`). -/
theorem psiR_eq_quot {d : ℕ} {x : ℝ} (hx : cos x ≠ 0) :
    psiR d x = (sin x ^ (d - 1) - (sin x - cos x) ^ (d - 1)) / (((d : ℝ) - 1) * cos x) := by
  have h := geom_sum₂_mul (sin x) (sin x - cos x) (d - 1)
  rw [sub_sub_cancel] at h
  rw [psiR, ← h, mul_div_mul_right _ _ hx]
  congr 1

/-- `J3n d (x − π/4) x (π/2 − x) = R_d(x)` on `[π/4, π/2)`: `sin(x + δ) = 1`,
`sin(x − π/4 + δ) = sin(π/4)`, `sin(x − π/4)/sin(π/4) = sin x − cos x`, `sin δ = cos x`. -/
theorem J3n_eq_psiR {d : ℕ} {x : ℝ} (h0 : π / 4 ≤ x) (h1 : x < π / 2) :
    Cert1D.J3n d (x - π / 4) x (π / 2 - x) = psiR d x := by
  have hpi := Real.pi_pos
  have hc : 0 < cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  rw [psiR_eq_quot hc.ne', Cert1D.J3n, show x + (π / 2 - x) = π / 2 by ring,
    show x - π / 4 + (π / 2 - x) = π / 4 by ring, Real.sin_pi_div_two, div_one,
    Real.sin_pi_div_two_sub, Real.sin_sub, Real.sin_pi_div_four, Real.cos_pi_div_four]
  have h2 : (sin x * (√2 / 2) - cos x * (√2 / 2)) / (√2 / 2) = sin x - cos x := by
    field_simp
  rw [h2]

/-- **`Ψ_d = psiG d` on `[π/4, π/2)`** (`d ≥ 2`): the closed form `Psi1_eq_cfG` with
`J3n_eq_psiR` and `∫_{π/4}^x csc² + ∫_x^{π/2} csc² = 1`. At `x = π/4` the closed form's first
branch applies; its `J3n d 0 (π/4) (π/4)` is the same term. -/
theorem Psi1_eq_psiG {d : ℕ} (hd : 2 ≤ d) {x : ℝ} (h0 : π / 4 ≤ x) (h1 : x < π / 2) :
    Psi1 d x = psiG d x := by
  have hpi := Real.pi_pos
  rw [Cert1D.Psi1_eq_cfG hd (by linarith) h1, Cert1D.Psi1cfG, psiG]
  simp only [← Cert1D.integral_sin_pow_eq_Jsin]
  split_ifs with hq
  · have hx : x = π / 4 := le_antisymm hq h0
    subst hx
    have hJ3 := J3n_eq_psiR (d := d) le_rfl h1
    rw [sub_self] at hJ3 ⊢
    rw [hJ3, J2_quarter_half, intervalIntegral.integral_same]
    ring
  · rw [J3n_eq_psiR h0 h1]
    have hJ2 : Cert.J2 (π / 4) x + Cert.J2 x (π / 2) = 1 := by
      rw [← J2_quarter_half]; simp only [Cert.J2]; ring
    linear_combination K d * hJ2

/-- `psiG d (π/2) = 0` (`d ≥ 2`): both integrals vanish and `R_d(π/2) = (1/(d − 1)) Σ_{k<d−1} 1 = 1`.
This is `Ψ_d(π/2) = 0` reached through the continuous form. -/
theorem psiG_half_pi {d : ℕ} (hd : 2 ≤ d) : psiG d (π / 2) = 0 := by
  have hd1 : ((d : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hR : psiR d (π / 2) = 1 := by
    rw [psiR]
    simp only [Real.sin_pi_div_two, Real.cos_pi_div_two, sub_zero, one_pow, mul_one,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [Nat.cast_sub (by omega), Nat.cast_one, div_self hd1]
  rw [psiG, hR, show π / 2 - π / 4 = π / 4 by ring, intervalIntegral.integral_same,
    intervalIntegral.integral_same]
  ring

/-- `y ↦ ∫_{y−π/4}^{π/4} sin^n` has derivative `−sin^n(y − π/4)`. -/
private lemma aux_psh_hasDerivAt_I1 (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => ∫ t in (y - π / 4)..(π / 4), sin t ^ n) (-(sin (x - π / 4) ^ n)) x := by
  have hc : Continuous fun t : ℝ => sin t ^ n := by fun_prop
  have h := intervalIntegral.integral_hasDerivAt_left (f := fun t => sin t ^ n) (a := x - π / 4)
    (b := π / 4) (hc.intervalIntegrable _ _) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  exact HasDerivAt.comp_sub_const x (π / 4) h

/-- `y ↦ ∫_y^{π/2} sin^n` has derivative `−sin^n y`. -/
private lemma aux_psh_hasDerivAt_I2 (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => ∫ t in y..(π / 2), sin t ^ n) (-(sin x ^ n)) x := by
  have hc : Continuous fun t : ℝ => sin t ^ n := by fun_prop
  exact intervalIntegral.integral_hasDerivAt_left (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

/-- `R_d` (`psiR`, the geometric-sum form) is continuous on `ℝ`: a finite sum of polynomials in
`sin x`, `cos x`. -/
theorem continuous_psiR (d : ℕ) : Continuous (psiR d) := by
  unfold psiR
  exact (continuous_finsetSum _ fun k _ => by fun_prop).div_const _

/-- `psiG d`, the closed form of `Ψ_d` on `[π/4, π/2)`, is continuous on all of `ℝ` (so
`psiG d (π/2) = 0` is `Ψ_d(π/2) = 0` reached from the left). -/
theorem continuous_psiG (d : ℕ) : Continuous (psiG d) := by
  have h1 : Continuous fun x : ℝ => ∫ t in (x - π / 4)..(π / 4), sin t ^ (d - 2) :=
    continuous_iff_continuousAt.2 fun x => (aux_psh_hasDerivAt_I1 _ x).continuousAt
  have h2 : Continuous fun x : ℝ => ∫ t in x..(π / 2), sin t ^ (d - 2) :=
    continuous_iff_continuousAt.2 fun x => (aux_psh_hasDerivAt_I2 _ x).continuousAt
  unfold psiG
  exact (((h1.const_mul _).add continuous_const).sub ((continuous_psiR d).const_mul _)).sub
    (h2.const_mul 2)

/-- **The formula for `Ψ_d'` on `(0, π/2)`**: `psiG d` has derivative
`sin^{d−2}x ((2 − K_d) − K_d q_d(cot x))`, which is `(2 − K_d) σ(x) − I_d(x)` with `I_d` as in
the paper's closed form (`δ = π/2 − x`, `t = tan δ = cot x`, `cos δ = sin x`). -/
theorem hasDerivAt_psiG {d : ℕ} (hd : 2 ≤ d) {x : ℝ} (h0 : 0 < x) (h1 : x < π / 2) :
    HasDerivAt (psiG d) (sin x ^ (d - 2) * ((2 - K d) - K d * psiQ d x)) x := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
  have hpi := Real.pi_pos
  have hs : 0 < sin x := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have hc : 0 < cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have e1 : m + 2 - 1 = m + 1 := by omega
  have hm1 : (((m + 2 : ℕ) : ℝ) - 1) ≠ 0 := by
    rw [show ((m + 2 : ℕ) : ℝ) - 1 = (m : ℝ) + 1 by push_cast; ring]; positivity
  -- the quotient form of `R_d` near `x`
  have hRq := (((Real.hasDerivAt_sin x).pow (m + 1)).sub
    (((Real.hasDerivAt_sin x).sub (Real.hasDerivAt_cos x)).pow (m + 1))).div
    ((Real.hasDerivAt_cos x).const_mul (((m + 2 : ℕ) : ℝ) - 1)) (mul_ne_zero hm1 hc.ne')
  have hR := hRq.congr_of_eventuallyEq (f₁ := psiR (m + 2)) (by
    have hopen : IsOpen {y : ℝ | cos y ≠ 0} := isOpen_ne_fun Real.continuous_cos continuous_const
    filter_upwards [hopen.mem_nhds hc.ne'] with y hy
    rw [psiR_eq_quot hy, e1]
    simp only [Pi.div_apply, Pi.sub_apply, Pi.pow_apply])
  have h := ((((aux_psh_hasDerivAt_I1 m x).const_mul (K (m + 2) * √2 ^ (m + 2))).add_const
    (K (m + 2))).sub (hR.const_mul (K (m + 2)))).sub ((aux_psh_hasDerivAt_I2 m x).const_mul 2)
  convert h using 1
  · funext y
    simp only [psiG, Nat.add_sub_cancel, Pi.sub_apply]
  · -- the algebra: `q_d(cot x)` through `aux_psh_sum_identity` at `u = 1 − cot x`, `1 − u = cot x`
    simp only [psiQ, e1, Nat.add_sub_cancel, Pi.sub_apply, Pi.pow_apply]
    set u := 1 - cos x / sin x with hu
    have hsum := aux_psh_sum_identity (m + 1) u
    rw [hu, sub_sub_cancel, ← hu] at hsum
    have hsumEq : ∑ k ∈ Finset.range (m + 1), ((k : ℝ) + 1) * u ^ k
        = (1 - (((m + 1 : ℕ) : ℝ) + 1) * u ^ (m + 1) + ((m + 1 : ℕ) : ℝ) * u ^ (m + 1 + 1))
          / (cos x / sin x) ^ 2 :=
      eq_div_of_mul_eq (pow_ne_zero 2 (div_ne_zero hc.ne' hs.ne')) hsum
    rw [hsumEq, hu, Real.sin_sub, Real.sin_pi_div_four, Real.cos_pi_div_four,
      show sin x * (√2 / 2) - cos x * (√2 / 2) = √2 / 2 * (sin x - cos x) by ring, mul_pow]
    have h2 : (√2 / 2) ^ m = 2 / √2 ^ (m + 2) := by
      rw [eq_div_iff (by positivity)]
      have hs2 : √2 / 2 * √2 = 1 := by
        rw [div_mul_eq_mul_div, Real.mul_self_sqrt (by norm_num)]; norm_num
      calc (√2 / 2) ^ m * √2 ^ (m + 2) = (√2 / 2 * √2) ^ m * √2 ^ 2 := by ring
        _ = 2 := by rw [hs2, one_pow, one_mul, Real.sq_sqrt (by norm_num)]
    have hs' : sin x ≠ 0 := hs.ne'
    have hc' : cos x ≠ 0 := hc.ne'
    have hm1' : (m : ℝ) + 2 - 1 ≠ 0 := by
      rw [show (m : ℝ) + 2 - 1 = (m : ℝ) + 1 by ring]; positivity
    rw [h2, show 1 - cos x / sin x = (sin x - cos x) / sin x by field_simp]
    simp only [div_pow]
    push_cast
    field_simp
    ring

/-- `q_d(cot x)` is non-decreasing in `x` on `[π/4, π/2)`: `1 − cot x ∈ [0, 1)` is. -/
theorem psiQ_mono {d : ℕ} (hd : 1 ≤ d) : MonotoneOn (psiQ d) (Ico (π / 4) (π / 2)) := by
  intro x hx y hy hxy
  have hpi := Real.pi_pos
  have hsx : 0 < sin x := Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2])
  have hsy : 0 < sin y := Real.sin_pos_of_pos_of_lt_pi (by linarith [hy.1]) (by linarith [hy.2])
  have hcx : 0 ≤ cos x := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hx.1], hx.2.le⟩
  have hcot : cos y / sin y ≤ cos x / sin x := by
    rw [div_le_div_iff₀ hsy hsx]
    have h1 : cos y ≤ cos x :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [hx.1]) (by linarith [hy.2]) hxy
    have h2 : sin x ≤ sin y :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hx.1]) hy.2.le hxy
    exact mul_le_mul h1 h2 hsx.le hcx
  have hu0 : 0 ≤ 1 - cos x / sin x := by
    rw [sub_nonneg, div_le_one hsx, ← Real.sin_pi_div_two_sub]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hx.2]) hx.2.le (by linarith [hx.1])
  have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  unfold psiQ
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun k _ => ?_) hd1
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu0 (by linarith) k) (by positivity)

/-- **`Ψ_d > 0` on `[π/4, π/2)`**, given `Ψ_d(π/4) > 0` (`d ≥ 2`). With
`λ(x) = K_d q_d(cot x) − (2 − K_d)`, non-decreasing in `x`, and `Ψ_d' = −sin^{d−2}x λ(x)`:
if `λ(x) > 0` then `Ψ_d` is strictly decreasing on `[x, π/2]`, so `Ψ_d(x) > Ψ_d(π/2) = 0`;
if `λ(x) ≤ 0` then `Ψ_d` is non-decreasing on `[π/4, x]`, so `Ψ_d(x) ≥ Ψ_d(π/4) > 0`. -/
theorem psiG_pos {d : ℕ} (hd : 2 ≤ d) {x : ℝ} (h0 : π / 4 ≤ x) (h1 : x < π / 2)
    (hq : 0 < psiG d (π / 4)) : 0 < psiG d x := by
  have hpi := Real.pi_pos
  have hK := K_pos d
  have hcont := continuous_psiG d
  have hd1 : 1 ≤ d := by omega
  by_cases hlam : 0 < K d * psiQ d x - (2 - K d)
  · have hanti : StrictAntiOn (psiG d) (Icc x (π / 2)) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc _ _) hcont.continuousOn fun y hy => ?_
      rw [interior_Icc] at hy
      rw [(hasDerivAt_psiG hd (by linarith [hy.1]) hy.2).deriv]
      have hsy : 0 < sin y ^ (d - 2) :=
        pow_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith [hy.1]) (by linarith [hy.2])) _
      have hQ : psiQ d x ≤ psiQ d y := psiQ_mono hd1 ⟨h0, h1⟩ ⟨by linarith [hy.1], hy.2⟩ hy.1.le
      have : (2 - K d) - K d * psiQ d y < 0 := by
        nlinarith [mul_le_mul_of_nonneg_left hQ hK.le]
      exact mul_neg_of_pos_of_neg hsy this
    have := hanti ⟨le_rfl, h1.le⟩ ⟨h1.le, le_rfl⟩ h1
    rwa [psiG_half_pi hd] at this
  · rw [not_lt] at hlam
    have hmono : MonotoneOn (psiG d) (Icc (π / 4) x) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hcont.continuousOn (fun y hy => ?_)
        fun y hy => ?_
      · rw [interior_Icc] at hy
        exact (hasDerivAt_psiG hd (by linarith [hy.1]) (by linarith [hy.2])).differentiableAt
          |>.differentiableWithinAt
      · rw [interior_Icc] at hy
        rw [(hasDerivAt_psiG hd (by linarith [hy.1]) (by linarith [hy.2])).deriv]
        have hsy : 0 ≤ sin y ^ (d - 2) :=
          pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hy.1])
            (by linarith [hy.2])) _
        have hQ : psiQ d y ≤ psiQ d x :=
          psiQ_mono hd1 ⟨hy.1.le, by linarith [hy.2]⟩ ⟨h0, h1⟩ hy.2.le
        have : 0 ≤ (2 - K d) - K d * psiQ d y := by
          nlinarith [mul_le_mul_of_nonneg_left hQ hK.le]
        exact mul_nonneg hsy this
    exact hq.trans_le (hmono ⟨le_rfl, h0⟩ ⟨h0, le_rfl⟩ h0)

end Sausage.AllD
