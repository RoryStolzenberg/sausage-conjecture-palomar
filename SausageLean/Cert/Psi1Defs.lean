module

public import SausageLean.Peel

@[expose] public section

/-!
# `Ψ₁` at `d = 5`: the closed form the certificate evaluates

`Psi1 5 x₁` (`Peel.lean`) is a sum of two integrals in `x`. For integer `d` every piece has an
elementary antiderivative (J1–J3 below); at `d = 5` and `x₁ ∈ [0, π/2)`, with
`δ = π/2 − x₁`, `K = K 5 = 16/15` (`K_five`), the pieces are (`Psi1Pieces.lean`,
`Psi1Integrals.lean`, `Psi1ClosedForm.lean`):

* `cscCap x = √2` on `[0, π/4]`, `= 1/sin x` on `[π/4, π/2]`;
* `gcap 5 x p = 0` for `x ≤ p ≤ π/4`, and `= K (cscCap x ^ 5 − 1/sin⁵ p)` for `π/4 ≤ p ≤ π/2`;
* `J1(a,b) = ∫_a^b sin³`, `J2(a,b) = ∫_a^b csc²`, `J3(a,b;δ) = ∫_a^b sin³x / sin⁵(x+δ) dx`.

So `Psi1 5 x₁ = Psi1cf x₁` (`Psi1_eq_cf`), the piecewise expression below, which the kernel
evaluates in interval arithmetic at each panel's right end. The continuum between panel ends is
`Psi1_ge_right` (`Psi1Tail.lean`): `Psi1 5 x₁ ≥ Psi1 5 b − (b − a)(2 − K)` for `a ≤ x₁ ≤ b`,
proved pointwise from the monotonicity of `gcap` in `p`; the tail `[π/2 − 1/30, π/2)` is
`Psi1_tail_pos` there.
-/

open Real

noncomputable section

namespace Sausage.Cert

/-- `K 5 = 16/15` (`K 1 = 2`, `K 3 = 4/3`, `K (m+2) = (m+1)/(m+2) · K m`). -/
theorem K_five : Sausage.K 5 = 16 / 15 := by
  have h3 := Sausage.K_three
  have h5 : Sausage.kappa 5 = 2 * π / 5 * Sausage.kappa 3 := by
    have := Sausage.kappa_add_two 3
    norm_num at this
    exact this
  have h4 : Sausage.kappa 4 = 2 * π / 4 * Sausage.kappa 2 := by
    have := Sausage.kappa_add_two 2
    norm_num at this
    exact this
  have hk2 := Sausage.kappa_pos 2
  have hpi := Real.pi_pos
  unfold Sausage.K at h3 ⊢
  simp only [show (5 : ℕ) - 1 = 4 by norm_num, show (3 : ℕ) - 1 = 2 by norm_num] at h3 ⊢
  rw [h5, h4, div_eq_iff hk2.ne'] at *
  rw [h3]
  field_simp
  ring

/-- `J1(a, b) = ∫_a^b sin³ = [−cos x + cos³ x / 3]_a^b`. -/
def J1 (a b : ℝ) : ℝ := (-cos b + cos b ^ 3 / 3) - (-cos a + cos a ^ 3 / 3)

/-- `J2(a, b) = ∫_a^b csc² = cot a − cot b` (as `cos/sin`). -/
def J2 (a b : ℝ) : ℝ := cos a / sin a - cos b / sin b

/-- `J3(a, b; δ) = ∫_a^b sin³x / sin⁵(x+δ) dx = [(sin x / sin(x+δ))⁴]_a^b / (4 sin δ)`. -/
def J3 (a b δ : ℝ) : ℝ :=
  ((sin b / sin (b + δ)) ^ 4 - (sin a / sin (a + δ)) ^ 4) / (4 * sin δ)

/-- **The closed form of `Psi1 5` on `[0, π/2)`.** Two branches by `x₁ ≤ π/4` (the hole
`a_h = max(0, x₁ − π/4)` where `gcap` vanishes). -/
def Psi1cf (x₁ : ℝ) : ℝ :=
  if x₁ ≤ π / 4 then
    (16 / 15) * (4 * √2 * J1 0 x₁ - J3 0 x₁ (π / 2 - x₁))
      + (4 * √2 * (16 / 15) - 2) * J1 x₁ (π / 4) + (16 / 15) * J2 (π / 4) (π / 2)
      - 2 * J1 (π / 4) (π / 2)
  else
    (16 / 15) * (4 * √2 * J1 (x₁ - π / 4) (π / 4) + J2 (π / 4) x₁
      - J3 (x₁ - π / 4) x₁ (π / 2 - x₁))
      + (16 / 15) * J2 x₁ (π / 2) - 2 * J1 x₁ (π / 2)

end Sausage.Cert
