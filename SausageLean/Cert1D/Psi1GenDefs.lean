module

public import SausageLean.Cert.Psi1Defs

@[expose] public section

/-!
# `Ψ₁` at general `d`: the closed form the certificate evaluates

Generalises `Cert/Psi1Defs.lean` (`d = 5`) to a `d`-parametric closed form, instantiated at
`d ∈ {5, 6, 7}`.

`Psi1 d x₁` (`FarRay.lean`) is
`∫₀^{x₁} gcap d x (x + δ) sin^{d−2} + ∫_{x₁}^{π/2} fcap d x sin^{d−2}`,
`δ = π/2 − x₁`. On `[0, π/2)` the integrands are piecewise (`Cert/Psi1Pieces.lean`, every `d`):

* `cscCap x = √2` on `[0, π/4]`, `= 1/sin x` on `[π/4, π/2]`;
* `gcap d x p = 0` for `x ≤ p ≤ π/4`; `= K (cscCap x ^ d − 1/sin^d p)` for `π/4 ≤ p ≤ π/2`;
* `fcap d x · sin^{d−2} x = (K √2^d − 2) sin^{d−2} x` on `[0, π/4]`, `= K/sin² x − 2 sin^{d−2} x` on
  `[π/4, π/2]`.

So three antiderivatives suffice at every `d`:
* `Jsin n a b = ∫_a^b sin^n` by Mathlib's reduction (`integral_sin_pow`), a recursion in `n`;
* `J2 a b = ∫_a^b csc² = cot a − cot b` (`Cert/Psi1Defs.lean`);
* `J3n n a b δ = ∫_a^b sin^{n−2} x / sin^n (x+δ) dx`
  `= [(sin x / sin(x+δ))^{n−1}]_a^b / ((n−1) sin δ)` (at `n = 5` this is `J3`).

`Psi1cfG d x₁` is the resulting piecewise expression; `Psi1_eq_cfG` (`Psi1GenClosedForm.lean`)
is the identity on `[0, π/2)` for `d ≥ 2`. The constants `K 6 = 5π/16`, `K 7 = 32/35` are here
too (`K 5 = 16/15` is `Sausage.K_five`).
-/

open Real

noncomputable section

namespace Sausage.Cert1D

/-- `κ_{m+2} = 2π/(m+2) κ_m` unrolled: `κ 2 … κ 7`. -/
private lemma aux_kappa_two : Sausage.kappa 2 = π := by
  have h := Sausage.kappa_add_two 0
  rw [Sausage.kappa_zero] at h; norm_num at h; linear_combination h
private lemma aux_kappa_three : Sausage.kappa 3 = 4 * π / 3 := by
  have h := Sausage.kappa_add_two 1
  rw [Sausage.kappa_one] at h; norm_num at h; linear_combination h
private lemma aux_kappa_four : Sausage.kappa 4 = π ^ 2 / 2 := by
  have h := Sausage.kappa_add_two 2
  rw [aux_kappa_two] at h; norm_num at h; linear_combination h
private lemma aux_kappa_five : Sausage.kappa 5 = 8 * π ^ 2 / 15 := by
  have h := Sausage.kappa_add_two 3
  rw [aux_kappa_three] at h; norm_num at h; linear_combination h
private lemma aux_kappa_six : Sausage.kappa 6 = π ^ 3 / 6 := by
  have h := Sausage.kappa_add_two 4
  rw [aux_kappa_four] at h; norm_num at h; linear_combination h
private lemma aux_kappa_seven : Sausage.kappa 7 = 16 * π ^ 3 / 105 := by
  have h := Sausage.kappa_add_two 5
  rw [aux_kappa_five] at h; norm_num at h; linear_combination h

/-- `κ 6 = π³/6`, `κ 5 = 8π²/15`, so `K 6 = 5π/16`. -/
theorem K_six : Sausage.K 6 = 5 * π / 16 := by
  unfold Sausage.K
  rw [show (6 - 1 : ℕ) = 5 from rfl, aux_kappa_six, aux_kappa_five]
  have := Real.pi_pos
  field_simp
  ring

/-- `κ 7 = 16π³/105`, `κ 6 = π³/6`, so `K 7 = 32/35`. -/
theorem K_seven : Sausage.K 7 = 32 / 35 := by
  unfold Sausage.K
  rw [show (7 - 1 : ℕ) = 6 from rfl, aux_kappa_seven, aux_kappa_six]
  have := Real.pi_pos
  field_simp
  ring

/-- `Jsin n a b = ∫_a^b sin^n`, by the reduction formula
`∫ sin^{n+2} = (sin^{n+1} a cos a − sin^{n+1} b cos b)/(n+2) + (n+1)/(n+2) ∫ sin^n`
(Mathlib `integral_sin_pow`); `Jsin 0 a b = b − a`, `Jsin 1 a b = cos a − cos b`. -/
def Jsin : ℕ → ℝ → ℝ → ℝ
  | 0, a, b => b - a
  | 1, a, b => cos a - cos b
  | n + 2, a, b =>
    (sin a ^ (n + 1) * cos a - sin b ^ (n + 1) * cos b) / (n + 2) + (n + 1) / (n + 2) * Jsin n a b

/-- `J3n n a b δ = ∫_a^b sin^{n−2} x / sin^n (x+δ) dx`
`= [(sin x / sin(x+δ))^{n−1}]_a^b / ((n−1) sin δ)` for `n ≥ 2` (`J3n 5 = J3`). -/
def J3n (n : ℕ) (a b δ : ℝ) : ℝ :=
  ((sin b / sin (b + δ)) ^ (n - 1) - (sin a / sin (a + δ)) ^ (n - 1)) / ((n - 1 : ℝ) * sin δ)

/-- **The closed form of `Psi1 d` on `[0, π/2)`**, `d ≥ 2`, with `K = K d`, `s2d = √2 ^ d`,
`Js = Jsin (d − 2)`. Two branches by `x₁ ≤ π/4` (the hole `a_h = max(0, x₁ − π/4)` where `gcap`
vanishes). At `d = 5` this is `Cert/Psi1Defs.lean`'s `Psi1cf` with `J1 = Jsin 3`, `J3 = J3n 5`. -/
def Psi1cfG (d : ℕ) (x₁ : ℝ) : ℝ :=
  if x₁ ≤ π / 4 then
    K d * (√2 ^ d * Jsin (d - 2) 0 x₁ - J3n d 0 x₁ (π / 2 - x₁))
      + (K d * √2 ^ d - 2) * Jsin (d - 2) x₁ (π / 4) + K d * Sausage.Cert.J2 (π / 4) (π / 2)
      - 2 * Jsin (d - 2) (π / 4) (π / 2)
  else
    K d * (√2 ^ d * Jsin (d - 2) (x₁ - π / 4) (π / 4) + Sausage.Cert.J2 (π / 4) x₁
      - J3n d (x₁ - π / 4) x₁ (π / 2 - x₁))
      + K d * Sausage.Cert.J2 x₁ (π / 2) - 2 * Jsin (d - 2) x₁ (π / 2)

end Sausage.Cert1D
