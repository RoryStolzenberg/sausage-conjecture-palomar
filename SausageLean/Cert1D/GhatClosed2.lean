module

public import SausageLean.Cert1D.GhatClosed

@[expose] public section

/-!
# `Ĝ` below `45°` in a cancellation-free form

`GhatClosed.lean`'s `GhatCF d m = √(cos 2m)^{d−2}/cos^d m
+ (1 − (√(cos 2m)/cos m)^{d−2})/sin² m` is exact but ill-conditioned for interval evaluation on
an `m`-box near `0`: the numerator `1 − r^{d−2}` and `sin² m` both vanish like `m²`, so a box of
width `h` at `m` returns an enclosure of width `≈ 2(d−2) h/m`, and the Riemann lower sum of
`Gamma2Gen.lean` loses `≈ 0.05` of `∫_0^{γ₀/2} Ĝ` to it (measured: the certified `Γ₂(γ₀)` is
`0.051` against the true `0.0795` at `d = 5`). Γ₂'s margin absorbs that; Γ₃'s at `d = 7`
(`≈ 0.005` per summand) does not.

With `x = tan² m ∈ [0, 1)`: `cos 2m = cos² m (1 − x)`, so `√(cos 2m) = cos m √(1 − x)` and
`r = √(1 − x)`; `sin² m = x cos² m`; and, writing `d − 2 = 2k + e` with `e ∈ {0, 1}`,
`1 − (1 − x)^k √(1 − x)^e = x P_k(x) + e (1 − x)^k · x/(1 + √(1 − x))` where
`P_k(x) = Σ_{j<k} (1 − x)^j` (`P_0 = 0`, `P_{k+1}(x) = 1 + (1 − x) P_k(x)`). Hence

`Ĝ(m) = (√(1 − x)^{d−2} + P_k(x) + e (1 − x)^k / (1 + √(1 − x))) / cos² m = GhatCF2 d m`,

every term non-negative and smooth at `x = 0`.
-/

open Real

noncomputable section

namespace Sausage.Cert1D

variable {d : ℕ}

/-- `P_k(x) = Σ_{j<k} (1 − x)^j` by the recursion `P_{k+1} = 1 + (1 − x) P_k`. -/
def Pk : ℕ → ℝ → ℝ
  | 0, _ => 0
  | k + 1, x => 1 + (1 - x) * Pk k x

/-- `x P_k(x) = 1 − (1 − x)^k`. -/
theorem mul_Pk (k : ℕ) (x : ℝ) : x * Pk k x = 1 - (1 - x) ^ k := by
  induction k with
  | zero => simp [Pk]
  | succ k ih =>
    rw [Pk, pow_succ]
    linear_combination (1 - x) * ih

/-- The cancellation-free closed form of `Ĝ` on `(0, π/4]`, `x = tan² m`, `d − 2 = 2k + e`. -/
def GhatCF2 (d : ℕ) (m : ℝ) : ℝ :=
  let x := (sin m / cos m) ^ 2
  (√(1 - x) ^ (d - 2) + Pk ((d - 2) / 2) x +
      (if (d - 2) % 2 = 1 then (1 - x) ^ ((d - 2) / 2) / (1 + √(1 - x)) else 0)) / cos m ^ 2

/-- `GhatCF d m = GhatCF2 d m` on `(0, π/4]`, `d ≥ 3`. -/
theorem GhatCF_eq_cf2 (hd : 3 ≤ d) {m : ℝ} (h0 : 0 < m) (h1 : m ≤ π / 4) :
    GhatCF d m = GhatCF2 d m := by
  have hpi := Real.pi_pos
  have hc : 0 < cos m := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hs : 0 < sin m := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have hsc2 : sin m ^ 2 + cos m ^ 2 = 1 := sin_sq_add_cos_sq m
  have hsle : sin m ≤ cos m := by
    rw [← Real.sin_pi_div_two_sub]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have hcos2 : cos (2 * m) = cos m ^ 2 * (1 - (sin m / cos m) ^ 2) := by
    rw [Real.cos_two_mul]
    field_simp
    linarith
  unfold GhatCF GhatCF2
  simp only
  set c := cos m with hcdef
  set s := sin m with hsdef
  set x := (s / c) ^ 2 with hxdef
  have hxpos : 0 < x := by positivity
  have hx1 : 0 ≤ 1 - x := by
    rw [hxdef, div_pow, sub_nonneg, div_le_one (by positivity)]
    nlinarith
  have hs2 : s ^ 2 = x * c ^ 2 := by rw [hxdef]; field_simp
  set r := √(1 - x) with hrdef
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = 1 - x := Real.sq_sqrt hx1
  have hq : √(cos (2 * m)) = c * r := by
    rw [hcos2, Real.sqrt_mul' _ hx1, Real.sqrt_sq hc.le]
  rw [hq, mul_div_cancel_left₀ _ hc.ne', hs2, mul_pow]
  clear_value r x s c
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := ⟨d - 2, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hP := mul_Pk (n / 2) x
  have hc2 : c ^ 2 ≠ 0 := by positivity
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have hk : 2 * k / 2 = k := by omega
    have he : (2 * k % 2 = 1) = False := by simp only [eq_iff_iff, iff_false]; omega
    simp only [hk, he, ite_false, add_zero] at hP ⊢
    rw [pow_mul r 2 k, hr2, pow_add c (2 * k) 2]
    generalize (1 - x) ^ k = y at hP ⊢
    generalize Pk k x = P at hP ⊢
    have hC : c ^ (2 * k) ≠ 0 := by positivity
    generalize c ^ (2 * k) = C at hC ⊢
    field_simp
    linear_combination (-1 : ℝ) * hP
  · have hk : (2 * k + 1) / 2 = k := by omega
    have he : (2 * k + 1) % 2 = 1 := by omega
    simp only [hk, he, ite_true] at hP ⊢
    have h1r : 0 < 1 + r := by linarith
    rw [pow_succ r, pow_mul r 2 k, hr2, pow_add c (2 * k + 1) 2]
    generalize (1 - x) ^ k = y at hP ⊢
    generalize Pk k x = P at hP ⊢
    have hC : c ^ (2 * k + 1) ≠ 0 := by positivity
    generalize c ^ (2 * k + 1) = C at hC ⊢
    field_simp
    linear_combination (-(1 + r)) * hP + (-y) * hr2

/-- `Ĝ(m) = GhatCF2 d m` on `(0, π/4]`, `d ≥ 3`. -/
theorem Ghat_eq_cf2 (hd : 3 ≤ d) {m : ℝ} (h0 : 0 < m) (h1 : m ≤ π / 4) :
    Ghat d m = GhatCF2 d m := by
  rw [Ghat_eq_cf hd h0 h1, GhatCF_eq_cf2 hd h0 h1]

end Sausage.Cert1D

#print axioms Sausage.Cert1D.mul_Pk
#print axioms Sausage.Cert1D.GhatCF_eq_cf2
#print axioms Sausage.Cert1D.Ghat_eq_cf2
