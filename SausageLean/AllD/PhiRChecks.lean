module

public import SausageLean.Analytic

@[expose] public section

/-!
# The scalar checks of the right bound on `Φ_d` at `(D, x₀) = (130, 1.335)`

The right bound on `Φ_d` ("For every `d ≥ 130`, `Φ_d(R) > 0` for all `R ∈ [π/2, R_max(d+1, γ₀)]`")
is proved by four regimes, each closed by a scalar inequality checked once at `d = 130` and carried
to every `d ≥ 130` by monotonicity. This module holds the threshold `Dphi = 130`, the constant
`x0phi = 1.335`, the predicate `PhiRChecks D x₀` collecting the seven checks at a general
`(D, x₀)`, and `PhiRChecks_paper_aux`, their kernel-checked evaluation at the paper's constants.

Every check is closed by `norm_num` on rational bounds for the transcendental values, from
Mathlib's elementary inequalities only:
* (i) `T_130² ≤ 262/π` (`T_sq_le`) and `π > 3.14`;
* (ii) `cos(1/4) ≥ 1 − 1/32` and `sin(1/4) > 1/4 − 1/384`, so `q ≥ 467/384`, and
  `log q ≥ 1 − 1/q`;
* (iii) `log 3.67 ≤ y` from `exp y = e · exp(y − 1)`, `e > 2.7182818283` and the degree-7
  Taylor polynomial as a lower bound for `exp(y − 1)`, `y − 1 ≥ 0`;
* (iv) `√2 ≤ 1.41422`, `√7 ≤ 2.64576`, `e < 2.7182818286`, and Taylor's bound for `exp` on
  `[0, 1]` (degree 7 plus remainder) at `√7 x₀ − 3 ≤ 0.5320896`.

The margins (floats): (i) `X_130 = 4.941·10⁻¹⁹ < 5·10⁻¹⁹`; (ii) `q^{129} − 261 = 9.354·10¹⁰`
against `9·10¹⁰` (the bound `q ≥ 467/384` gives `9.19·10¹⁰`); (iii) the `G` floor `0.0041332`
against `0.0041` (the bound used gives `exp y ≥ 3.67012`); (iv) `130.118` against `131` (the bound
used gives `130.121`).
-/

open Real

noncomputable section

namespace Sausage.AllD

/-- The threshold of the right bound on `Φ_d`: "For every `d ≥ 130`". -/
def Dphi : ℕ := 130

/-- `x₀ = 1.335 = 267/200` of the paper's proof of the right bound on `Φ_d`. -/
def x0phi : ℝ := 267 / 200

/-- `X_d = T_d 2^{−(d−2)/2}` of regime (i). -/
def Xphi (d : ℕ) : ℝ := T d / Real.sqrt 2 ^ (d - 2)

/-- `q = cos(1/4) + sin(1/4) = 1.2163…` of regime (ii). -/
def qphi : ℝ := Real.cos (1 / 4) + Real.sin (1 / 4)

/-- **The scalar checks of the proof at `(D, x₀)`**, verbatim from the proof. Each
is checked once at `d = D`, and the proof's monotonicity steps carry it to every `d ≥ D`:

* (i) `X_D < 5·10⁻¹⁹`, so `1 − 3X_d − 0.37^{d−1} > 0.99` at `ϑ = π/6`;
* (ii) `q^{D−1} ln q > 2` (so `q^{d−1} − 1 − 2d` increases from `D` on) and
  `q^{D−1} − 1 − 2D > 9·10¹⁰`;
* (iii) `(D − 1)(1 − 2x₀/D)(1 + 2x₀) > 2.375 D` and `(D − 1)(1 + D/2)/2 > 2.375 D` (`G` increases
  on `[x₀/d, 1/4]`), and `x₀(1 − 1/D)(1 − 1.5x₀/D) − ln(1 + 2x₀) ≥ 0.0041` (`G(x₀/d) > 0`);
* (iv) `1 + 2√2 x₀ e^{√7 x₀} ≤ D + 1`, so `R_max(d+1, γ₀) ≤ π − x₀/d`.

At the paper's `(D, x₀) = (130, 1.335)` the proof's values are: `X_130 < 5·10⁻¹⁹`;
`q^{129} − 261 > 9·10¹⁰`; the two differences of (iii) are `154.9…` and `3948.25`;
`G(x₀/130) ≥ 0.0041…`; and in (iv) `1 + 2√2 x₀ e^{√7 x₀} = 130.11… ≤ 131`. As stated, three
checks sit at about a 1 % margin: (i) `X_130 = 4.941·10⁻¹⁹` against `5·10⁻¹⁹`; the `G` floor of
(iii) `0.0041332` against `0.0041`; and (iv) `130.118` against `131`; check (ii) has `9.354·10¹⁰`
against `9·10¹⁰`, about 4 %. Only two are tight for the proof: (i) and (ii) enter it only as
`X_d < 1/6` and as `> 0`, so their margins are the paper's rounding of its constants; the proof's
own tight steps are (iii)'s positivity, `G(x₀/130) = 1.30432 − 1.30019 > 0` (0.32 %), and (iv)
(0.68 %). These are float values, recomputed independently of the paper. -/
def PhiRChecks (D : ℕ) (x₀ : ℝ) : Prop :=
  Xphi D < 5e-19 ∧
    2 < qphi ^ (D - 1) * Real.log qphi ∧ 9e10 < qphi ^ (D - 1) - 1 - 2 * (D : ℝ) ∧
    2.375 * (D : ℝ) < ((D : ℝ) - 1) * (1 - 2 * x₀ / D) * (1 + 2 * x₀) ∧
    2.375 * (D : ℝ) < ((D : ℝ) - 1) * (1 + (D : ℝ) / 2) / 2 ∧
    0.0041 ≤ x₀ * (1 - 1 / (D : ℝ)) * (1 - 1.5 * x₀ / D) - Real.log (1 + 2 * x₀) ∧
    1 + 2 * Real.sqrt 2 * x₀ * Real.exp (Real.sqrt 7 * x₀) ≤ (D : ℝ) + 1

/-- Check (i): `X_130 = T_130/2^64 < 5·10⁻¹⁹`, from
`T_130² ≤ 262/π < 262/3.14 < (5·10⁻¹⁹·2^64)²`. -/
theorem Xphi_paper_lt : Xphi Dphi < 5e-19 := by
  have hT := T_pos 130
  have hsq := T_sq_le (d := 130) (by norm_num)
  have hpi := Real.pi_gt_d2
  have h2 : Real.sqrt 2 ^ 128 = 2 ^ 64 := by
    rw [show 128 = 2 * 64 by norm_num, pow_mul, Real.sq_sqrt (by norm_num)]
  have hB : T 130 ^ 2 < (5e-19 * 2 ^ 64) ^ 2 := by
    refine hsq.trans_lt ?_
    rw [div_lt_iff₀ (by positivity)]
    push_cast
    nlinarith
  have hTB : T 130 < 5e-19 * 2 ^ 64 := lt_of_pow_lt_pow_left₀ 2 (by positivity) hB
  unfold Xphi Dphi
  rw [show 130 - 2 = 128 by norm_num, h2, div_lt_iff₀ (by positivity)]
  exact hTB

/-- `q = cos(1/4) + sin(1/4) ≥ 467/384`, from `cos x ≥ 1 − x²/2` and `sin x > x − x³/6`. -/
theorem qphi_ge : (467 / 384 : ℝ) ≤ qphi := by
  have hc := Real.one_sub_sq_div_two_le_cos (x := 1 / 4)
  have hs := Real.sin_gt_sub_cube (x := 1 / 4) (by norm_num)
  unfold qphi
  norm_num at hc hs ⊢
  linarith

/-- `exp y ≥ e · Σ_{i<8} (y − 1)^i/i!` for `y ≥ 1`. -/
private lemma aux_prc_exp_ge {y : ℝ} (hy : 1 ≤ y) :
    2.7182818283 * ∑ i ∈ Finset.range 8, (y - 1) ^ i / (i.factorial : ℝ) ≤ Real.exp y := by
  have he := Real.exp_one_gt_d9
  have hs := Real.sum_le_exp_of_nonneg (x := y - 1) (by linarith) 8
  have hs0 : 0 ≤ ∑ i ∈ Finset.range 8, (y - 1) ^ i / (i.factorial : ℝ) :=
    Finset.sum_nonneg fun i _ => div_nonneg (pow_nonneg (by linarith) i) (by positivity)
  have hexp : Real.exp y = Real.exp 1 * Real.exp (y - 1) := by
    rw [← Real.exp_add]; ring_nf
  rw [hexp]
  calc 2.7182818283 * ∑ i ∈ Finset.range 8, (y - 1) ^ i / (i.factorial : ℝ)
      ≤ Real.exp 1 * ∑ i ∈ Finset.range 8, (y - 1) ^ i / (i.factorial : ℝ) :=
        mul_le_mul_of_nonneg_right he.le hs0
    _ ≤ Real.exp 1 * Real.exp (y - 1) := mul_le_mul_of_nonneg_left hs (Real.exp_pos 1).le

/-- `exp (3 + t) ≤ 2.7182818286³ (Σ_{m<8} t^m/m! + 9 t⁸/(8!·8))` for `0 ≤ t ≤ 1`. -/
private lemma aux_prc_exp_le {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    Real.exp (3 + t) ≤ 2.7182818286 ^ 3 * ((∑ m ∈ Finset.range 8, t ^ m / (m.factorial : ℝ)) +
      t ^ 8 * (8 + 1) / ((Nat.factorial 8 : ℝ) * 8)) := by
  have he := Real.exp_one_lt_d9
  have hb := Real.exp_bound' h0 h1 (n := 8) (by norm_num)
  have hexp : Real.exp (3 + t) = Real.exp 1 ^ 3 * Real.exp t := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; push_cast; ring_nf
  rw [hexp]
  have he3 : Real.exp 1 ^ 3 ≤ 2.7182818286 ^ 3 :=
    pow_le_pow_left₀ (Real.exp_pos 1).le he.le 3
  push_cast at hb ⊢
  calc Real.exp 1 ^ 3 * Real.exp t ≤ 2.7182818286 ^ 3 * Real.exp t :=
        mul_le_mul_of_nonneg_right he3 (Real.exp_pos t).le
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (by norm_num)

/-- **The scalar checks at the paper's constants** `(D, x₀) = (130, 1.335)`; the same statement
as `Sausage.AllD.PhiRChecks_paper` of the full formalization. -/
theorem PhiRChecks_paper_aux : PhiRChecks Dphi x0phi := by
  have hq := qphi_ge
  have hq0 : (0 : ℝ) < qphi := lt_of_lt_of_le (by norm_num) hq
  have hpow : (467 / 384 : ℝ) ^ 129 ≤ qphi ^ 129 := pow_le_pow_left₀ (by norm_num) hq 129
  refine ⟨Xphi_paper_lt, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (ii), first: `q^{129} log q ≥ (467/384)^{129} (1 − 384/467) > 2`
    have hlog : 1 - qphi⁻¹ ≤ Real.log qphi := Real.one_sub_inv_le_log_of_pos hq0
    have hinv : qphi⁻¹ ≤ 384 / 467 := by
      rw [inv_le_comm₀ hq0 (by norm_num)]; norm_num; linarith
    have hl : (83 / 467 : ℝ) ≤ Real.log qphi := by linarith
    simp only [Dphi, show 130 - 1 = 129 by norm_num]
    calc (2 : ℝ) < (467 / 384) ^ 129 * (83 / 467) := by norm_num
      _ ≤ qphi ^ 129 * Real.log qphi :=
        mul_le_mul hpow hl (by norm_num) (pow_nonneg hq0.le _)
  · -- (ii), second: `q^{129} − 261 ≥ (467/384)^{129} − 261 > 9·10¹⁰`
    simp only [Dphi, show 130 - 1 = 129 by norm_num]
    have : (9e10 : ℝ) + 261 < (467 / 384) ^ 129 := by norm_num
    push_cast
    linarith
  · -- (iii), first: rational
    simp only [Dphi, x0phi]; norm_num
  · -- (iii), second: rational
    simp only [Dphi]; norm_num
  · -- (iii), the `G` floor: `log 3.67 ≤ y` with `y = x₀(1 − 1/130)(1 − 1.5x₀/130) − 0.0041`
    simp only [Dphi, x0phi]
    set y : ℝ := 267 / 200 * (1 - 1 / ((130 : ℕ) : ℝ)) * (1 - 1.5 * (267 / 200) / ((130 : ℕ) : ℝ))
      - 0.0041 with hy
    have hyv : y = 267 / 200 * (1 - 1 / 130) * (1 - 1.5 * (267 / 200) / 130) - 0.0041 := by
      rw [hy]; push_cast; ring
    have hexp := aux_prc_exp_ge (y := y) (by rw [hyv]; norm_num)
    have hlog : Real.log (1 + 2 * (267 / 200)) ≤ y := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      refine le_trans ?_ hexp
      rw [hyv]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
      norm_num
    linarith
  · -- (iv): `1 + 2√2 x₀ e^{√7 x₀} ≤ 131`
    simp only [Dphi, x0phi]
    have hs2 : Real.sqrt 2 ≤ 1.41422 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hs7 : Real.sqrt 7 ≤ 2.64576 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have ht : Real.sqrt 7 * (267 / 200) ≤ 551889 / 156250 := by nlinarith
    have he : Real.exp (Real.sqrt 7 * (267 / 200)) ≤ Real.exp (551889 / 156250) :=
      Real.exp_le_exp.2 ht
    have hb := aux_prc_exp_le (t := 0.5320896) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb
    norm_num at hb
    have hE := he.trans hb
    have h0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    have hx : 0 ≤ Real.exp (Real.sqrt 7 * (267 / 200)) := (Real.exp_pos _).le
    push_cast
    nlinarith [mul_le_mul hs2 hE hx (by norm_num)]

end Sausage.AllD
