module

public import SausageLean.AllD.PhiRChecks
public import SausageLean.AllD.PhiLeft
public import SausageLean.KeyProp

@[expose] public section

/-!
# `Φ_d > 0` on `[π/2, R_max(d+1, γ₀)]` for every `d ≥ D`, given the checks

The paper's proof, run at a general threshold `D` and constant `x₀` (`PhiRChecks D x₀`); the
paper's statement is the instance `(D, x₀) = (130, 1.335)`. Write `Z_d = ∫_0^π sin^{d−2}` and
`I_d(x) = ∫_0^x sin^{d−2}`, so `C_d(x) = I_d(x)/Z_d`. On `π/2 ≤ R < π` the closed form
of `Φ_d` (`Sausage.Cert1D.phi_integral_eq`), multiplied by `(d − 1) Z_d sin R`, reads
(`Phi_closed_right`)

`(d−1) Z_d sin R Φ_d(R) = (d−1) Z_d sin R C_d(R−π/2) − T_d sin R (d−1) I_d(R−π/4)`
`                        + (sin R − cos R)^{d−1} − (−cos R)^{d−1}`,

and `(d − 1) Z_d T_d = 2d` (`pred_mul_Z_mul_T`). The four regimes:

* (i) `π/2 ≤ R ≤ 2π/3` (`Phi_pos_regime_one`): with `c = sin R`, `s = −cos R ∈ [0, 1/2]`, the
  bound `I_d(x) ≤ sin^{d−1}x/((d−1) cos x)` of `PhiLeft.lean` gives
  `(d−1) Z_d c Φ_d ≥ (c + s)^{d−1} (1 − 3X_d) − s^{d−1} ≥ (c + s)^{d−1} (1/2 − 3X_d)`, positive
  once `X_d < 1/6`; and `X_d ≤ X_D` (`Xphi_anti`).
* (ii) `2π/3 ≤ R ≤ π − 1/4`, `δ = π − R` (`Phi_closed_right_lower`):
  `(d−1) Z_d sin δ Φ_d ≥ (sin δ + cos δ)^{d−1} − 1 − 2d sin δ ≥ q^{d−1} − 1 − 2d`, with
  `sin δ + cos δ ≥ q` on `[1/4, π/3]` (`qphi_le_sin_add_cos`), and `q^{d−1} − 1 − 2d > 0` for
  `d ≥ D` (`qphi_pow_sub_pos`).
* (iii) `π − 1/4 ≤ R ≤ π − x₀/d`: the same bound with `sin δ ≤ δ` and
  `sin δ + cos δ ≥ 1 + δ − δ²`, then `(1 + δ − δ²)^{d−1} > 1 + 2dδ` on `[x₀/d, 1/4]`
  (`one_add_lt_pow_regime_three`) because `G(δ) = (d−1) ln(1 + δ − δ²) − ln(1 + 2dδ)` is
  non-decreasing there and `G(x₀/d) > 0` (`log(1 + v) ≥ v − v²/2`, `le_log_one_add`).
* (iv) `R_max(d+1, γ₀) ≤ π − x₀/d` (`Rmax_le_regime_four`), from `Rmax_le_of_bounds` and
  `C_d(a + x₀/d) ≤ (d + 1) C_d(a)`, `a = γ₀/2`.

The checks at `D` are carried to every `d ≥ D` factor by factor (`1 − u/d ≥ 1 − u/D ≥ 0`), not
through the paper's "both differences increase with `d`"; the conclusions are the same.
-/

open Real Sausage MeasureTheory Set

noncomputable section

namespace Sausage.AllD

/-! ### The closed form at `π/2 ≤ R < π` -/

/-- `(d − 1) Z_d T_d = 2d`, `Z_d = ∫_0^π sin^{d−2}`, `d ≥ 3`: `Z_d = K_{d−2}`
(`K_eq_integral_sin_pow`) and `K_d/K_{d−2} = (d−1)/d` (`K_mul_succ` twice). -/
theorem pred_mul_Z_mul_T {d : ℕ} (hd : 3 ≤ d) :
    ((d : ℝ) - 1) * (∫ t in (0 : ℝ)..π, sin t ^ (d - 2)) * T d = 2 * d := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 3 := ⟨d - 3, by omega⟩
  rw [show m + 3 - 2 = m + 1 by omega, ← K_eq_integral_sin_pow (by omega)]
  have h1 : K (m + 3) * K (m + 2) = 2 * π / (((m + 1 : ℕ) : ℝ) + 2) := K_mul_succ (m + 1)
  have h2 : K (m + 2) * K (m + 1) = 2 * π / ((m : ℝ) + 2) := K_mul_succ m
  have hK2 := K_pos (m + 2)
  have hK3 := K_pos (m + 3)
  push_cast at h1
  have e1 : ((m : ℝ) + 3) * (K (m + 3) * K (m + 2)) = 2 * π := by
    rw [h1]; field_simp; ring
  have e2 : ((m : ℝ) + 2) * (K (m + 2) * K (m + 1)) = 2 * π := by
    rw [h2]; field_simp
  have key : ((m : ℝ) + 2) * K (m + 1) = ((m : ℝ) + 3) * K (m + 3) := by
    refine mul_right_cancel₀ hK2.ne' ?_
    linear_combination e2 - e1
  unfold T
  push_cast
  field_simp
  linear_combination key

/-- `C_d ≤ 1` on `[0, π]` (`d ≥ 2`). -/
private lemma aux_pr_capMeasure_le_one {d : ℕ} (hd : 2 ≤ d) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ π) :
    capMeasure d x ≤ 1 := by
  rw [← capMeasure_pi hd]
  exact capMeasure_mono hd ⟨h0, h1⟩ ⟨pi_pos.le, le_rfl⟩ h1

/-- `C_d ≥ 0` on `[0, π]` (`d ≥ 2`). -/
private lemma aux_pr_capMeasure_nonneg {d : ℕ} (hd : 2 ≤ d) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ π) :
    0 ≤ capMeasure d x := by
  rw [← capMeasure_zero d]
  exact capMeasure_mono hd ⟨le_rfl, pi_pos.le⟩ ⟨h0, h1⟩ h0

/-- **The closed form of `Φ_d` at `π/2 ≤ R < π`**, multiplied by `(d − 1) Z_d sin R` (`d ≥ 3`). -/
theorem Phi_closed_right {d : ℕ} (hd : 3 ≤ d) {R : ℝ} (h1 : π / 2 ≤ R) (h2 : R < π) :
    ((d : ℝ) - 1) * (∫ t in (0 : ℝ)..π, sin t ^ (d - 2)) * sin R * Phi d R =
      ((d : ℝ) - 1) * (∫ t in (0 : ℝ)..π, sin t ^ (d - 2)) * sin R * capMeasure d (R - π / 2) -
        T d * sin R * (((d : ℝ) - 1) * ∫ t in (0 : ℝ)..(R - π / 4), sin t ^ (d - 2)) +
        ((sin R - cos R) ^ (d - 1) - (-cos R) ^ (d - 1)) := by
  have hpi := pi_pos
  set N := ∫ t in (0 : ℝ)..π, sin t ^ (d - 2) with hN
  have hN0 : 0 < N := _root_.integral_sin_pow_pos _
  have hsR : 0 < sin R := sin_pos_of_pos_of_lt_pi (by linarith) h2
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hC1 : capClamp d (R - π / 4) = (∫ t in (0 : ℝ)..(R - π / 4), sin t ^ (d - 2)) / N := by
    unfold capClamp
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]
    rfl
  have hC2 : capClamp d (R - π / 2) = capMeasure d (R - π / 2) := by
    unfold capClamp
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  have hs2 : (0 : ℝ) < √2 / 2 := by positivity
  have hJ : Cert1D.J3n d (max 0 (R - π / 2)) (R - π / 4) (π - R) =
      ((sin R - cos R) ^ (d - 1) - (-cos R) ^ (d - 1)) / (((d : ℝ) - 1) * sin R) := by
    rw [max_eq_right (by linarith : (0 : ℝ) ≤ R - π / 2)]
    unfold Cert1D.J3n
    have e1 : R - π / 4 + (π - R) = π - π / 4 := by ring
    have e2 : R - π / 2 + (π - R) = π / 2 := by ring
    have e3 : sin (R - π / 4) / (√2 / 2) = sin R - cos R := by
      rw [sin_sub, sin_pi_div_four, cos_pi_div_four]
      field_simp
    rw [e1, e2, sin_pi_sub, sin_pi_div_four, sin_pi_div_two, div_one, e3, sin_sub_pi_div_two,
      sin_pi_sub]
  have hPhi : Phi d R = capMeasure d (R - π / 2) -
      T d * ((∫ t in (0 : ℝ)..(R - π / 4), sin t ^ (d - 2)) / N) +
      ((sin R - cos R) ^ (d - 1) - (-cos R) ^ (d - 1)) / (((d : ℝ) - 1) * sin R) / N := by
    unfold Phi
    rw [Cert1D.phi_integral_eq (by omega) (by linarith) h2, hC1, hC2, hJ,
      ← Cert1D.integral_sin_pow_eq_Jsin, ← hN]
    ring
  rw [hPhi]
  field_simp

/-! ### Regime (i): `π/2 ≤ R ≤ 2π/3` -/

/-- `X_{d+1} ≤ X_d` for `d ≥ 3` (`T_{d+1} ≤ T_d (d+1)/d` and `(d+1)/d ≤ 4/3 < √2`), hence
`X_d ≤ X_D` for `3 ≤ D ≤ d`. -/
theorem Xphi_anti {D d : ℕ} (hD : 3 ≤ D) (hDd : D ≤ d) : Xphi d ≤ Xphi D := by
  induction d, hDd using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    refine le_trans ?_ ih
    have hk3 : 3 ≤ k := le_trans hD hk
    have hT := T_succ_le (d := k) (by omega)
    have hT0 := T_pos k
    have hkR : (3 : ℝ) ≤ k := by exact_mod_cast hk3
    have hs : (1.4 : ℝ) ≤ √2 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have hp : (0 : ℝ) < √2 ^ (k - 2) := by positivity
    unfold Xphi
    rw [show k + 1 - 2 = (k - 2) + 1 by omega, pow_succ, div_le_div_iff₀ (by positivity) hp]
    have hfrac : ((k : ℝ) + 1) / k ≤ √2 := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    calc T (k + 1) * √2 ^ (k - 2) ≤ T k * (((k : ℝ) + 1) / k) * √2 ^ (k - 2) :=
          mul_le_mul_of_nonneg_right hT hp.le
      _ ≤ T k * √2 * √2 ^ (k - 2) := by gcongr
      _ = T k * (√2 ^ (k - 2) * √2) := by ring

/-- **Regime (i)**: `Φ_d > 0` on `[π/2, 2π/3]` once `X_d < 1/6` (`d ≥ 3`). -/
theorem Phi_pos_regime_one {d : ℕ} (hd : 3 ≤ d) (hX : Xphi d < 1 / 6) {R : ℝ} (h1 : π / 2 ≤ R)
    (h2 : R ≤ 2 * π / 3) : 0 < Phi d R := by
  have hpi := pi_pos
  have hR : R < π := by linarith
  have key := Phi_closed_right hd h1 hR
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := ⟨d - 2, by omega⟩
  have hn : 1 ≤ n := by omega
  simp only [show n + 2 - 2 = n by omega, show n + 2 - 1 = n + 1 by omega] at key
  set N := ∫ t in (0 : ℝ)..π, sin t ^ n with hN
  have hN0 : 0 < N := _root_.integral_sin_pow_pos _
  set c := sin R with hc
  set s := -cos R with hs
  have hs0 : 0 ≤ s := by
    have := cos_nonpos_of_pi_div_two_le_of_le h1 (by linarith)
    rw [hs]; linarith
  have hs1 : s ≤ 1 / 2 := by
    have h23 : cos (2 * π / 3) = -(1 / 2) := by
      rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]
    have := cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) h2
    rw [h23] at this
    rw [hs]; linarith
  have hc0 : 0 < c := sin_pos_of_pos_of_lt_pi (by linarith) hR
  have hcs : c ^ 2 + s ^ 2 = 1 := by rw [hc, hs, neg_sq]; exact sin_sq_add_cos_sq R
  have hc34 : 3 / 4 < c := by nlinarith
  have hcs2 : 3 * s ≤ 2 * c := by linarith
  -- the integral term: `(n + 1) I(x) ≤ sin^{n+1} x / cos x`, `x = R − π/4`
  set x := R - π / 4 with hx
  have hr : √2 / 2 * √2 = 1 := by
    rw [div_mul_eq_mul_div, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hr0 : (0 : ℝ) < √2 / 2 := by positivity
  have hsx : sin x = (c + s) * (√2 / 2) := by
    rw [hx, sin_sub, sin_pi_div_four, cos_pi_div_four, hc, hs]; ring
  have hcx : cos x = (c - s) * (√2 / 2) := by
    rw [hx, cos_sub, sin_pi_div_four, cos_pi_div_four, hc, hs]; ring
  have hcspos : 0 < c - s := by linarith
  have hI := integral_sin_pow_le_div_cos n (x := x) (by linarith) (by linarith)
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hI' : ((n : ℝ) + 1) * ∫ t in (0 : ℝ)..x, sin t ^ n ≤
      (c + s) ^ (n + 1) * (√2 / 2) ^ n / (c - s) := by
    rw [hsx, hcx] at hI
    rw [← le_div_iff₀' hn1]
    refine hI.trans_eq ?_
    rw [mul_pow, pow_succ (√2 / 2) n]
    field_simp
  -- `T c (n+1) I ≤ 3 X (c + s)^{n+1}`
  have hX0 : 0 ≤ Xphi (n + 2) := div_nonneg (T_pos _).le (by positivity)
  have hXr : Xphi (n + 2) = T (n + 2) * (√2 / 2) ^ n := by
    have hrn : (√2 / 2) ^ n * √2 ^ n = 1 := by rw [← mul_pow, hr, one_pow]
    unfold Xphi
    rw [show n + 2 - 2 = n by omega, div_eq_iff (by positivity), mul_assoc, hrn, mul_one]
  set A := (c + s) ^ (n + 1) with hA
  have hA0 : 0 < A := by positivity
  have hterm : T (n + 2) * c * (((n : ℝ) + 1) * ∫ t in (0 : ℝ)..x, sin t ^ n) ≤
      3 * Xphi (n + 2) * A := by
    have hT0 := T_pos (n + 2)
    calc T (n + 2) * c * (((n : ℝ) + 1) * ∫ t in (0 : ℝ)..x, sin t ^ n)
        ≤ T (n + 2) * c * (A * (√2 / 2) ^ n / (c - s)) :=
          mul_le_mul_of_nonneg_left hI' (by positivity)
      _ = Xphi (n + 2) * A * (c / (c - s)) := by rw [hXr]; field_simp
      _ ≤ Xphi (n + 2) * A * 3 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_iff₀ hcspos]; linarith
      _ = 3 * Xphi (n + 2) * A := by ring
  -- `s^{n+1} ≤ A/2`
  have hB : s ^ (n + 1) ≤ A / 2 := by
    have h1' : s ^ (n + 1) ≤ ((c + s) / 2) ^ (n + 1) :=
      pow_le_pow_left₀ hs0 (by linarith) _
    have h2' : ((c + s) / 2) ^ (n + 1) = A / 2 ^ (n + 1) := by rw [div_pow]
    have h3' : A / 2 ^ (n + 1) ≤ A / 2 := by
      apply div_le_div_of_nonneg_left hA0.le (by norm_num)
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hC2 : 0 ≤ capMeasure (n + 2) (R - π / 2) :=
    aux_pr_capMeasure_nonneg (by omega) (by linarith) (by linarith)
  have hpos : 0 < ((n + 2 : ℕ) - 1 : ℝ) * N * c * Phi (n + 2) R := by
    rw [key]
    have hm : 0 ≤ ((n + 2 : ℕ) - 1 : ℝ) * N * c * capMeasure (n + 2) (R - π / 2) := by
      have : (0 : ℝ) ≤ ((n + 2 : ℕ) - 1 : ℝ) := by push_cast; linarith
      positivity
    have hsc : c - cos R = c + s := by rw [hs]; ring
    rw [hsc, ← hA]
    have hXA : 3 * Xphi (n + 2) * A < A / 2 := by nlinarith
    have e : ((n + 2 : ℕ) : ℝ) - 1 = (n : ℝ) + 1 := by push_cast; ring
    rw [e] at hm ⊢
    linarith
  have hfac : 0 < ((n + 2 : ℕ) - 1 : ℝ) * N * c := by
    have : (0 : ℝ) < ((n + 2 : ℕ) - 1 : ℝ) := by push_cast; linarith
    positivity
  exact pos_of_mul_pos_right hpos hfac.le

/-! ### Regimes (ii) and (iii): `δ = π − R ∈ (0, π/2]` -/

/-- The common lower bound of regimes (ii) and (iii) (`d ≥ 3`, `0 < δ ≤ π/2`, `R = π − δ`):
`(d − 1) Z_d sin δ Φ_d(π − δ) ≥ (sin δ + cos δ)^{d−1} − 1 − 2d sin δ`, from `C_d(R − π/2) ≥ 0`,
`C_d(R − π/4) ≤ 1`, `(d − 1) Z_d T_d = 2d` and `cos^{d−1} δ ≤ 1`. -/
theorem Phi_closed_right_lower {d : ℕ} (hd : 3 ≤ d) {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ π / 2) :
    (sin δ + cos δ) ^ (d - 1) - 1 - 2 * d * sin δ ≤
      ((d : ℝ) - 1) * (∫ t in (0 : ℝ)..π, sin t ^ (d - 2)) * sin δ * Phi d (π - δ) := by
  have hpi := pi_pos
  have key := Phi_closed_right hd (R := π - δ) (by linarith) (by linarith)
  rw [sin_pi_sub, cos_pi_sub, neg_neg, sub_neg_eq_add, add_comm (sin δ)] at key
  rw [key, add_comm (cos δ)]
  set N := ∫ t in (0 : ℝ)..π, sin t ^ (d - 2) with hN
  have hN0 : 0 < N := _root_.integral_sin_pow_pos _
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hsδ : 0 ≤ sin δ := sin_nonneg_of_nonneg_of_le_pi h0.le (by linarith)
  have hcδ : 0 ≤ cos δ := cos_nonneg_of_mem_Icc ⟨by linarith, h1⟩
  have hcδ1 : cos δ ^ (d - 1) ≤ 1 := pow_le_one₀ hcδ (cos_le_one δ)
  have hC2 : 0 ≤ capMeasure d (π - δ - π / 2) :=
    aux_pr_capMeasure_nonneg (by omega) (by linarith) (by linarith)
  -- `(d − 1) I(R − π/4) ≤ (d − 1) Z_d`
  have hIN : (∫ t in (0 : ℝ)..(π - δ - π / 4), sin t ^ (d - 2)) ≤ N := by
    have h := aux_pr_capMeasure_le_one (d := d) (by omega) (x := π - δ - π / 4) (by linarith)
      (by linarith)
    unfold capMeasure at h
    rwa [div_le_one hN0] at h
  have hZT := pred_mul_Z_mul_T hd
  have hT0 := T_pos d
  have hterm : T d * sin δ * (((d : ℝ) - 1) * ∫ t in (0 : ℝ)..(π - δ - π / 4), sin t ^ (d - 2)) ≤
      2 * d * sin δ := by
    calc T d * sin δ * (((d : ℝ) - 1) * ∫ t in (0 : ℝ)..(π - δ - π / 4), sin t ^ (d - 2))
        ≤ T d * sin δ * (((d : ℝ) - 1) * N) := by gcongr
      _ = ((d : ℝ) - 1) * N * T d * sin δ := by ring
      _ = 2 * d * sin δ := by rw [hZT]
  have hm : 0 ≤ ((d : ℝ) - 1) * N * sin δ * capMeasure d (π - δ - π / 2) := by positivity
  linarith

/-- `q ≤ sin δ + cos δ` on `[1/4, π/3]`: `(sin δ + cos δ)² = 1 + sin 2δ ≥ 1 + sin(1/2) = q²`
(`sin` on `[1/2, 2π/3]` is at least its value at `1/2`, the paper's concavity remark). -/
theorem qphi_le_sin_add_cos {δ : ℝ} (h0 : 1 / 4 ≤ δ) (h1 : δ ≤ π / 3) :
    qphi ≤ sin δ + cos δ := by
  have hpi := pi_gt_three
  have hsq : ∀ y : ℝ, (sin y + cos y) ^ 2 = 1 + sin (2 * y) := by
    intro y; rw [sin_two_mul]; nlinarith [sin_sq_add_cos_sq y]
  have hle : sin (1 / 2) ≤ sin (2 * δ) := by
    rcases le_or_gt (2 * δ) (π / 2) with h | h
    · exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) h (by linarith)
    · rw [← sin_pi_sub (2 * δ)]
      exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have hq0 : 0 ≤ qphi := by
    have := qphi_ge; linarith
  have hsc0 : 0 ≤ sin δ + cos δ := by
    have := sin_nonneg_of_nonneg_of_le_pi (x := δ) (by linarith) (by linarith)
    have := cos_nonneg_of_mem_Icc (x := δ) ⟨by linarith, by linarith⟩
    linarith
  have hq2 : qphi ^ 2 = 1 + sin (1 / 2) := by
    unfold qphi; rw [add_comm, hsq]; norm_num
  refine le_of_pow_le_pow_left₀ two_ne_zero hsc0 ?_
  rw [hq2, hsq]
  linarith

/-- **Regime (ii)'s scalar step**: `q^{d−1} − 1 − 2d > 9·10¹⁰ > 0` for every `d ≥ D`, from the two
checks of (ii) at `D`; `q^{k}(q − 1) ≥ q^{D−1} ln q > 2` makes the sequence increase. -/
theorem qphi_pow_sub_pos {D d : ℕ} (hD : 1 ≤ D) (hDd : D ≤ d)
    (h1 : 2 < qphi ^ (D - 1) * Real.log qphi) (h2 : 9e10 < qphi ^ (D - 1) - 1 - 2 * (D : ℝ)) :
    9e10 < qphi ^ (d - 1) - 1 - 2 * (d : ℝ) := by
  have hq := qphi_ge
  have hq1 : 1 ≤ qphi := le_trans (by norm_num) hq
  have hq0 : 0 < qphi := by linarith
  have hlog : Real.log qphi ≤ qphi - 1 := log_le_sub_one_of_pos hq0
  induction d, hDd using Nat.le_induction with
  | base => exact h2
  | succ k hk ih =>
    have hk1 : 1 ≤ k := le_trans hD hk
    have hpow : qphi ^ (D - 1) ≤ qphi ^ (k - 1) := pow_le_pow_right₀ hq1 (by omega)
    have hpD : 0 ≤ qphi ^ (D - 1) := by positivity
    have hstep : 2 < qphi ^ (k - 1) * (qphi - 1) := by
      calc (2 : ℝ) < qphi ^ (D - 1) * Real.log qphi := h1
        _ ≤ qphi ^ (D - 1) * (qphi - 1) := mul_le_mul_of_nonneg_left hlog hpD
        _ ≤ qphi ^ (k - 1) * (qphi - 1) := mul_le_mul_of_nonneg_right hpow (by linarith)
    rw [show k + 1 - 1 = (k - 1) + 1 by omega, pow_succ]
    push_cast
    nlinarith

/-- `log(1 + v) ≥ v − v²/2` for `v ≥ 0` (the derivative of the difference is `v²/(1 + v) ≥ 0`). -/
theorem le_log_one_add {v : ℝ} (hv : 0 ≤ v) : v - v ^ 2 / 2 ≤ Real.log (1 + v) := by
  let f : ℝ → ℝ := fun v => Real.log (1 + v) - v + v ^ 2 / 2
  have hderiv : ∀ x ∈ Ici (0 : ℝ),
      HasDerivAt f (1 / (1 + x) - 1 + x) x := by
    intro x hx
    have hx' : (0 : ℝ) < 1 + x := by simp only [mem_Ici] at hx; linarith
    have h1 : HasDerivAt (fun v : ℝ => 1 + v) 1 x := (hasDerivAt_id x).const_add 1
    have h2 := (h1.log hx'.ne').sub (hasDerivAt_id x)
    have h3 := h2.add ((hasDerivAt_pow 2 x).div_const 2)
    convert h3 using 1
    · funext y
      simp only [f, Pi.add_apply, Pi.sub_apply, id]
    · push_cast
      ring
  have hmono : MonotoneOn f (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun x hx => (hderiv x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hderiv x (interior_subset hx)).hasDerivWithinAt) ?_
    intro x hx
    rw [interior_Ici, mem_Ioi] at hx
    have : 1 / (1 + x) - 1 + x = x ^ 2 / (1 + x) := by field_simp; ring
    rw [this]
    positivity
  have h := hmono (Set.mem_Ici.2 le_rfl) hv hv
  have hf0 : f 0 = 0 := by simp [f]
  simp only [f] at h hf0
  rw [hf0] at h
  linarith

/-- **Regime (iii)'s scalar step**: for `0 < a ≤ δ ≤ 1/4`, `(1 + δ − δ²)^{d−1} > 1 + 2dδ`, given
`L(a), L(1/4) ≥ 2.375 d` for `L(δ) = (d − 1)(1 − 2δ)(1 + 2dδ)` and `G(a) > 0` for
`G(δ) = (d − 1) ln(1 + δ − δ²) − ln(1 + 2dδ)`. `L` is concave, so `L ≥ 2.375 d` on `[a, 1/4]`;
there `2d(1 + δ − δ²) ≤ 2.375 d`, so `G′ ≥ 0` and `G(δ) ≥ G(a) > 0`. -/
theorem one_add_lt_pow_regime_three {d : ℕ} (hd : 2 ≤ d) {a : ℝ} (ha0 : 0 < a)
    (hLa : 2.375 * (d : ℝ) ≤ ((d : ℝ) - 1) * (1 - 2 * a) * (1 + 2 * d * a))
    (hLb : 2.375 * (d : ℝ) ≤ ((d : ℝ) - 1) * (1 - 2 * (1 / 4)) * (1 + 2 * d * (1 / 4)))
    (hG : 0 < ((d : ℝ) - 1) * Real.log (1 + a - a ^ 2) - Real.log (1 + 2 * d * a))
    {δ : ℝ} (h1 : a ≤ δ) (h2 : δ ≤ 1 / 4) :
    1 + 2 * d * δ < (1 + δ - δ ^ 2) ^ (d - 1) := by
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  set G : ℝ → ℝ := fun δ => ((d : ℝ) - 1) * Real.log (1 + δ - δ ^ 2) - Real.log (1 + 2 * d * δ)
    with hGdef
  have hderiv : ∀ x ∈ Icc (0 : ℝ) (1 / 4), HasDerivAt G
      (((d : ℝ) - 1) * ((1 - 2 * x) / (1 + x - x ^ 2)) - 2 * d / (1 + 2 * d * x)) x := by
    intro x hx
    have hp1 : (0 : ℝ) < 1 + x - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hp2 : (0 : ℝ) < 1 + 2 * d * x := by nlinarith [hx.1]
    have h1' : HasDerivAt (fun x : ℝ => 1 + x - x ^ 2) (1 - 2 * x) x := by
      have := ((hasDerivAt_id x).const_add 1).sub (hasDerivAt_pow 2 x)
      convert this using 1
      · funext y; simp only [Pi.sub_apply, id]
      · push_cast; ring
    have h2' : HasDerivAt (fun x : ℝ => 1 + 2 * d * x) (2 * d) x := by
      have := ((hasDerivAt_id x).const_mul (2 * (d : ℝ))).const_add 1
      convert this using 1 <;> simp
    exact ((h1'.log hp1.ne').const_mul ((d : ℝ) - 1)).sub (h2'.log hp2.ne')
  have hmono : MonotoneOn G (Icc a (1 / 4)) := by
    have hsub : Icc a (1 / 4) ⊆ Icc (0 : ℝ) (1 / 4) := Icc_subset_Icc ha0.le le_rfl
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a (1 / 4))
      (fun x hx => (hderiv x (hsub hx)).continuousAt.continuousWithinAt)
      (fun x hx => (hderiv x (hsub (interior_subset hx))).hasDerivWithinAt) ?_
    intro x hx
    rw [interior_Icc] at hx
    have hx0 : 0 < x := lt_trans ha0 hx.1
    have hp1 : (0 : ℝ) < 1 + x - x ^ 2 := by nlinarith [hx.2]
    have hp2 : (0 : ℝ) < 1 + 2 * d * x := by positivity
    -- `L(x) ≥ 2.375 d` by concavity, and `2d(1 + x − x²) ≤ 2.375 d`
    have hba : 0 < 1 / 4 - a := by linarith [hx.1, hx.2]
    have hconc : (1 / 4 - a) * (((d : ℝ) - 1) * (1 - 2 * x) * (1 + 2 * d * x)) =
        (1 / 4 - x) * (((d : ℝ) - 1) * (1 - 2 * a) * (1 + 2 * d * a)) +
        (x - a) * (((d : ℝ) - 1) * (1 - 2 * (1 / 4)) * (1 + 2 * d * (1 / 4))) +
        4 * d * ((d : ℝ) - 1) * (x - a) * (1 / 4 - x) * (1 / 4 - a) := by ring
    have hL : 2.375 * (d : ℝ) ≤ ((d : ℝ) - 1) * (1 - 2 * x) * (1 + 2 * d * x) := by
      have e1 : 0 ≤ 1 / 4 - x := by linarith [hx.2]
      have e2 : 0 ≤ x - a := by linarith [hx.1]
      have e3 : 0 ≤ 4 * d * ((d : ℝ) - 1) * (x - a) * (1 / 4 - x) * (1 / 4 - a) := by
        have : (0 : ℝ) ≤ (d : ℝ) - 1 := by linarith
        positivity
      refine le_of_mul_le_mul_left ?_ hba
      rw [hconc]
      nlinarith [mul_le_mul_of_nonneg_left hLa e1, mul_le_mul_of_nonneg_left hLb e2]
    have hR : 2 * (d : ℝ) * (1 + x - x ^ 2) ≤ 2.375 * d := by nlinarith [hx.2]
    have : 2 * (d : ℝ) / (1 + 2 * d * x) ≤ ((d : ℝ) - 1) * ((1 - 2 * x) / (1 + x - x ^ 2)) := by
      rw [div_le_iff₀ hp2, mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ hp1]
      linarith
    linarith
  have hGδ : G a ≤ G δ := hmono ⟨le_rfl, h1.trans h2⟩ ⟨h1, h2⟩ h1
  have hpos : 0 < G δ := lt_of_lt_of_le hG hGδ
  have hδ0 : 0 < δ := lt_of_lt_of_le ha0 h1
  have hp1 : (0 : ℝ) < 1 + δ - δ ^ 2 := by nlinarith
  have hp2 : (0 : ℝ) < 1 + 2 * d * δ := by positivity
  rw [← Real.log_lt_log_iff hp2 (by positivity), Real.log_pow,
    Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  simp only [hGdef] at hpos
  linarith

/-! ### Regime (iv): `R_max(d+1, γ₀) ≤ π − x₀/d` -/

/-- `a = γ₀/2` has `sin² a = 1/8` and `cos² a = 7/8` (`cos γ₀ = 3/4`), and `0 < a ≤ π/8`. -/
private lemma aux_pr_half_gamma0 :
    sin (gamma0 / 2) ^ 2 = 1 / 8 ∧ cos (gamma0 / 2) ^ 2 = 7 / 8 ∧ 0 < gamma0 / 2 ∧
      gamma0 / 2 ≤ π / 8 := by
  have hc : cos gamma0 = 3 / 4 := Real.cos_arccos (by norm_num) (by norm_num)
  have h2 : cos (2 * (gamma0 / 2)) = 2 * cos (gamma0 / 2) ^ 2 - 1 := cos_two_mul _
  rw [show 2 * (gamma0 / 2) = gamma0 by ring, hc] at h2
  have hsc := sin_sq_add_cos_sq (gamma0 / 2)
  have hle : gamma0 ≤ π / 4 := by
    unfold gamma0
    rw [Real.arccos_le_pi_div_four]
    have : √2 ≤ 3 / 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    linarith
  refine ⟨by linarith, by linarith, by linarith [gamma0_pos], by linarith⟩

/-- **Regime (iv)**: `R_max(d+1, γ₀) ≤ π − x₀/d`, given `0 < x₀ ≤ d/4` and
`2√2 x₀ e^{√7 x₀} ≤ d` (`d ≥ 3`). With `a = γ₀/2`, `δ = x₀/d` and `n = d − 2`: `I(a + δ) − I(a) ≤
δ sin^n(a + δ)`, `I(a) ≥ sin^{n+1}a/(n+1)`, and `sin(a + δ) = sin a (cos δ + √7 sin δ) ≤
sin a (1 + √7 δ) ≤ sin a e^{√7 δ}`, so `I(a + δ) ≤ (d + 1) I(a)`. -/
theorem Rmax_le_regime_four {d : ℕ} (hd : 3 ≤ d) {x₀ : ℝ} (hx0 : 0 < x₀)
    (hx1 : x₀ / d ≤ 1 / 4) (hE : 2 * √2 * x₀ * Real.exp (√7 * x₀) ≤ d) :
    Rmax d (d + 1) gamma0 ≤ π - x₀ / d := by
  have hpi := pi_gt_three
  obtain ⟨hsa2, hca2, ha0, ha8⟩ := aux_pr_half_gamma0
  set a := gamma0 / 2 with ha
  have hdR : (3 : ℝ) ≤ d := by exact_mod_cast hd
  set δ := x₀ / d with hδ
  have hδ0 : 0 < δ := by positivity
  have hsa : 0 < sin a := sin_pos_of_pos_of_lt_pi ha0 (by linarith)
  have hca : 0 < cos a := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  -- `cos a = √7 sin a` and `2√2 sin a ≥ 1`
  have hca7 : cos a = √7 * sin a := by
    rw [← Real.sqrt_sq hca.le, ← Real.sqrt_sq hsa.le, ← Real.sqrt_mul (by norm_num), hca2, hsa2]
    norm_num
  have hsa8 : 1 ≤ 2 * √2 * sin a := by
    have h22 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsq : (2 * √2 * sin a) ^ 2 = 1 := by rw [mul_pow, mul_pow, h22, hsa2]; norm_num
    have : 0 < 2 * √2 * sin a := by positivity
    nlinarith
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := ⟨d - 2, by omega⟩
  have hn2 : n + 2 - 2 = n := by omega
  set b := a + δ with hb
  have hbπ : b ≤ π / 2 := by linarith
  have hI : ∀ x y : ℝ, IntervalIntegrable (fun t => sin t ^ n) volume x y :=
    fun x y => (by fun_prop : Continuous fun t => sin t ^ n).intervalIntegrable x y
  -- `∫_a^b sin^n ≤ δ sin^n b`
  have hup : ∫ t in a..b, sin t ^ n ≤ δ * sin b ^ n := by
    have h := intervalIntegral.integral_mono_on (by linarith : a ≤ b) (hI a b)
      (g := fun _ => sin b ^ n) (continuous_const.intervalIntegrable (μ := volume) a b)
      fun t ht => by
        have h0 : 0 ≤ sin t := sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1])
          (by linarith [ht.2])
        exact pow_le_pow_left₀ h0 (sin_le_sin_of_le_of_le_pi_div_two (by linarith [ht.1])
          hbπ ht.2) n
    rw [intervalIntegral.integral_const, smul_eq_mul, hb, add_sub_cancel_left] at h
    exact h
  -- `I(a) ≥ sin^{n+1} a/(n + 1)`
  have hlow : sin a ^ (n + 1) / ((n : ℝ) + 1) ≤ ∫ t in (0 : ℝ)..a, sin t ^ n := by
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) a, HasDerivAt
        (fun t => sin t ^ (n + 1) / ((n : ℝ) + 1)) (sin t ^ n * cos t) t := by
      intro t _
      have h := ((Real.hasDerivAt_sin t).pow (n + 1)).div_const ((n : ℝ) + 1)
      convert h using 1
      have : (n : ℝ) + 1 ≠ 0 := by positivity
      push_cast
      field_simp
    have heq : ∫ t in (0 : ℝ)..a, sin t ^ n * cos t = sin a ^ (n + 1) / ((n : ℝ) + 1) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((by fun_prop : Continuous fun t => sin t ^ n * cos t).intervalIntegrable _ _)]
      simp
    rw [← heq]
    refine intervalIntegral.integral_mono_on ha0.le
      ((by fun_prop : Continuous fun t => sin t ^ n * cos t).intervalIntegrable _ _) (hI 0 a)
      fun t ht => ?_
    have hs0 : 0 ≤ sin t ^ n :=
      pow_nonneg (sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2])) n
    calc sin t ^ n * cos t ≤ sin t ^ n * 1 := mul_le_mul_of_nonneg_left (cos_le_one t) hs0
      _ = sin t ^ n := mul_one _
  -- `sin^n b ≤ sin^n a · e^{√7 x₀}`
  have hsb0 : 0 ≤ sin b := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hsb : sin b ≤ sin a * Real.exp (√7 * δ) := by
    have h1 : sin b = sin a * cos δ + cos a * sin δ := by rw [hb, sin_add]
    have h2 : sin δ ≤ δ := sin_le hδ0.le
    have h3 : 1 + √7 * δ ≤ Real.exp (√7 * δ) := by
      have := add_one_le_exp (√7 * δ); linarith
    rw [h1, hca7]
    have h4 : sin a * cos δ ≤ sin a := by
      have := cos_le_one δ; nlinarith
    have h5 : √7 * sin a * sin δ ≤ √7 * sin a * δ :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    nlinarith
  have hE' : Real.exp (√7 * δ) ^ n ≤ Real.exp (√7 * x₀) := by
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    have hnδ : (n : ℝ) * δ ≤ x₀ := by
      rw [hδ]; push_cast
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    have h7 : 0 ≤ √7 := Real.sqrt_nonneg 7
    nlinarith
  have hsbn : sin b ^ n ≤ sin a ^ n * Real.exp (√7 * x₀) := by
    calc sin b ^ n ≤ (sin a * Real.exp (√7 * δ)) ^ n := pow_le_pow_left₀ hsb0 hsb n
      _ = sin a ^ n * Real.exp (√7 * δ) ^ n := mul_pow _ _ _
      _ ≤ sin a ^ n * Real.exp (√7 * x₀) := mul_le_mul_of_nonneg_left hE' (by positivity)
  -- `δ sin^n b ≤ d · I(a)`
  have hkey : δ * sin b ^ n ≤ ((n + 2 : ℕ) : ℝ) * ∫ t in (0 : ℝ)..a, sin t ^ n := by
    have hd0 : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
    have hEx : x₀ * Real.exp (√7 * x₀) ≤ ((n + 2 : ℕ) : ℝ) * sin a := by
      have hx := mul_le_mul_of_nonneg_left hsa8
        (by positivity : (0 : ℝ) ≤ x₀ * Real.exp (√7 * x₀))
      nlinarith
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    calc δ * sin b ^ n ≤ δ * (sin a ^ n * Real.exp (√7 * x₀)) :=
          mul_le_mul_of_nonneg_left hsbn hδ0.le
      _ = sin a ^ n * (x₀ * Real.exp (√7 * x₀)) / ((n + 2 : ℕ) : ℝ) := by rw [hδ]; ring
      _ ≤ sin a ^ n * (((n + 2 : ℕ) : ℝ) * sin a) / ((n + 2 : ℕ) : ℝ) := by gcongr
      _ = sin a ^ (n + 1) := by rw [pow_succ]; field_simp
      _ ≤ ((n + 2 : ℕ) : ℝ) * (sin a ^ (n + 1) / ((n : ℝ) + 1)) := by
          rw [mul_div_assoc', le_div_iff₀ hn1]
          push_cast
          nlinarith [pow_pos hsa (n + 1)]
      _ ≤ ((n + 2 : ℕ) : ℝ) * ∫ t in (0 : ℝ)..a, sin t ^ n :=
          mul_le_mul_of_nonneg_left hlow hd0.le
  -- assemble with `Rmax_le_of_bounds`
  have hγ := gamma0_le_half_pi
  refine Cert1D.Rmax_le_of_bounds (by omega) le_rfl le_rfl gamma0_pos.le (by linarith)
    (by linarith) (by linarith) ?_
  have hN0 : 0 < ∫ t in (0 : ℝ)..π, sin t ^ n := _root_.integral_sin_pow_pos _
  rw [show π + gamma0 / 2 - (π - δ) = b by rw [hb, ha]; ring]
  unfold capMeasure
  rw [hn2, mul_div_assoc', div_le_div_iff_of_pos_right hN0,
    ← intervalIntegral.integral_add_adjacent_intervals (hI 0 a) (hI a b)]
  push_cast at hkey ⊢
  linarith

/-! ### Carrying the checks from `D` to `d ≥ D` -/

/-- The two consequences of the checks that are not checks themselves: `x₀ > 0` (from the first
check of (iii): if `x₀ ≤ 0` then `(1 − 2x₀/D)(1 + 2x₀) ≤ 1`, so the left side is at most
`D − 1 < 2.375 D`), hence `1 + 2x₀ > 2.375`; and `x₀ ≤ D/4` (from (iv), as
`2√2 e^{√7 x₀} ≥ 2.8 (1 + 2.6 · 0.6875) > 4`). -/
theorem x0_bounds_of_checks {D : ℕ} {x₀ : ℝ} (hD : 100 ≤ D)
    (cL1 : 2.375 * (D : ℝ) < ((D : ℝ) - 1) * (1 - 2 * x₀ / D) * (1 + 2 * x₀))
    (cIV : 1 + 2 * √2 * x₀ * Real.exp (√7 * x₀) ≤ (D : ℝ) + 1) :
    0 < x₀ ∧ x₀ ≤ D / 4 := by
  have hDR : (100 : ℝ) ≤ D := by exact_mod_cast hD
  have hD0 : (0 : ℝ) < D := by linarith
  set w := 2 * x₀ / D with hw
  have hx0 : 0 < x₀ := by
    by_contra hneg
    push Not at hneg
    have hw0 : w ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hD0.le
    have hw2 : 2 * x₀ ≤ w := by rw [hw, le_div_iff₀ hD0]; nlinarith
    have hP : (1 - w) * (1 + 2 * x₀) ≤ 1 := by
      rcases le_or_gt 0 (1 + 2 * x₀) with h | h
      · nlinarith [mul_nonneg_of_nonpos_of_nonpos hw0 hneg]
      · nlinarith [mul_neg_of_pos_of_neg (by linarith : (0 : ℝ) < 1 - w) h]
    have : ((D : ℝ) - 1) * ((1 - w) * (1 + 2 * x₀)) ≤ (D : ℝ) - 1 :=
      by nlinarith [mul_le_mul_of_nonneg_left hP (by linarith : (0 : ℝ) ≤ (D : ℝ) - 1)]
    nlinarith
  have hx1 : 2.375 < 1 + 2 * x₀ := by
    have hw0 : 0 < w := by positivity
    by_contra hneg
    push Not at hneg
    have hpos : 0 < 1 + 2 * x₀ := by linarith
    have hDw : ((D : ℝ) - 1) * (1 - w) ≤ D := by nlinarith
    have := mul_le_mul_of_nonneg_right hDw hpos.le
    nlinarith
  have hs2 : (1.4 : ℝ) ≤ √2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hs7 : (2.6 : ℝ) ≤ √7 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hEge : 1 + √7 * x₀ ≤ Real.exp (√7 * x₀) := by
    have := add_one_le_exp (√7 * x₀); linarith
  have hEge' : (2.7 : ℝ) ≤ Real.exp (√7 * x₀) := by nlinarith
  have h28 : 2.8 * x₀ * 2.7 ≤ 2 * √2 * x₀ * Real.exp (√7 * x₀) := by
    have := mul_le_mul (mul_le_mul_of_nonneg_right (by linarith : (2.8 : ℝ) ≤ 2 * √2) hx0.le)
      hEge' (by norm_num) (by positivity)
    linarith
  exact ⟨hx0, by linarith⟩

/-- `1 − u/D ≤ 1 − u/d` for `u ≥ 0`, `0 < D ≤ d`. -/
private lemma aux_pr_one_sub_div_le {D d u : ℝ} (hD : 0 < D) (hDd : D ≤ d) (hu : 0 ≤ u) :
    1 - u / D ≤ 1 - u / d := by
  have : u / d ≤ u / D := div_le_div_of_nonneg_left hu hD hDd
  linarith

/-- The three checks of regime (iii), carried from `D` to `d ≥ D` at `a = x₀/d`: `L(a) ≥ 2.375 d`,
`L(1/4) ≥ 2.375 d` and `G(a) > 0`. Each `d`-dependent factor `1 − u/d` (`u = 1, 2x₀, 1.5x₀`)
is non-decreasing in `d` and non-negative at `D` (as `x₀ ≤ D/4`); `G(a) ≥ x₀(1 − 1/d)(1 − 1.5x₀/d)
− ln(1 + 2x₀)` by `ln(1 + v) ≥ v − v²/2` at `v = a − a²`. -/
theorem checks_three_of {D d : ℕ} {x₀ : ℝ} (hD : 100 ≤ D) (hd : D ≤ d) (hx0 : 0 < x₀)
    (hxD : x₀ ≤ D / 4)
    (cL1 : 2.375 * (D : ℝ) < ((D : ℝ) - 1) * (1 - 2 * x₀ / D) * (1 + 2 * x₀))
    (cL2 : 2.375 * (D : ℝ) < ((D : ℝ) - 1) * (1 + (D : ℝ) / 2) / 2)
    (cG : 0.0041 ≤ x₀ * (1 - 1 / (D : ℝ)) * (1 - 1.5 * x₀ / D) - Real.log (1 + 2 * x₀)) :
    2.375 * (d : ℝ) ≤ ((d : ℝ) - 1) * (1 - 2 * (x₀ / d)) * (1 + 2 * d * (x₀ / d)) ∧
      2.375 * (d : ℝ) ≤ ((d : ℝ) - 1) * (1 - 2 * (1 / 4)) * (1 + 2 * d * (1 / 4)) ∧
      0 < ((d : ℝ) - 1) * Real.log (1 + x₀ / d - (x₀ / d) ^ 2) -
        Real.log (1 + 2 * d * (x₀ / d)) := by
  have hDR : (100 : ℝ) ≤ D := by exact_mod_cast hD
  have hdD : (D : ℝ) ≤ d := by exact_mod_cast hd
  have hD0 : (0 : ℝ) < D := by linarith
  have hd0 : (0 : ℝ) < d := by linarith
  have h2x : 2 * (d : ℝ) * (x₀ / d) = 2 * x₀ := by field_simp
  have g1 : 0 ≤ 1 - 1 / (D : ℝ) := by rw [sub_nonneg, div_le_one hD0]; linarith
  have f1 := aux_pr_one_sub_div_le hD0 hdD (u := 1) (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · have g2 : 0 ≤ 1 - 2 * x₀ / (D : ℝ) := by rw [sub_nonneg, div_le_one hD0]; linarith
    have f2 := aux_pr_one_sub_div_le hD0 hdD (u := 2 * x₀) (by linarith)
    have e1 : ((d : ℝ) - 1) * (1 - 2 * (x₀ / d)) * (1 + 2 * d * (x₀ / d)) =
        d * ((1 - 1 / d) * (1 - 2 * x₀ / d) * (1 + 2 * x₀)) := by
      rw [h2x]; field_simp
    have e2 : ((D : ℝ) - 1) * (1 - 2 * x₀ / D) * (1 + 2 * x₀) =
        D * ((1 - 1 / D) * (1 - 2 * x₀ / D) * (1 + 2 * x₀)) := by field_simp
    rw [e2] at cL1
    have hk : 2.375 < (1 - 1 / D) * (1 - 2 * x₀ / D) * (1 + 2 * x₀) := by
      by_contra hneg; push Not at hneg
      have := mul_le_mul_of_nonneg_left hneg hD0.le
      linarith
    have hm : (1 - 1 / D) * (1 - 2 * x₀ / D) * (1 + 2 * x₀) ≤
        (1 - 1 / d) * (1 - 2 * x₀ / d) * (1 + 2 * x₀) := by
      have h12 := mul_le_mul f1 f2 g2 (g1.trans f1)
      exact mul_le_mul_of_nonneg_right h12 (by linarith)
    rw [e1]
    have := mul_le_mul_of_nonneg_left (hk.le.trans hm) hd0.le
    linarith
  · -- `(d − 1)(1 + d/2)/2 − 2.375 d` is non-decreasing for `d ≥ 5`
    have : ((d : ℝ) - 1) * (1 + (d : ℝ) / 2) / 2 - ((D : ℝ) - 1) * (1 + (D : ℝ) / 2) / 2 ≥
        2.375 * (d - D) := by nlinarith
    nlinarith
  · have ha0 : 0 < x₀ / d := by positivity
    have ha1 : x₀ / d ≤ 1 / 4 := by rw [div_le_iff₀ hd0]; linarith
    set a := x₀ / d with ha
    have hv0 : 0 ≤ a - a ^ 2 := by nlinarith
    have hlog := le_log_one_add hv0
    rw [show 1 + (a - a ^ 2) = 1 + a - a ^ 2 by ring] at hlog
    have hva : a - 1.5 * a ^ 2 ≤ (a - a ^ 2) - (a - a ^ 2) ^ 2 / 2 := by nlinarith
    have e : ((d : ℝ) - 1) * (a - 1.5 * a ^ 2) = x₀ * (1 - 1 / d) * (1 - 1.5 * x₀ / d) := by
      rw [ha]; field_simp
    have g2 : 0 ≤ 1 - 1.5 * x₀ / (D : ℝ) := by rw [sub_nonneg, div_le_one hD0]; linarith
    have f2 := aux_pr_one_sub_div_le hD0 hdD (u := 1.5 * x₀) (by linarith)
    have hm : x₀ * (1 - 1 / D) * (1 - 1.5 * x₀ / D) ≤ x₀ * (1 - 1 / d) * (1 - 1.5 * x₀ / d) := by
      have h12 := mul_le_mul f1 f2 g2 (g1.trans f1)
      have := mul_le_mul_of_nonneg_left h12 hx0.le
      linarith [mul_assoc x₀ (1 - 1 / (D : ℝ)) (1 - 1.5 * x₀ / D),
        mul_assoc x₀ (1 - 1 / (d : ℝ)) (1 - 1.5 * x₀ / d)]
    have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := by linarith
    have h3 : ((d : ℝ) - 1) * (a - 1.5 * a ^ 2) ≤ ((d : ℝ) - 1) * Real.log (1 + a - a ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hd1
    rw [h2x]
    linarith

/-- **Regime (ii)**: for `δ ∈ [1/4, π/3]` and `d ≥ D`,
`(sin δ + cos δ)^{d−1} − 1 − 2d sin δ > 0`. -/
theorem regime_two_pos {D d : ℕ} (hD : 1 ≤ D) (hd : D ≤ d)
    (cq1 : 2 < qphi ^ (D - 1) * Real.log qphi) (cq2 : 9e10 < qphi ^ (D - 1) - 1 - 2 * (D : ℝ))
    {δ : ℝ} (h0 : 1 / 4 ≤ δ) (h1 : δ ≤ π / 3) :
    0 < (sin δ + cos δ) ^ (d - 1) - 1 - 2 * d * sin δ := by
  have hq := qphi_le_sin_add_cos h0 h1
  have hq0 : 0 ≤ qphi := by have := qphi_ge; linarith
  have hpow : qphi ^ (d - 1) ≤ (sin δ + cos δ) ^ (d - 1) := pow_le_pow_left₀ hq0 hq _
  have hrec := qphi_pow_sub_pos hD hd cq1 cq2
  have hs1 : sin δ ≤ 1 := sin_le_one δ
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have : 2 * (d : ℝ) * sin δ ≤ 2 * d := by nlinarith
  linarith

/-- **Regime (iii)**: for `δ ∈ [a, 1/4]`, `a > 0`, given the three checks at `a`,
`(sin δ + cos δ)^{d−1} − 1 − 2d sin δ > 0` (`sin δ ≤ δ`, `sin δ + cos δ ≥ 1 + δ − δ²` from
`sin δ > δ − δ³/6` and `cos δ ≥ 1 − δ²/2`). -/
theorem regime_three_pos {d : ℕ} (hd : 2 ≤ d) {a : ℝ} (ha0 : 0 < a)
    (hLa : 2.375 * (d : ℝ) ≤ ((d : ℝ) - 1) * (1 - 2 * a) * (1 + 2 * d * a))
    (hLb : 2.375 * (d : ℝ) ≤ ((d : ℝ) - 1) * (1 - 2 * (1 / 4)) * (1 + 2 * d * (1 / 4)))
    (hG : 0 < ((d : ℝ) - 1) * Real.log (1 + a - a ^ 2) - Real.log (1 + 2 * d * a))
    {δ : ℝ} (h1 : a ≤ δ) (h2 : δ ≤ 1 / 4) :
    0 < (sin δ + cos δ) ^ (d - 1) - 1 - 2 * d * sin δ := by
  have hδ0 : 0 < δ := lt_of_lt_of_le ha0 h1
  have hsc : 1 + δ - δ ^ 2 ≤ sin δ + cos δ := by
    have h3 := sin_gt_sub_cube hδ0
    have h4 := one_sub_sq_div_two_le_cos (x := δ)
    have h5 : δ ^ 3 / 6 ≤ δ ^ 2 / 2 := by
      have : δ ^ 3 = δ * δ ^ 2 := by ring
      rw [this]
      have := mul_le_mul_of_nonneg_right (by linarith : δ ≤ 3) (sq_nonneg δ)
      linarith
    linarith
  have hp0 : 0 ≤ 1 + δ - δ ^ 2 := by nlinarith
  have h3 := one_add_lt_pow_regime_three hd ha0 hLa hLb hG h1 h2
  have hpow : (1 + δ - δ ^ 2) ^ (d - 1) ≤ (sin δ + cos δ) ^ (d - 1) := pow_le_pow_left₀ hp0 hsc _
  have hsl : sin δ ≤ δ := sin_le hδ0.le
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have : 2 * (d : ℝ) * sin δ ≤ 2 * d * δ := by nlinarith
  linarith

/-! ### The lemma -/

/-- **`Φ_d > 0` on `[π/2, R_max(d+1, γ₀)]`, parametric** in `(D, x₀)`; the same statement as
`Sausage.AllD.Phi_pos_right_of` of the full formalization. From the checks: `x₀ > 0` and `x₀ ≤ D/4`
(`x0_bounds_of_checks`); then (iv) puts `R ≤ π − x₀/d`, and (i)–(iii) cover
`[π/2, π − x₀/d]`. -/
theorem Phi_pos_right_of_aux {D : ℕ} {x₀ : ℝ} (hD : 100 ≤ D) (hc : PhiRChecks D x₀) {d : ℕ}
    (hd : D ≤ d) {R : ℝ} (h1 : π / 2 ≤ R) (h2 : R ≤ Rmax d (d + 1) gamma0) : 0 < Phi d R := by
  obtain ⟨cX, cq1, cq2, cL1, cL2, cG, cIV⟩ := hc
  obtain ⟨hx0, hxD⟩ := x0_bounds_of_checks hD cL1 cIV
  have hpi := pi_gt_three
  have hDR : (100 : ℝ) ≤ D := by exact_mod_cast hD
  have hdD : (D : ℝ) ≤ d := by exact_mod_cast hd
  have hd3 : 3 ≤ d := by omega
  have hd0 : (0 : ℝ) < d := by linarith
  have ha0 : 0 < x₀ / d := by positivity
  have ha1 : x₀ / d ≤ 1 / 4 := by rw [div_le_iff₀ hd0]; linarith
  -- (iv)
  have hRπ : R ≤ π - x₀ / d := h2.trans (Rmax_le_regime_four hd3 hx0 ha1 (by linarith))
  rcases le_or_gt R (2 * π / 3) with hR1 | hR1
  · -- (i)
    have hX := (Xphi_anti (by omega) hd).trans_lt cX
    exact Phi_pos_regime_one hd3 (by linarith) h1 hR1
  -- (ii) and (iii), with `δ = π − R`
  have hlow := Phi_closed_right_lower hd3 (δ := π - R) (by linarith) (by linarith)
  rw [sub_sub_cancel] at hlow
  have hsδ : 0 < sin (π - R) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hN0 : 0 < ∫ t in (0 : ℝ)..π, sin t ^ (d - 2) := _root_.integral_sin_pow_pos _
  refine pos_of_mul_pos_right (lt_of_lt_of_le ?_ hlow) (by positivity)
  rcases le_or_gt (π - R) (1 / 4) with hδ4 | hδ4
  · obtain ⟨hLa, hLb, hG⟩ := checks_three_of hD hd hx0 hxD cL1 cL2 cG
    exact regime_three_pos (by omega) ha0 hLa hLb hG (by linarith) hδ4
  · exact regime_two_pos (by omega) hd cq1 cq2 hδ4.le (by linarith)

end Sausage.AllD
