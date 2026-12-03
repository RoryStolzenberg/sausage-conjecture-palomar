module

public import SausageLean.Cert1D.PairAcute
public import SausageLean.Cert1D.GhatClosed
public import SausageLean.KeyProp
public import SausageLean.AllD.Constants

@[expose] public section

/-!
# The closed-form lower bound on `Γ₂` at every `γ ∈ (0, π]`, and `Γ₂ > 0` on `[γ₀, π)`
for `d ≥ 8`

The paper's closed-form bound on `Γ₂` reads: "Let `d ≥ 3`. For `0 < γ ≤ π`,
`Γ₂(γ) ≥ ((π − γ) − K_d cot(γ/2))/π`, with equality for `π/2 ≤ γ ≤ π`. In particular `Γ₂ > 0`
on `[π/2, π)` and `Γ₂(π) = 0`, and if `d ≥ 8`, then `Γ₂ > 0` on `[γ₀, π)`."

The equality on `[π/2, π]` is `Sausage.pair_rung_closed`. On the acute side the rank-2 reduction
`Sausage.Cert1D.Mnear_pair_acute` gives `𝔐({η, η′}, 2) = (K_d/π) ∫_0^{γ/2} Ĝ − γ/π`, and as in
the paper:

* `Ĝ ≤ csc²` on `(0, π/2]`: equality on `[π/4, π/2)` (`Ghat_eq_csc_sq`) and at `π/2`
  (`Ghat_eq_one`); below `π/4` the closed form `Ĝ = GhatCF` (`Ghat_eq_cf`) is
  `(q/c)^{d−2}/c² + (1 − (q/c)^{d−2})/s²` with `c = cos m ≥ s = sin m`, so `Ĝ ≤ 1/s²`;
* `∫_0^{π/2} Ĝ = π/K_d` (`integral_Ghat_half_pi`) and `∫_x^{π/2} csc² = cot x`, so
  `∫_0^{γ/2} Ĝ ≥ π/K_d − cot(γ/2)`, which is the bound.

For the sign at `d ≥ 8` on `[γ₀, π/2]` the paper uses that `ξ(γ) = (π − γ) tan(γ/2)` is
increasing. This file proves the comparison `ξ(γ) ≥ ξ(γ₀)` that is used, without derivatives:
with `a = γ/2`, `b = γ₀/2`,
`(π − γ) sin a cos b − (π − γ₀) sin b cos a = (π − γ) sin(a − b) − (γ − γ₀) sin b cos a
  ≥ (γ − γ₀)/2 − (γ − γ₀)/2 = 0`,
by Jordan's inequality `sin y ≥ 2y/π` (with `π − γ ≥ π/2`) and `sin b ≤ 1/2`. Then
`ξ(γ₀) = (π − γ₀)/√7 > K_d` because `(π − γ₀)² ≥ (3π/4)² > 7π/4 ≥ 7 K_d²`, using
`γ₀ ≤ π/4` and `d K_d² ≤ 2π` (`mul_K_sq_le`). The paper instead bounds `K_d` by
`K_8 = 105π/384`; both comparisons hold.
-/

open MeasureTheory Metric Set InnerProductGeometry
open scoped RealInnerProductSpace Real

noncomputable section

namespace Sausage.AllD

open Sausage

variable {d : ℕ}

/-- `Ĝ(m) ≤ csc² m` for `0 < m ≤ π/2` (the paper's `j(φ) ≤ csc² φ`). -/
theorem Ghat_le_csc_sq (hd : 3 ≤ d) {m : ℝ} (h0 : 0 < m) (h1 : m ≤ π / 2) :
    Ghat d m ≤ 1 / Real.sin m ^ 2 := by
  have hpi := Real.pi_pos
  rcases le_or_gt m (π / 4) with h4 | h4
  · rw [Cert1D.Ghat_eq_cf hd h0 h4]
    unfold Cert1D.GhatCF
    obtain ⟨n, rfl⟩ : ∃ n, d = n + 3 := ⟨d - 3, by omega⟩
    rw [show n + 3 - 2 = n + 1 by omega]
    have hc : 0 < Real.cos m := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have hs : 0 < Real.sin m := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
    have hsc : Real.sin m ≤ Real.cos m := by
      rw [← Real.sin_pi_div_two_sub]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    set q := Real.sqrt (Real.cos (2 * m))
    have hq : 0 ≤ q := Real.sqrt_nonneg _
    set r := (q / Real.cos m) ^ (n + 1) with hr
    have hr0 : 0 ≤ r := pow_nonneg (div_nonneg hq hc.le) _
    have hsplit : q ^ (n + 1) / Real.cos m ^ (n + 3) = r / Real.cos m ^ 2 := by
      rw [hr, div_pow, div_div, ← pow_add]
    rw [hsplit]
    have hinv : 1 / Real.cos m ^ 2 ≤ 1 / Real.sin m ^ 2 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hs.le hsc 2)
    have : r / Real.cos m ^ 2 ≤ r / Real.sin m ^ 2 := by
      rw [div_eq_mul_one_div r, div_eq_mul_one_div r (Real.sin m ^ 2)]
      exact mul_le_mul_of_nonneg_left hinv hr0
    calc r / Real.cos m ^ 2 + (1 - r) / Real.sin m ^ 2
        ≤ r / Real.sin m ^ 2 + (1 - r) / Real.sin m ^ 2 := by linarith
      _ = 1 / Real.sin m ^ 2 := by ring
  · rcases h1.lt_or_eq with hlt | heq
    · exact (Ghat_eq_csc_sq hd h4.le hlt).le
    · rw [heq, Ghat_eq_one hd le_rfl (by linarith), Real.sin_pi_div_two]
      norm_num

/-- `∫_x^{π/2} Ĝ ≤ cot x` for `0 < x ≤ π/2`. -/
theorem integral_Ghat_le_cot (hd : 3 ≤ d) {x : ℝ} (h0 : 0 < x) (h1 : x ≤ π / 2) :
    ∫ m in x..(π / 2), Ghat d m ≤ Real.cos x / Real.sin x := by
  have hpi := Real.pi_pos
  have hsin : ∀ y ∈ uIcc x (π / 2), 0 < Real.sin y := by
    intro y hy
    rw [uIcc_of_le h1] at hy
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hy.1]) (by linarith [hy.2])
  have hcscI : IntervalIntegrable (fun y => 1 / Real.sin y ^ 2) volume x (π / 2) :=
    ContinuousOn.intervalIntegrable (continuousOn_const.div
      (Real.continuous_sin.continuousOn.pow 2) fun y hy => pow_ne_zero 2 (hsin y hy).ne')
  have hmono : ∫ m in x..(π / 2), Ghat d m ≤ ∫ m in x..(π / 2), 1 / Real.sin m ^ 2 :=
    intervalIntegral.integral_mono_on h1 ((continuous_Ghat hd).intervalIntegrable _ _) hcscI
      fun m hm => Ghat_le_csc_sq hd (by linarith [hm.1]) hm.2
  have hderiv : ∀ y ∈ uIcc x (π / 2), HasDerivAt
      (fun y => -(Real.cos y / Real.sin y)) (1 / Real.sin y ^ 2) y := by
    intro y hy
    have hs := (hsin y hy).ne'
    have h := ((Real.hasDerivAt_cos y).div (Real.hasDerivAt_sin y) hs).neg
    convert h using 1
    field_simp
    nlinarith [Real.sin_sq_add_cos_sq y]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcscI] at hmono
  simpa [Real.cos_pi_div_two, Real.sin_pi_div_two] using hmono

/-- **The closed-form bound**: `Γ₂(γ) ≥ ((π − γ) − K_d cot(γ/2))/π` for
`0 < γ ≤ π` (`d ≥ 3`), with `cot` written `cos/sin` as in `gamma2Closed`. -/
theorem gamma2Closed_le_Mnear_pair (hd : 3 ≤ d) {η η' : E d} (hη : ‖η‖ = 1) (hη' : ‖η'‖ = 1)
    (hγ : 0 < angle η η') :
    gamma2Closed d (angle η η') ≤ Mnear d {η, η'} 2 := by
  rcases le_or_gt (π / 2) (angle η η') with hob | hac
  · exact (pair_rung_closed hd hη hη' hob).ge
  set γ := angle η η' with hγdef
  have hpi := Real.pi_pos
  have hK := K_pos d
  rw [Cert1D.Mnear_pair_acute hd hη hη' hγ hac.le]
  have hii : ∀ a b : ℝ, IntervalIntegrable (Ghat d) volume a b :=
    fun a b => (continuous_Ghat hd).intervalIntegrable a b
  have hsplit : ∫ m in (0 : ℝ)..(γ / 2), Ghat d m =
      π / K d - ∫ m in (γ / 2)..(π / 2), Ghat d m := by
    rw [← integral_Ghat_half_pi hd,
      ← intervalIntegral.integral_add_adjacent_intervals (hii 0 (γ / 2)) (hii (γ / 2) (π / 2))]
    ring
  have hle := integral_Ghat_le_cot hd (x := γ / 2) (by linarith) (by linarith)
  rw [hsplit]
  unfold gamma2Closed
  have hstep : K d / π * (π / K d - Real.cos (γ / 2) / Real.sin (γ / 2)) ≤
      K d / π * (π / K d - ∫ m in (γ / 2)..(π / 2), Ghat d m) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hid : K d / π * (π / K d - Real.cos (γ / 2) / Real.sin (γ / 2)) - γ / π =
      ((π - γ) - K d * (Real.cos (γ / 2) / Real.sin (γ / 2))) / π := by
    field_simp
    ring
  linarith

/-- `cos γ₀ = 3/4`. -/
private lemma aux_pac_cos_gamma0 : Real.cos gamma0 = 3 / 4 :=
  Real.cos_arccos (by norm_num) (by norm_num)

/-- `γ₀ ≤ π/4` (`cos(π/4) = √2/2 ≤ 3/4`). -/
private lemma aux_pac_gamma0_le : gamma0 ≤ π / 4 := by
  unfold gamma0
  rw [Real.arccos_le_pi_div_four]
  have : √2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  linarith

/-- `sin²(γ₀/2) = 1/8` and `cos²(γ₀/2) = 7/8` (`cos γ₀ = 2 cos²(γ₀/2) − 1 = 3/4`). -/
private lemma aux_pac_half_sq :
    Real.sin (gamma0 / 2) ^ 2 = 1 / 8 ∧ Real.cos (gamma0 / 2) ^ 2 = 7 / 8 := by
  have h := aux_pac_cos_gamma0
  rw [show gamma0 = 2 * (gamma0 / 2) by ring, Real.cos_two_mul] at h
  have hc : Real.cos (gamma0 / 2) ^ 2 = 7 / 8 := by linarith
  refine ⟨?_, hc⟩
  nlinarith [Real.sin_sq_add_cos_sq (gamma0 / 2)]

/-- **The sign at `d ≥ 8` on the acute side**: the closed-form bound is
positive on `[γ₀, π/2]`. -/
theorem gamma2Closed_pos_acute (hd : 8 ≤ d) {γ : ℝ} (h1 : gamma0 ≤ γ) (h2 : γ ≤ π / 2) :
    0 < gamma2Closed d γ := by
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_d2
  have hg0 := gamma0_pos
  have hg4 := aux_pac_gamma0_le
  obtain ⟨hsb2, hcb2⟩ := aux_pac_half_sq
  set a := γ / 2 with ha
  set b := gamma0 / 2 with hb
  have hb0 : 0 < b := by linarith
  have hba : b ≤ a := by linarith
  have ha4 : a ≤ π / 4 := by linarith
  have hsa : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hca : 0 < Real.cos a := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hca1 : Real.cos a ≤ 1 := Real.cos_le_one a
  have hsb : 0 < Real.sin b := Real.sin_pos_of_pos_of_lt_pi hb0 (by linarith)
  have hcb : 0 < Real.cos b := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsb_half : Real.sin b ≤ 1 / 2 := by nlinarith
  -- Jordan: `sin(a − b) ≥ (2/π)(a − b)`
  have hjor := Real.mul_le_sin (x := a - b) (by linarith) (by linarith)
  have hsub : Real.sin (a - b) = Real.sin a * Real.cos b - Real.cos a * Real.sin b :=
    Real.sin_sub a b
  -- `(π − γ) sin(a − b) ≥ a − b`
  have hA : a - b ≤ (π - γ) * Real.sin (a - b) := by
    have : (π / 2) * (2 / π * (a - b)) = a - b := by field_simp
    have h5 : (π / 2) * (2 / π * (a - b)) ≤ (π - γ) * Real.sin (a - b) :=
      mul_le_mul (by linarith) hjor (by positivity) (by linarith)
    linarith
  -- `ξ(γ) ≥ ξ(γ₀)`, in the form `(π − γ) sin a cos b ≥ (π − γ₀) sin b cos a`
  have hxi : (π - gamma0) * Real.sin b * Real.cos a ≤ (π - γ) * Real.sin a * Real.cos b := by
    have hγγ : γ - gamma0 = 2 * (a - b) := by rw [ha, hb]; ring
    have h6 : (γ - gamma0) * Real.sin b * Real.cos a ≤ a - b := by
      rw [hγγ]
      have : Real.sin b * Real.cos a ≤ 1 / 2 := by nlinarith
      nlinarith
    have h7 : (π - γ) * Real.sin a * Real.cos b - (π - gamma0) * Real.sin b * Real.cos a =
        (π - γ) * Real.sin (a - b) - (γ - gamma0) * Real.sin b * Real.cos a := by
      rw [hsub]; ring
    linarith
  -- `ξ(γ₀) > K_d`: `((π − γ₀) sin b)² = (π − γ₀)²/8 > 7 K_d²/8 = (K_d cos b)²`
  have hK := K_pos d
  have hK2 : (d : ℝ) * K d ^ 2 ≤ 2 * π := mul_K_sq_le (by omega)
  have hd8 : (8 : ℝ) ≤ d := by exact_mod_cast hd
  have hK8 : 8 * K d ^ 2 ≤ 2 * π := by nlinarith [sq_nonneg (K d)]
  have hξ0 : K d * Real.cos b < (π - gamma0) * Real.sin b := by
    have hsq : (K d * Real.cos b) ^ 2 < ((π - gamma0) * Real.sin b) ^ 2 := by
      rw [mul_pow, mul_pow, hsb2, hcb2]
      have : (3 * π / 4) ^ 2 ≤ (π - gamma0) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      nlinarith
    exact (pow_lt_pow_iff_left₀ (by positivity)
      (mul_nonneg (by linarith) hsb.le) two_ne_zero).1 hsq
  -- `K_d cos a < (π − γ) sin a`
  have hmain : K d * Real.cos a < (π - γ) * Real.sin a := by
    have h8 : K d * Real.cos b * Real.cos a < (π - gamma0) * Real.sin b * Real.cos a :=
      mul_lt_mul_of_pos_right hξ0 hca
    have h9 : (K d * Real.cos a) * Real.cos b < ((π - γ) * Real.sin a) * Real.cos b := by
      nlinarith
    exact lt_of_mul_lt_mul_right h9 hcb.le
  unfold gamma2Closed
  refine div_pos ?_ hpi
  rw [sub_pos, mul_div_assoc', div_lt_iff₀ hsa]
  linarith

/-- **The `d ≥ 8` clause** ("if `d ≥ 8`, then `Γ₂ > 0` on `[γ₀, π)`"), on `[γ₀, π/2]`; the same
statement as `Sausage.AllD.pair_rung_acute_of_eight` of the full formalization. No `η ≠ η'` is
needed: `γ₀ ≤ angle η η'` already excludes `η = η'`. -/
theorem pair_rung_acute_of_eight_aux (hd : 8 ≤ d) {η η' : E d} (hη : ‖η‖ = 1)
    (hη' : ‖η'‖ = 1) (h1 : gamma0 ≤ angle η η') (h2 : angle η η' ≤ π / 2) :
    0 < Mnear d {η, η'} 2 :=
  (gamma2Closed_pos_acute hd h1 h2).trans_le
    (gamma2Closed_le_Mnear_pair (by omega) hη hη' (gamma0_pos.trans_le h1))

/-- **The `d ≥ 8` clause on the whole range** `[γ₀, π)`. Stated as in the paper; it is not
used. The main theorem uses the two halves separately: the acute half through
`pair_rung_acute_of_eight` (in `AllD.pair_rung_cert` of the full formalization), and `[π/2, π)`
through `pair_rung_closed` with `gamma2Closed_pos` (in `AllD.pair_rung_pos`). -/
theorem pair_rung_pos_of_eight (hd : 8 ≤ d) {η η' : E d} (hη : ‖η‖ = 1) (hη' : ‖η'‖ = 1)
    (h1 : gamma0 ≤ angle η η') (h2 : angle η η' < π) :
    0 < Mnear d {η, η'} 2 := by
  rcases le_or_gt (angle η η') (π / 2) with hac | hob
  · exact (gamma2Closed_pos_acute hd h1 hac).trans_le
      (gamma2Closed_le_Mnear_pair (by omega) hη hη' (gamma0_pos.trans_le h1))
  · rw [pair_rung_closed (by omega) hη hη' hob.le]
    exact gamma2Closed_pos (by omega) hob.le h2

end Sausage.AllD
