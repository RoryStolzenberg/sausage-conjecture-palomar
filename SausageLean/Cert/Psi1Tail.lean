module

public import SausageLean.Cert.Psi1Pieces
public import SausageLean.Cert.Psi1Integrals

@[expose] public section

/-!
# The continuum between panel ends and the tail of `Ψ₁` at `d = 5`

Both statements are proved pointwise, with no differentiation under the
integral sign.

**`Psi1_ge_right`** (the continuum bound `Ψ₁(x) ≥ Ψ₁(b) − (b − a) B`, `B = 2 − K`,
derived without the derivative identity). For `0 ≤ a ≤ x₁ ≤ b ≤ π/2`, with `δ₁ = π/2 − x₁ ≥
δ_b = π/2 − b` and `s = sin³`:
`Psi1 5 x₁ − Psi1 5 b = ∫_0^{x₁} [gcap(x, x+δ₁) − gcap(x, x+δ_b)] s + ∫_{x₁}^{b} [fcap − gcap(x, x+δ_b)] s`.
The first integrand is `≥ 0` (`gcap_mono_p`, as `x + δ_b ≤ x + δ₁ ≤ π/2`); the second is
`≥ (K 5 − 2) s ≥ K 5 − 2` (`fcap_sub_gcap_ge`, `K 5 < 2`, `s ≤ 1`). Hence
`Psi1 5 x₁ − Psi1 5 b ≥ (b − x₁)(K 5 − 2) ≥ −(b − a)(2 − K 5)`.
Tools: `intervalIntegral.integral_add_adjacent_intervals`, `integral_mono_on`,
`integral_const`, `integral_sub`; integrability from `Psi1Integrals.lean`.

**`Psi1_tail_pos`**: for `x₁ ∈ [π/2 − 1/30, π/2)`, `δ = π/2 − x₁ ∈ (0, 1/30]`:
* `∫_0^{x₁} gcap s ≥ ∫_{π/4}^{x₁} gcap s` (`gcap_nonneg`, `sin ≥ 0`)
  `≥ K ∫_{π/4}^{x₁} (1/sin² x − 1/sin²(x+δ)) dx` (`gcap_mul_sin_cube_ge`)
  `= K [J2(π/4, x₁) − J2(π/4 + δ, π/2)]` (`integral_inv_sin_sq`; the shifted integral by
  `intervalIntegral.integral_comp_add_right`)
  `= K [1 − tan δ − cot(π/4 + δ)]` (`cot x₁ = tan δ` since `x₁ = π/2 − δ`; `cot(π/2) = 0`);
* `∫_{x₁}^{π/2} fcap s ≥ (K − 2) δ` (`fcap_mul_sin_cube_ge`);
* with `t = tan δ`: `cot(π/4 + δ) = (cos δ − sin δ)/(cos δ + sin δ) = (1 − t)/(1 + t)`, so
  `1 − t − cot(π/4 + δ) = t(1 − t)/(1 + t)`; and `t ≥ δ` (`Real.lt_tan` or `Real.le_tan`),
  `t ≤ (1/30)/cos(1/30) ≤ (1/30)·(1800/1799) < 1/15` (`Real.sin_le`,
  `Real.one_sub_sq_div_two_le_cos`); so
  `Psi1 5 x₁ ≥ K t(1−t)/(1+t) − (2 − K) δ ≥ δ [K (1−t)/(1+t) − (2 − K)] > 0`
  because `K = 16/15` and `(1 − t)/(1 + t) > 7/8 ⟺ t < 1/15`.
-/

open Real Sausage MeasureTheory Set

namespace Sausage.Cert

/-- `Psi1 5` with the exponent `5 − 2` evaluated to `3`. -/
private lemma aux_pt_psi1_five (x₁ : ℝ) : Psi1 5 x₁ =
    (∫ x in (0 : ℝ)..x₁, gcap 5 x (π / 2 - x₁ + x) * sin x ^ 3) +
      ∫ x in x₁..(π / 2), fcap 5 x * sin x ^ 3 := rfl

/-- The closing rational inequality of the tail: with `c = cos δ`, `sn = sin δ`,
`K (1 − sn/c − (c − sn)/(c + sn)) + δ (K − 2) > 0` at `K = 16/15`, `δ ∈ (0, 1/30]`. -/
private lemma aux_pt_key {δ c sn : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 30) (hc : 1 - δ ^ 2 / 2 ≤ c)
    (hsn : 0 < sn) (hsnle : sn ≤ δ) (hδc : δ * c < sn) :
    0 < 16 / 15 * (1 - sn / c - (c - sn) / (c + sn)) + δ * (16 / 15 - 2) := by
  have hδ2 : δ ^ 2 ≤ 1 / 900 := by nlinarith
  have hcpos : 0 < c := by linarith
  have hcs : 0 < c + sn := by linarith
  have hc15 : 15 * sn < c := by linarith
  have e : 16 / 15 * (1 - sn / c - (c - sn) / (c + sn)) + δ * (16 / 15 - 2)
      = (16 * sn * (c - sn) - 14 * δ * c * (c + sn)) / (15 * c * (c + sn)) := by
    field_simp
    ring
  rw [e]
  apply div_pos _ (by positivity)
  have h1 : δ * c * (c + sn) ≤ sn * (c + sn) := mul_le_mul_of_nonneg_right hδc.le hcs.le
  have h2 : 0 < sn * (2 * c - 30 * sn) := mul_pos hsn (by linarith)
  nlinarith

/-- **Continuum between panel ends**: `Psi1 5 b − (b − a)(2 − K 5) ≤ Psi1 5 x₁` for
`0 ≤ a ≤ x₁ ≤ b ≤ π/2`. -/
theorem Psi1_ge_right {a x₁ b : ℝ} (ha : 0 ≤ a) (hax : a ≤ x₁) (hxb : x₁ ≤ b)
    (hb : b ≤ π / 2) : Psi1 5 b - (b - a) * (2 - K 5) ≤ Psi1 5 x₁ := by
  have hx0 : 0 ≤ x₁ := ha.trans hax
  have hb0 : 0 ≤ b := hx0.trans hxb
  have hxpi : x₁ ≤ π / 2 := hxb.trans hb
  have hK : K 5 - 2 < 0 := by rw [K_five]; norm_num
  have iGb1 : IntervalIntegrable (fun x => gcap 5 x (π / 2 - b + x) * sin x ^ 3) volume 0 x₁ :=
    intervalIntegrable_gcap_sin_cube hb0 hb le_rfl hx0 hxpi
  have iGb2 : IntervalIntegrable (fun x => gcap 5 x (π / 2 - b + x) * sin x ^ 3) volume x₁ b :=
    intervalIntegrable_gcap_sin_cube hb0 hb hx0 hxb hb
  have iG1 : IntervalIntegrable (fun x => gcap 5 x (π / 2 - x₁ + x) * sin x ^ 3) volume 0 x₁ :=
    intervalIntegrable_gcap_sin_cube hx0 hxpi le_rfl hx0 hxpi
  have iF1 : IntervalIntegrable (fun x => fcap 5 x * sin x ^ 3) volume x₁ b :=
    intervalIntegrable_fcap_sin_cube hx0 hxb hb
  have iF2 : IntervalIntegrable (fun x => fcap 5 x * sin x ^ 3) volume b (π / 2) :=
    intervalIntegrable_fcap_sin_cube hb0 hb le_rfl
  rw [aux_pt_psi1_five, aux_pt_psi1_five,
    ← intervalIntegral.integral_add_adjacent_intervals iGb1 iGb2,
    ← intervalIntegral.integral_add_adjacent_intervals iF1 iF2]
  -- first piece: `gcap` is monotone in `p`, and `π/2 − b + x ≤ π/2 − x₁ + x`
  have hmono1 : (∫ x in (0 : ℝ)..x₁, gcap 5 x (π / 2 - b + x) * sin x ^ 3) ≤
      ∫ x in (0 : ℝ)..x₁, gcap 5 x (π / 2 - x₁ + x) * sin x ^ 3 := by
    refine intervalIntegral.integral_mono_on hx0 iGb1 iG1 fun x hx => ?_
    have hs : 0 ≤ sin x ^ 3 :=
      pow_nonneg (sin_nonneg_of_nonneg_of_le_pi hx.1 (by linarith [pi_pos, hx.2])) 3
    exact mul_le_mul_of_nonneg_right
      (gcap_mono_p hx.1 (by linarith) (by linarith) (by linarith [hx.2])) hs
  -- second piece: `(fcap − gcap) sin³ ≥ (K − 2) sin³ ≥ K − 2`
  have hmono2 : (∫ _ in x₁..b, (K 5 - 2 : ℝ)) ≤
      ∫ x in x₁..b, (fcap 5 x * sin x ^ 3 - gcap 5 x (π / 2 - b + x) * sin x ^ 3) := by
    refine intervalIntegral.integral_mono_on hxb intervalIntegrable_const (iF1.sub iGb2)
      fun x hx => ?_
    have hx0' : 0 ≤ x := hx0.trans hx.1
    have hs0 : 0 ≤ sin x := sin_nonneg_of_nonneg_of_le_pi hx0' (by linarith [pi_pos, hx.2])
    have hs1 : sin x ^ 3 ≤ 1 := pow_le_one₀ hs0 (sin_le_one x)
    have hs : 0 ≤ sin x ^ 3 := pow_nonneg hs0 3
    have h1 := fcap_sub_gcap_ge (d := 5) hx0' (show x ≤ π / 2 - b + x by linarith)
      (show π / 2 - b + x ≤ π / 2 by linarith [hx.2])
    nlinarith [mul_le_mul_of_nonneg_right h1 hs,
      mul_nonneg (neg_nonneg.2 hK.le) (sub_nonneg.2 hs1)]
  rw [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_sub iF1 iGb2]
    at hmono2
  nlinarith [mul_nonneg (sub_nonneg.2 hax) (neg_nonneg.2 hK.le)]

/-- **The tail**: `Psi1 5 x₁ > 0` on `[π/2 − 1/30, π/2)`. -/
theorem Psi1_tail_pos {x₁ : ℝ} (h0 : π / 2 - 1 / 30 ≤ x₁) (h1 : x₁ < π / 2) :
    0 < Psi1 5 x₁ := by
  have hpi3 := pi_gt_three
  have hx4 : π / 4 ≤ x₁ := by linarith
  have hx0 : 0 ≤ x₁ := by linarith
  have hδ0 : 0 < π / 2 - x₁ := by linarith
  have hδ1 : π / 2 - x₁ ≤ 1 / 30 := by linarith
  rw [aux_pt_psi1_five]
  -- split `[0, x₁] = [0, π/4] ∪ [π/4, x₁]` and drop the first piece (`≥ 0`)
  have iGa : IntervalIntegrable (fun x => gcap 5 x (π / 2 - x₁ + x) * sin x ^ 3) volume 0
      (π / 4) :=
    intervalIntegrable_gcap_sin_cube hx0 h1.le le_rfl (by positivity) (by linarith)
  have iGb : IntervalIntegrable (fun x => gcap 5 x (π / 2 - x₁ + x) * sin x ^ 3) volume
      (π / 4) x₁ :=
    intervalIntegrable_gcap_sin_cube hx0 h1.le (by positivity) hx4 h1.le
  have hsplit := intervalIntegral.integral_add_adjacent_intervals iGa iGb
  have hA0 : 0 ≤ ∫ x in (0 : ℝ)..(π / 4), gcap 5 x (π / 2 - x₁ + x) * sin x ^ 3 := by
    refine intervalIntegral.integral_nonneg (by positivity) fun x hx => ?_
    exact mul_nonneg (gcap_nonneg hx.1 (by linarith) (by linarith [hx.2]))
      (pow_nonneg (sin_nonneg_of_nonneg_of_le_pi hx.1 (by linarith [hx.2])) 3)
  -- the comparison integrand `K (1/sin² x − 1/sin²(x + δ))` on `[π/4, x₁]`
  have hsinpos : ∀ y, π / 4 ≤ y → y ≤ π / 2 → 0 < sin y := fun y h h' =>
    sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have I1 : IntervalIntegrable (fun x => 1 / sin x ^ 2) volume (π / 4) x₁ := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hx4]
    exact continuousOn_const.div (continuous_sin.continuousOn.pow 2) fun y hy =>
      pow_ne_zero 2 (hsinpos y hy.1 (by linarith [hy.2])).ne'
  have I2 : IntervalIntegrable (fun x => 1 / sin (π / 2 - x₁ + x) ^ 2) volume (π / 4) x₁ := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hx4]
    exact continuousOn_const.div
      ((continuous_sin.comp (continuous_const.add continuous_id)).continuousOn.pow 2) fun y hy =>
      pow_ne_zero 2 (hsinpos _ (by linarith [hy.1]) (by linarith [hy.2])).ne'
  have hB : (∫ x in (π / 4)..x₁, K 5 * (1 / sin x ^ 2 - 1 / sin (π / 2 - x₁ + x) ^ 2)) ≤
      ∫ x in (π / 4)..x₁, gcap 5 x (π / 2 - x₁ + x) * sin x ^ 3 := by
    refine intervalIntegral.integral_mono_on hx4 ((I1.sub I2).const_mul _) iGb fun x hx => ?_
    exact gcap_mul_sin_cube_ge hx.1 (by linarith) (by linarith [hx.2])
  have hshift : (∫ x in (π / 4)..x₁, 1 / sin (π / 2 - x₁ + x) ^ 2)
      = J2 (π / 4 + (π / 2 - x₁)) (π / 2) := by
    have e : (∫ x in (π / 4)..x₁, 1 / sin (π / 2 - x₁ + x) ^ 2)
        = ∫ x in (π / 4)..x₁, 1 / sin (x + (π / 2 - x₁)) ^ 2 := by
      congr 1; funext x; rw [add_comm]
    rw [e, intervalIntegral.integral_comp_add_right (fun y => 1 / sin y ^ 2),
      show x₁ + (π / 2 - x₁) = π / 2 by ring]
    exact integral_inv_sin_sq (by linarith) (by linarith) (by linarith)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub I1 I2,
    integral_inv_sin_sq (by linarith) hx4 (by linarith), hshift] at hB
  -- the `fcap` tail: `≥ (π/2 − x₁)(K − 2)`
  have iF : IntervalIntegrable (fun x => fcap 5 x * sin x ^ 3) volume x₁ (π / 2) :=
    intervalIntegrable_fcap_sin_cube hx0 h1.le le_rfl
  have hC : (∫ _ in x₁..(π / 2), (K 5 - 2 : ℝ)) ≤ ∫ x in x₁..(π / 2), fcap 5 x * sin x ^ 3 :=
    intervalIntegral.integral_mono_on h1.le intervalIntegrable_const iF fun x hx =>
      fcap_mul_sin_cube_ge (hx0.trans hx.1) hx.2
  rw [intervalIntegral.integral_const, smul_eq_mul] at hC
  -- closed forms: `cot(π/4) = 1`, `cot x₁ = tan δ`, `cot(π/4 + δ) = (c − sn)/(c + sn)`
  have hcpos : 0 < cos (π / 2 - x₁) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hspos : 0 < sin (π / 2 - x₁) := sin_pos_of_pos_of_lt_pi hδ0 (by linarith)
  have hq : cos (π / 4) / sin (π / 4) = 1 := by
    rw [cos_pi_div_four, sin_pi_div_four]; exact div_self (by positivity)
  have hr : cos (π / 4 + (π / 2 - x₁)) / sin (π / 4 + (π / 2 - x₁))
      = (cos (π / 2 - x₁) - sin (π / 2 - x₁)) / (cos (π / 2 - x₁) + sin (π / 2 - x₁)) := by
    rw [cos_add, sin_add, cos_pi_div_four, sin_pi_div_four]
    have hden1 : 0 < √2 / 2 * cos (π / 2 - x₁) + √2 / 2 * sin (π / 2 - x₁) := by
      rw [← mul_add]; exact mul_pos (by positivity) (by linarith)
    rw [div_eq_div_iff hden1.ne' (by linarith)]
    ring
  have hcx : cos x₁ = sin (π / 2 - x₁) := by rw [sin_pi_div_two_sub]
  have hsx : sin x₁ = cos (π / 2 - x₁) := by rw [cos_pi_div_two_sub]
  unfold J2 at hB
  rw [hq, hr, cos_pi_div_two, sin_pi_div_two, zero_div, sub_zero, hcx, hsx] at hB
  -- the closing inequality
  have htan := Real.lt_tan hδ0 (by linarith)
  rw [tan_eq_sin_div_cos, lt_div_iff₀ hcpos] at htan
  have key := aux_pt_key hδ0 hδ1 (Real.one_sub_sq_div_two_le_cos (x := π / 2 - x₁)) hspos
    (Real.sin_le hδ0.le) htan
  rw [K_five] at hB hC
  linarith

end Sausage.Cert
