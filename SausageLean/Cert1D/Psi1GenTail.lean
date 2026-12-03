module

public import SausageLean.Cert1D.Psi1GenIntegrals

@[expose] public section

/-!
# The continuum between panel ends and the tail of `Ψ₁` at general `d`

Generalises `Cert/Psi1Tail.lean` (`d = 5`). All statements are proved pointwise, with no
differentiation under the integral sign.

**`Psi1_ge_right_gen`** — exactly `Cert/Psi1Tail.lean`'s `Psi1_ge_right` with `5` replaced by
`d ≥ 2` (`K d ≤ 2` is `K_le_two`; the pieces `gcap_mono_p`, `fcap_sub_gcap_ge`,
`sin^{d−2} ≤ 1` are generic). Integrability from `Psi1GenIntegrals.lean`.

**`fcap_mul_sin_pow_ge`** — `Cert/Psi1Pieces.lean`'s `fcap_mul_sin_cube_ge` at general `d`:
on `[π/4, π/2]` it is `K/sin² x − 2 sin^{d−2} x ≥ K − 2`; on `[0, π/4]` it is
`(K √2^d − 2) sin^{d−2} x ≥ 0`, which is where the hypothesis `2 ≤ K d √2^d` enters.

**`gcap_mul_sin_pow_ge`** — the sharpened tail floor (the `d = 5` file's crude floor
`K (1/sin² x − 1/sin² p)` loses the factor `d/2` of the true size and fails at `d ≥ 6`, where
`K d < 1`). For `π/4 ≤ x`, `p = δ + x ≤ π/2`, `0 < δ`, `d ≥ 4`, with `r = sin x / sin p ≤ 1`:
`gcap d x p · sin^{d−2} x = K (1/sin² x − sin^{d−2} x / sin^d p)`
` ≥ K (1/sin² x − sin² x / sin⁴ p)`                        (`r^{d−4} ≤ 1`)
` = K (sin⁴ p − sin⁴ x) / (sin² x sin⁴ p)`
` ≥ K · 2 (sin² p − sin² x) / sin⁴ p`                       (`(sin² p + sin² x)/sin² x ≥ 2`)
` = K · 2 sin δ sin(2x + δ) / sin⁴ p`                      (`sin² p − sin² x = sin(p−x) sin(p+x)`)
` ≥ K · 2 sin δ cos δ sin 2p / sin⁴ p`         (`sin(2p − δ) = sin 2p cos δ − cos 2p sin δ`, `cos 2p ≤ 0`)
` = K · 4 sin δ cos δ cos p / sin³ p`.

**`Psi1_tail_pos_gen`**: for `x₁ ∈ [π/2 − 1/30, π/2)`, `δ = π/2 − x₁ ∈ (0, 1/30]`, `s = sin δ`,
`c = cos δ`:
* `∫_0^{x₁} gcap s ≥ ∫_{π/4}^{x₁} gcap s` (`gcap_nonneg`, `sin ≥ 0`)
  `≥ K ∫_{π/4}^{x₁} 4 s c cos(δ + x) / sin³(δ + x) dx` (`gcap_mul_sin_pow_ge`)
  `= K · 2 s c (1/sin²(δ + π/4) − 1/sin²(π/2))` (FTC, antiderivative `−2 s c / sin²(δ + x)`)
  `= K · 2 s c (2/(c + s)² − 1) = K · 2 s c (c − s)²/(c + s)²`
  (`sin(δ + π/4) = (c + s)/√2`, `2 − (c + s)² = 1 − 2cs = (c − s)²`);
* `∫_{x₁}^{π/2} fcap s ≥ (K − 2) δ` (`fcap_mul_sin_pow_ge`);
* closing: `2 K s c (c − s)² / (c + s)² − (2 − K) δ > 0` from `K ≥ 9/10`, `K ≤ 2`, `δ ≤ 1/30`,
  `δ − δ³/4 < s ≤ δ` (`Real.sin_gt_sub_cube`, `Real.sin_le`), `1 − δ²/2 ≤ c ≤ 1`
  (`Real.one_sub_sq_div_two_le_cos`, `Real.cos_le_one`): numerically `(c − s)/(c + s) ≥ 0.93`,
  so the first term is `≥ 1.55 δ` at `K = 9/10` against `(2 − K) δ ≤ 1.1 δ`. Clear the
  denominator `(c + s)² > 0` and finish with `nlinarith` / `polyrith`-style hints.
-/

open Real Sausage MeasureTheory Set

namespace Sausage.Cert1D

/-- `Psi1 d` unfolded. -/
private lemma aux_psi1_unfold (d : ℕ) (x₁ : ℝ) : Psi1 d x₁ =
    (∫ x in (0 : ℝ)..x₁, gcap d x (π / 2 - x₁ + x) * sin x ^ (d - 2)) +
      ∫ x in x₁..(π / 2), fcap d x * sin x ^ (d - 2) := rfl

/-- The closing inequality of the tail, over real variables: with `s = sin δ`, `c = cos δ`,
`2 K s c (2/(c + s)² − 1) + (K − 2) δ > 0` for `δ ∈ (0, 1/30]`, `K ∈ [9/10, 2]`. -/
private lemma aux_tail_key {δ s c K : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 30)
    (hslo : δ - δ ^ 3 / 6 < s) (hshi : s ≤ δ) (hclo : 1 - δ ^ 2 / 2 ≤ c) (hchi : c ≤ 1)
    (hsc : s ^ 2 + c ^ 2 = 1) (hK : 9 / 10 ≤ K) (hK2 : K ≤ 2) :
    0 < 2 * K * s * c * (2 / (c + s) ^ 2 - 1) + (K - 2) * δ := by
  have hδ2 : δ ^ 2 ≤ 1 / 900 := by nlinarith
  have hδ3 : δ ^ 3 ≤ δ / 900 := by nlinarith
  have hs1 : 3599 / 3600 * δ ≤ s := by nlinarith
  have hs0 : 0 < s := by linarith
  have hc1 : 1799 / 1800 ≤ c := by linarith
  have hc0 : 0 < c := by linarith
  have hcs1 : 1739 / 1800 ≤ c - s := by linarith
  have hcs0 : 0 < c + s := by linarith
  have hcs2 : c + s ≤ 31 / 30 := by linarith
  have e : 2 / (c + s) ^ 2 - 1 = (c - s) ^ 2 / (c + s) ^ 2 := by
    field_simp
    linear_combination (-2) * hsc
  rw [e]
  have hscp : 3599 / 3600 * δ * (1799 / 1800) ≤ s * c :=
    mul_le_mul hs1 hc1 (by norm_num) hs0.le
  have hsq : (1739 / 1800 : ℝ) ^ 2 ≤ (c - s) ^ 2 := pow_le_pow_left₀ (by norm_num) hcs1 2
  have hA : 3599 / 3600 * δ * (1799 / 1800) * (1739 / 1800) ^ 2 ≤ s * c * (c - s) ^ 2 :=
    mul_le_mul hscp hsq (by norm_num) (by positivity)
  have hA' : 93 / 100 * δ ≤ s * c * (c - s) ^ 2 := by nlinarith
  have hB : (c + s) ^ 2 ≤ (31 / 30) ^ 2 := pow_le_pow_left₀ hcs0.le hcs2 2
  have hB0 : 0 < (c + s) ^ 2 := by positivity
  have e2 : 2 * K * s * c * ((c - s) ^ 2 / (c + s) ^ 2) + (K - 2) * δ
      = (2 * K * (s * c * (c - s) ^ 2) - (2 - K) * δ * (c + s) ^ 2) / (c + s) ^ 2 := by
    field_simp
    ring
  rw [e2]
  apply div_pos _ hB0
  have h1 : 9 / 10 * (s * c * (c - s) ^ 2) ≤ K * (s * c * (c - s) ^ 2) :=
    mul_le_mul_of_nonneg_right hK (by positivity)
  have h2 : (2 - K) * δ * (c + s) ^ 2 ≤ 11 / 10 * δ * (31 / 30) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hB (by positivity : (0 : ℝ) ≤ (2 - K) * δ)
    nlinarith
  nlinarith

/-- **Continuum between panel ends**: `Psi1 d b − (b − a)(2 − K d) ≤ Psi1 d x₁` for
`0 ≤ a ≤ x₁ ≤ b ≤ π/2`, `d ≥ 2`. -/
theorem Psi1_ge_right_gen {d : ℕ} (hd : 2 ≤ d) {a x₁ b : ℝ} (ha : 0 ≤ a) (hax : a ≤ x₁)
    (hxb : x₁ ≤ b) (hb : b ≤ π / 2) : Psi1 d b - (b - a) * (2 - K d) ≤ Psi1 d x₁ := by
  have _hd := hd
  have hx0 : 0 ≤ x₁ := ha.trans hax
  have hb0 : 0 ≤ b := hx0.trans hxb
  have hxpi : x₁ ≤ π / 2 := hxb.trans hb
  have hK : K d - 2 ≤ 0 := by linarith [K_le_two d]
  have iGb1 : IntervalIntegrable (fun x => gcap d x (π / 2 - b + x) * sin x ^ (d - 2)) volume
      0 x₁ :=
    intervalIntegrable_gcap_sin_pow d hb0 hb le_rfl hx0 hxpi
  have iGb2 : IntervalIntegrable (fun x => gcap d x (π / 2 - b + x) * sin x ^ (d - 2)) volume
      x₁ b :=
    intervalIntegrable_gcap_sin_pow d hb0 hb hx0 hxb hb
  have iG1 : IntervalIntegrable (fun x => gcap d x (π / 2 - x₁ + x) * sin x ^ (d - 2)) volume
      0 x₁ :=
    intervalIntegrable_gcap_sin_pow d hx0 hxpi le_rfl hx0 hxpi
  have iF1 : IntervalIntegrable (fun x => fcap d x * sin x ^ (d - 2)) volume x₁ b :=
    intervalIntegrable_fcap_sin_pow d hx0 hxb hb
  have iF2 : IntervalIntegrable (fun x => fcap d x * sin x ^ (d - 2)) volume b (π / 2) :=
    intervalIntegrable_fcap_sin_pow d hb0 hb le_rfl
  rw [aux_psi1_unfold, aux_psi1_unfold,
    ← intervalIntegral.integral_add_adjacent_intervals iGb1 iGb2,
    ← intervalIntegral.integral_add_adjacent_intervals iF1 iF2]
  -- first piece: `gcap` is monotone in `p`, and `π/2 − b + x ≤ π/2 − x₁ + x`
  have hmono1 : (∫ x in (0 : ℝ)..x₁, gcap d x (π / 2 - b + x) * sin x ^ (d - 2)) ≤
      ∫ x in (0 : ℝ)..x₁, gcap d x (π / 2 - x₁ + x) * sin x ^ (d - 2) := by
    refine intervalIntegral.integral_mono_on hx0 iGb1 iG1 fun x hx => ?_
    have hs : 0 ≤ sin x ^ (d - 2) :=
      pow_nonneg (sin_nonneg_of_nonneg_of_le_pi hx.1 (by linarith [pi_pos, hx.2])) _
    exact mul_le_mul_of_nonneg_right
      (Cert.gcap_mono_p hx.1 (by linarith) (by linarith) (by linarith [hx.2])) hs
  -- second piece: `(fcap − gcap) sin^{d−2} ≥ (K − 2) sin^{d−2} ≥ K − 2`
  have hmono2 : (∫ _ in x₁..b, (K d - 2 : ℝ)) ≤
      ∫ x in x₁..b, (fcap d x * sin x ^ (d - 2) - gcap d x (π / 2 - b + x) * sin x ^ (d - 2)) := by
    refine intervalIntegral.integral_mono_on hxb intervalIntegrable_const (iF1.sub iGb2)
      fun x hx => ?_
    have hx0' : 0 ≤ x := hx0.trans hx.1
    have hs0 : 0 ≤ sin x := sin_nonneg_of_nonneg_of_le_pi hx0' (by linarith [pi_pos, hx.2])
    have hs1 : sin x ^ (d - 2) ≤ 1 := pow_le_one₀ hs0 (sin_le_one x)
    have hs : 0 ≤ sin x ^ (d - 2) := pow_nonneg hs0 _
    have h1 := Cert.fcap_sub_gcap_ge (d := d) hx0' (show x ≤ π / 2 - b + x by linarith)
      (show π / 2 - b + x ≤ π / 2 by linarith [hx.2])
    nlinarith [mul_le_mul_of_nonneg_right h1 hs,
      mul_nonneg (neg_nonneg.2 hK) (sub_nonneg.2 hs1)]
  rw [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_sub iF1 iGb2]
    at hmono2
  nlinarith [mul_nonneg (sub_nonneg.2 hax) (neg_nonneg.2 hK)]

/-- **The tail floor for `fcap`**: on `[0, π/2]`, `fcap d x · sin^{d−2} x ≥ K d − 2`, given
`d ≥ 2` and `K d √2^d ≥ 2`. -/
theorem fcap_mul_sin_pow_ge {d : ℕ} (hd : 2 ≤ d) (hK : 2 ≤ K d * √2 ^ d) {x : ℝ} (h0 : 0 ≤ x)
    (h1 : x ≤ π / 2) : K d - 2 ≤ fcap d x * sin x ^ (d - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
  rw [show m + 2 - 2 = m by omega]
  unfold fcap
  have hKp := K_pos (m + 2)
  have hs : 0 ≤ sin x := sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [pi_pos])
  have hs1 := sin_le_one x
  have hc : sin x ^ m ≤ 1 := pow_le_one₀ hs hs1
  by_cases h4 : x ≤ π / 4
  · rw [Cert.cscCap_eq_sqrt_two h0 h4]
    have : 0 ≤ (K (m + 2) * √2 ^ (m + 2) - 2) * sin x ^ m :=
      mul_nonneg (by linarith) (pow_nonneg hs m)
    linarith [K_le_two (m + 2)]
  · have h4' : π / 4 ≤ x := (not_le.1 h4).le
    rw [Cert.cscCap_eq_inv_sin h4' h1]
    have hs0 : 0 < sin x := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) (by linarith [pi_pos])
    have e : (K (m + 2) * (1 / sin x) ^ (m + 2) - 2) * sin x ^ m
        = K (m + 2) * (1 / sin x ^ 2) - 2 * sin x ^ m := by
      have h : (1 / sin x) ^ m * sin x ^ m = 1 := by
        rw [← mul_pow, one_div_mul_cancel hs0.ne', one_pow]
      linear_combination (K (m + 2) * (1 / sin x) ^ 2) * h
    rw [e]
    have hi : 1 ≤ 1 / sin x ^ 2 := one_le_one_div (by positivity) (pow_le_one₀ hs hs1)
    nlinarith

/-- **The sharpened tail floor for `gcap`**: for `d ≥ 4`, `π/4 ≤ x`, `0 < δ`, `δ + x ≤ π/2`,
`gcap d x (δ + x) · sin^{d−2} x ≥ K d · 4 sin δ cos δ cos(δ + x) / sin³(δ + x)`. -/
theorem gcap_mul_sin_pow_ge {d : ℕ} (hd : 4 ≤ d) {x δ : ℝ} (hx : π / 4 ≤ x) (hδ : 0 < δ)
    (hp : δ + x ≤ π / 2) :
    K d * (4 * sin δ * cos δ * cos (δ + x) / sin (δ + x) ^ 3) ≤
      gcap d x (δ + x) * sin x ^ (d - 2) := by
  have hpi := pi_pos
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 4 := ⟨d - 4, by omega⟩
  have hx0 : 0 ≤ x := by linarith
  have hxp : x ≤ δ + x := by linarith
  have hp4 : π / 4 ≤ δ + x := by linarith
  rw [Cert.gcap_eq_of_quarter_le hx0 hxp hp4 hp, Cert.cscCap_eq_inv_sin hx (by linarith)]
  set p := δ + x with hpdef
  have hsx : 0 < sin x := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsp : 0 < sin p := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hle : sin x ≤ sin p := sin_le_sin_of_le_of_le_pi_div_two (by linarith) hp hxp
  have hsδ : 0 ≤ sin δ := sin_nonneg_of_nonneg_of_le_pi hδ.le (by linarith)
  have hcδ : 0 ≤ cos δ := cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hcp : 0 ≤ cos p := cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  -- `sin² p − sin² x = sin δ · sin (p + x)`
  have hid : sin p ^ 2 - sin x ^ 2 = sin δ * sin (p + x) := by
    rw [show p + x = δ + 2 * x by rw [hpdef]; ring, hpdef, sin_add, sin_add, sin_two_mul,
      cos_two_mul]
    have h1 := sin_sq_add_cos_sq δ
    have h2 := sin_sq_add_cos_sq x
    linear_combination (sin x ^ 2) * h1 - (sin δ ^ 2) * h2
  -- `sin (p + x) = sin (2p − δ) ≥ sin 2p cos δ = 2 sin p cos p cos δ`
  have hB : cos (2 * p) ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
  have hS : 2 * sin p * cos p * cos δ ≤ sin (p + x) := by
    rw [show p + x = 2 * p - δ by rw [hpdef]; ring, sin_sub, sin_two_mul]
    nlinarith [mul_nonneg (neg_nonneg.2 hB) hsδ]
  have hT : 2 * sin δ * sin p * cos p * cos δ ≤ sin p ^ 2 - sin x ^ 2 := by
    rw [hid]; nlinarith [mul_le_mul_of_nonneg_left hS hsδ]
  -- the power reduction `(sin x / sin p)^m ≤ 1`
  have hr : sin x ^ (m + 2) / sin p ^ (m + 4) ≤ sin x ^ 2 / sin p ^ 4 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hm : sin x ^ m ≤ sin p ^ m := pow_le_pow_left₀ hsx.le hle m
    calc sin x ^ (m + 2) * sin p ^ 4 = sin x ^ m * (sin x ^ 2 * sin p ^ 4) := by ring
      _ ≤ sin p ^ m * (sin x ^ 2 * sin p ^ 4) :=
          mul_le_mul_of_nonneg_right hm (by positivity)
      _ = sin x ^ 2 * sin p ^ (m + 4) := by ring
  have e : ((1 / sin x) ^ (m + 4) - (1 / sin p) ^ (m + 4)) * sin x ^ (m + 4 - 2)
      = 1 / sin x ^ 2 - sin x ^ (m + 2) / sin p ^ (m + 4) := by
    rw [show m + 4 - 2 = m + 2 by omega]
    have h : (1 / sin x) ^ (m + 2) * sin x ^ (m + 2) = 1 := by
      rw [← mul_pow, one_div_mul_cancel hsx.ne', one_pow]
    linear_combination (1 / sin x) ^ 2 * h
  rw [mul_assoc (K (m + 4)), e]
  refine mul_le_mul_of_nonneg_left ?_ (K_pos _).le
  have key : 4 * sin δ * cos δ * cos p / sin p ^ 3 ≤ 1 / sin x ^ 2 - sin x ^ 2 / sin p ^ 4 := by
    have e2 : 1 / sin x ^ 2 - sin x ^ 2 / sin p ^ 4
        = (sin p ^ 4 - sin x ^ 4) / (sin x ^ 2 * sin p ^ 4) := by
      field_simp
    rw [e2, div_le_div_iff₀ (by positivity) (by positivity)]
    have hT0 : 0 ≤ sin p ^ 2 - sin x ^ 2 := by nlinarith
    have hU : 0 ≤ 2 * sin δ * sin p * cos p * cos δ := by positivity
    have q1 := mul_le_mul_of_nonneg_right hT (by positivity : (0 : ℝ) ≤ 2 * sin x ^ 2)
    have q2 := mul_nonneg hT0 hT0
    have hsp3 : 0 < sin p ^ 3 := by positivity
    have : 4 * sin δ * cos δ * cos p * (sin x ^ 2 * sin p ^ 4)
        ≤ (sin p ^ 4 - sin x ^ 4) * sin p ^ 3 := by
      have h3 : 4 * sin δ * cos δ * cos p * (sin x ^ 2 * sin p) ≤ sin p ^ 4 - sin x ^ 4 := by
        nlinarith
      have := mul_le_mul_of_nonneg_right h3 hsp3.le
      nlinarith
    linarith
  linarith

/-- **The tail**: `Psi1 d x₁ > 0` on `[π/2 − 1/30, π/2)` for `d ≥ 4` with `K d ≥ 9/10` and
`K d √2^d ≥ 2` (true at `d = 5, 6, 7`: `K = 16/15, 5π/16, 32/35`). -/
theorem Psi1_tail_pos_gen {d : ℕ} (hd : 4 ≤ d) (hK : 9 / 10 ≤ K d) (hK2 : 2 ≤ K d * √2 ^ d)
    {x₁ : ℝ} (h0 : π / 2 - 1 / 30 ≤ x₁) (h1 : x₁ < π / 2) : 0 < Psi1 d x₁ := by
  have hpi3 := pi_gt_three
  have hx4 : π / 4 ≤ x₁ := by linarith
  have hx0 : 0 ≤ x₁ := by linarith
  have _hK2 := hK2
  rw [aux_psi1_unfold]
  set δ := π / 2 - x₁ with hδ
  have hδ0 : 0 < δ := by linarith
  have hδ1 : δ ≤ 1 / 30 := by linarith
  -- split `[0, x₁] = [0, π/4] ∪ [π/4, x₁]` and drop the first piece (`≥ 0`)
  have iGa : IntervalIntegrable (fun x => gcap d x (δ + x) * sin x ^ (d - 2)) volume 0
      (π / 4) :=
    intervalIntegrable_gcap_sin_pow d hx0 h1.le le_rfl (by positivity) (by linarith)
  have iGb : IntervalIntegrable (fun x => gcap d x (δ + x) * sin x ^ (d - 2)) volume
      (π / 4) x₁ :=
    intervalIntegrable_gcap_sin_pow d hx0 h1.le (by positivity) hx4 h1.le
  rw [← intervalIntegral.integral_add_adjacent_intervals iGa iGb]
  have hA0 : 0 ≤ ∫ x in (0 : ℝ)..(π / 4), gcap d x (δ + x) * sin x ^ (d - 2) := by
    refine intervalIntegral.integral_nonneg (by positivity) fun x hx => ?_
    exact mul_nonneg (Cert.gcap_nonneg hx.1 (by linarith) (by linarith [hx.2]))
      (pow_nonneg (sin_nonneg_of_nonneg_of_le_pi hx.1 (by linarith [hx.2])) _)
  -- the comparison integrand on `[π/4, x₁]` and its antiderivative
  have hsinpos : ∀ y, π / 4 ≤ y → y ≤ π / 2 → 0 < sin (δ + y) := fun y h h' =>
    sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  set C := 2 * K d * sin δ * cos δ with hC
  have hderiv : ∀ x ∈ uIcc (π / 4) x₁, HasDerivAt (fun y => -C * (sin (δ + y) ^ 2)⁻¹)
      (K d * (4 * sin δ * cos δ * cos (δ + x) / sin (δ + x) ^ 3)) x := by
    intro x hx
    rw [uIcc_of_le hx4] at hx
    have hs := hsinpos x hx.1 (by linarith [hx.2])
    have h := ((((hasDerivAt_sin (δ + x)).comp x ((hasDerivAt_id x).const_add δ)).pow 2).inv
      (pow_ne_zero 2 hs.ne')).const_mul (-C)
    refine h.congr_deriv ?_
    show -C * (-(((2 : ℕ) : ℝ) * sin (δ + x) ^ (2 - 1) * (cos (δ + x) * 1)) /
      (sin (δ + x) ^ 2) ^ 2) = _
    rw [hC]
    push_cast
    field_simp
    ring
  have iF : IntervalIntegrable (fun x => K d * (4 * sin δ * cos δ * cos (δ + x) /
      sin (δ + x) ^ 3)) volume (π / 4) x₁ := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hx4]
    refine continuousOn_const.mul (ContinuousOn.div (by fun_prop) (by fun_prop) ?_)
    intro y hy
    exact pow_ne_zero 3 (hsinpos y hy.1 (by linarith [hy.2])).ne'
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv iF
  have hB : (∫ x in (π / 4)..x₁, K d * (4 * sin δ * cos δ * cos (δ + x) / sin (δ + x) ^ 3)) ≤
      ∫ x in (π / 4)..x₁, gcap d x (δ + x) * sin x ^ (d - 2) := by
    refine intervalIntegral.integral_mono_on hx4 iF iGb fun x hx => ?_
    exact gcap_mul_sin_pow_ge hd hx.1 hδ0 (by linarith [hx.2])
  rw [hFTC] at hB
  -- the `fcap` tail: `≥ (π/2 − x₁)(K − 2)`
  have iFc : IntervalIntegrable (fun x => fcap d x * sin x ^ (d - 2)) volume x₁ (π / 2) :=
    intervalIntegrable_fcap_sin_pow d hx0 h1.le le_rfl
  have hCc : (∫ _ in x₁..(π / 2), (K d - 2 : ℝ)) ≤
      ∫ x in x₁..(π / 2), fcap d x * sin x ^ (d - 2) :=
    intervalIntegral.integral_mono_on h1.le intervalIntegrable_const iFc fun x hx =>
      fcap_mul_sin_pow_ge (by omega) hK2 (hx0.trans hx.1) hx.2
  rw [intervalIntegral.integral_const, smul_eq_mul] at hCc
  -- closed values: `sin (δ + x₁) = 1`, `sin² (δ + π/4) = (c + s)²/2`
  have hv1 : sin (δ + x₁) = 1 := by
    rw [show δ + x₁ = π / 2 by rw [hδ]; ring, sin_pi_div_two]
  have hv2 : sin (δ + π / 4) ^ 2 = (cos δ + sin δ) ^ 2 / 2 := by
    rw [sin_add, cos_pi_div_four, sin_pi_div_four]
    have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
    linear_combination ((sin δ + cos δ) ^ 2 / 4) * h2
  simp only [hv1, hv2, one_pow, inv_one] at hB
  have hcs0 : 0 < cos δ + sin δ := by
    have := cos_pos_of_mem_Ioo (x := δ) ⟨by linarith, by linarith⟩
    have := sin_pos_of_pos_of_lt_pi hδ0 (by linarith)
    linarith
  have hB' : 2 * K d * sin δ * cos δ * (2 / (cos δ + sin δ) ^ 2 - 1) ≤
      ∫ x in (π / 4)..x₁, gcap d x (δ + x) * sin x ^ (d - 2) := by
    refine le_trans (le_of_eq ?_) hB
    rw [hC]
    field_simp
    ring
  have key := aux_tail_key hδ0 hδ1 (sin_gt_sub_cube hδ0) (sin_le hδ0.le)
    (one_sub_sq_div_two_le_cos (x := δ)) (cos_le_one δ) (sin_sq_add_cos_sq δ) hK (K_le_two d)
  have hδx : π / 2 - x₁ = δ := rfl
  rw [hδx] at hCc
  linarith

end Sausage.Cert1D

#print axioms Sausage.Cert1D.Psi1_ge_right_gen
#print axioms Sausage.Cert1D.fcap_mul_sin_pow_ge
#print axioms Sausage.Cert1D.gcap_mul_sin_pow_ge
#print axioms Sausage.Cert1D.Psi1_tail_pos_gen
