module

public import SausageLean.Cert.Psi1Defs

@[expose] public section

/-!
# Pointwise facts about the `Ψ₁` integrands

The piecewise shape of `cscCap`, `secCap`, `hRad = wRad 2`, `gcap`, `fcap` (`Kernel.lean`,
`Peel.lean`) on `[0, π/2]`, the monotonicity of `gcap d x p` in `p`, and the two pointwise
floors the continuum and tail arguments use. Everything here is one-variable trigonometry;
no integrals. The checker and the other `Psi1*` files use these statements verbatim.

Definitions, for reference:
* `cscCap x = if sin x = 0 then √2 else min (1 / sin x) √2`
* `secCap p = if p < π/2 then min (1 / cos p) √2 else √2`
* `wRad L x = if x < π/2 then min (min (L/2/cos x) √2) (cscCap x) else 1`; `hRad = wRad 2`
* `fcap d x = K d * cscCap x ^ d - 2`
* `gcap d x p = K d * (min (secCap p) (cscCap x) ^ d - hRad p ^ d)`
-/

open Real Sausage

namespace Sausage.Cert

private lemma aux_pc_sqrt_two_sq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)

private lemma aux_pc_sin_pos {x : ℝ} (h0 : 0 < x) (h1 : x ≤ π / 2) : 0 < sin x :=
  Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])

private lemma aux_pc_sin_mono {x y : ℝ} (h0 : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ π / 2) :
    sin x ≤ sin y :=
  Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hy hxy

private lemma aux_pc_cos_pos {p : ℝ} (h0 : 0 ≤ p) (h1 : p < π / 2) : 0 < cos p :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h1⟩

/-- `cscCap` is antitone on `[0, π/2]`. -/
private lemma aux_pc_cscCap_anti {x p : ℝ} (hx : 0 ≤ x) (hxp : x ≤ p) (hp : p ≤ π / 2) :
    cscCap p ≤ cscCap x := by
  rcases hx.eq_or_lt with rfl | hx0
  · have hc : cscCap 0 = √2 := by simp [cscCap]
    rw [hc]; exact cscCap_le_sqrt_two p
  · have hsx := aux_pc_sin_pos hx0 (hxp.trans hp)
    have hsp := aux_pc_sin_pos (hx0.trans_le hxp) hp
    unfold cscCap
    simp only [hsx.ne', hsp.ne', ↓reduceIte]
    exact min_le_min (one_div_le_one_div_of_le hsx (aux_pc_sin_mono hx hxp hp)) le_rfl

private lemma aux_pc_secCap_le (p : ℝ) : secCap p ≤ √2 := by
  unfold secCap
  split_ifs
  · exact min_le_right _ _
  · exact le_rfl

/-- On `[0, π/4]`, `1/sin x ≥ √2`, so the cap binds: `cscCap x = √2` (at `x = 0` by the
`sin x = 0` branch). -/
theorem cscCap_eq_sqrt_two {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ π / 4) : cscCap x = √2 := by
  unfold cscCap
  split_ifs with hs
  · rfl
  · have hs0 : 0 < sin x := lt_of_le_of_ne (Real.sin_nonneg_of_nonneg_of_le_pi h0
      (by linarith [Real.pi_pos])) (Ne.symm hs)
    have hs4 : sin x ≤ √2 / 2 := by
      rw [← Real.sin_pi_div_four]; exact aux_pc_sin_mono h0 h1 (by linarith [Real.pi_pos])
    have hsq := aux_pc_sqrt_two_sq
    apply min_eq_right
    rw [le_div_iff₀ hs0]; nlinarith [Real.sqrt_nonneg 2]

/-- On `[π/4, π/2]`, `cscCap x = 1 / sin x`. -/
theorem cscCap_eq_inv_sin {x : ℝ} (h0 : π / 4 ≤ x) (h1 : x ≤ π / 2) : cscCap x = 1 / sin x := by
  have hs4 : √2 / 2 ≤ sin x := by
    rw [← Real.sin_pi_div_four]; exact aux_pc_sin_mono (by linarith [Real.pi_pos]) h0 h1
  have hs0 : 0 < sin x := lt_of_lt_of_le (by positivity) hs4
  have hsq := aux_pc_sqrt_two_sq
  unfold cscCap
  simp only [hs0.ne', ↓reduceIte]
  apply min_eq_left
  rw [div_le_iff₀ hs0]; nlinarith [Real.sqrt_nonneg 2]

/-- On `[0, π/4]`, `secCap p = 1 / cos p`. -/
theorem secCap_eq_inv_cos {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ π / 4) : secCap p = 1 / cos p := by
  have hp2 : p < π / 2 := by linarith [Real.pi_pos]
  have hc := aux_pc_cos_pos h0 hp2
  have hc4 : √2 / 2 ≤ cos p := by
    rw [← Real.cos_pi_div_four]
    exact Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos]) h1
  have hsq := aux_pc_sqrt_two_sq
  unfold secCap
  simp only [hp2, ↓reduceIte]
  apply min_eq_left
  rw [div_le_iff₀ hc]; nlinarith [Real.sqrt_nonneg 2]

/-- On `[π/4, π/2]`, `secCap p = √2` (at `p = π/2` by the `¬ p < π/2` branch). -/
theorem secCap_eq_sqrt_two {p : ℝ} (h0 : π / 4 ≤ p) (h1 : p ≤ π / 2) : secCap p = √2 := by
  unfold secCap
  split_ifs with hp2
  · have hc := aux_pc_cos_pos (by linarith [Real.pi_pos]) hp2
    have hc4 : cos p ≤ √2 / 2 := by
      rw [← Real.cos_pi_div_four]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos]) h0
    have hsq := aux_pc_sqrt_two_sq
    apply min_eq_right
    rw [le_div_iff₀ hc]; nlinarith [Real.sqrt_nonneg 2]
  · rfl

/-- On `[0, π/4]`, `hRad p = 1 / cos p`. -/
theorem hRad_eq_inv_cos {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ π / 4) : hRad p = 1 / cos p := by
  have hp2 : p < π / 2 := by linarith [Real.pi_pos]
  have hsec : secCap p = 1 / cos p := secCap_eq_inv_cos h0 h1
  have hsec2 : 1 / cos p ≤ √2 := hsec ▸ aux_pc_secCap_le p
  have hcsc : 1 / cos p ≤ cscCap p := by
    rw [cscCap_eq_sqrt_two h0 h1]; exact hsec2
  change wRad 2 p = _
  unfold wRad
  simp only [hp2, ↓reduceIte]
  rw [show (2 : ℝ) / 2 / cos p = 1 / cos p by ring, min_eq_left hsec2,
    min_eq_left hcsc]

/-- On `[π/4, π/2]`, `hRad p = 1 / sin p` (at `p = π/2` both sides are `1`). -/
theorem hRad_eq_inv_sin {p : ℝ} (h0 : π / 4 ≤ p) (h1 : p ≤ π / 2) : hRad p = 1 / sin p := by
  rcases h1.lt_or_eq with hp2 | rfl
  · have hc := aux_pc_cos_pos (by linarith [Real.pi_pos]) hp2
    have hcs : cos p ≤ sin p := by
      rw [← Real.sin_pi_div_two_sub]
      exact aux_pc_sin_mono (by linarith) (by linarith) h1
    have hsec : 1 / sin p ≤ 1 / cos p := one_div_le_one_div_of_le hc hcs
    have hcsc : cscCap p = 1 / sin p := cscCap_eq_inv_sin h0 h1
    have hcsc2 : 1 / sin p ≤ √2 := hcsc ▸ cscCap_le_sqrt_two p
    change wRad 2 p = _
    unfold wRad
    simp only [hp2, ↓reduceIte]
    rw [show (2 : ℝ) / 2 / cos p = 1 / cos p by ring, hcsc,
      min_eq_right (le_min hsec hcsc2)]
  · change wRad 2 (π / 2) = _
    rw [wRad_of_half_pi_le le_rfl, Real.sin_pi_div_two, div_one]

/-- `secCap p ∈ [1, √2]` for `p ∈ [0, π/2]`. -/
theorem one_le_secCap {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ π / 2) : 1 ≤ secCap p := by
  unfold secCap
  split_ifs with hp2
  · have hc := aux_pc_cos_pos h0 hp2
    refine le_min ?_ Real.one_lt_sqrt_two.le
    rw [le_div_iff₀ hc, one_mul]; exact Real.cos_le_one p
  · exact Real.one_lt_sqrt_two.le

theorem secCap_le_sqrt_two (p : ℝ) : secCap p ≤ √2 := by
  exact aux_pc_secCap_le p

/-- Below the quarter turn the served-side gain vanishes: for `0 ≤ x ≤ p ≤ π/4`,
`min (secCap p) (cscCap x) = 1/cos p = hRad p`, so `gcap d x p = 0`. -/
theorem gcap_eq_zero_of_le_quarter {d : ℕ} {x p : ℝ} (hx : 0 ≤ x) (hxp : x ≤ p)
    (hp : p ≤ π / 4) : gcap d x p = 0 := by
  have hp0 : 0 ≤ p := hx.trans hxp
  have hsec2 : 1 / cos p ≤ √2 := secCap_eq_inv_cos hp0 hp ▸ secCap_le_sqrt_two p
  unfold gcap
  rw [secCap_eq_inv_cos hp0 hp, cscCap_eq_sqrt_two hx (hxp.trans hp), min_eq_left hsec2,
    hRad_eq_inv_cos hp0 hp, sub_self, mul_zero]

/-- Above the quarter turn: for `0 ≤ x ≤ p`, `π/4 ≤ p ≤ π/2`, `secCap p = √2 ≥ cscCap x` and
`hRad p = 1/sin p`, so `gcap d x p = K d * (cscCap x ^ d − (1 / sin p) ^ d)`. -/
theorem gcap_eq_of_quarter_le {d : ℕ} {x p : ℝ} (hx : 0 ≤ x) (hxp : x ≤ p) (hp : π / 4 ≤ p)
    (hp' : p ≤ π / 2) : gcap d x p = K d * (cscCap x ^ d - (1 / sin p) ^ d) := by
  unfold gcap
  rw [secCap_eq_sqrt_two hp hp', min_eq_right (cscCap_le_sqrt_two x), hRad_eq_inv_sin hp hp']

/-- `gcap d x p ≥ 0` for `0 ≤ x ≤ p ≤ π/2` (`d ≥ 1`): `min (secCap p) (cscCap x) ≥ hRad p`
because `cscCap x ≥ cscCap p` (`csc` decreases on `(0, π/2]`) and `secCap p ≥ min(sec p, √2)`. -/
theorem gcap_nonneg {d : ℕ} {x p : ℝ} (hx : 0 ≤ x) (hxp : x ≤ p) (hp : p ≤ π / 2) :
    0 ≤ gcap d x p := by
  have hp0 : 0 ≤ p := hx.trans hxp
  have hpπ : p ≤ π := by linarith [Real.pi_pos]
  have h1 : 1 ≤ hRad p := one_le_wRad le_rfl hp0 hpπ
  have hle : hRad p ≤ min (secCap p) (cscCap x) := by
    by_cases hp2 : p < π / 2
    · have hh : hRad p = min (min (1 / cos p) √2) (cscCap p) := by
        change wRad 2 p = _
        unfold wRad
        simp only [hp2, ↓reduceIte]
        rw [show (2 : ℝ) / 2 / cos p = 1 / cos p by ring]
      have hs : secCap p = min (1 / cos p) √2 := by unfold secCap; simp only [hp2, ↓reduceIte]
      rw [hh, hs]
      exact le_min (min_le_left _ _) ((min_le_right _ _).trans (aux_pc_cscCap_anti hx hxp hp))
    · rw [show hRad p = 1 from wRad_of_half_pi_le (not_lt.1 hp2)]
      exact le_min (one_le_secCap hp0 hp) (one_le_cscCap hx (hxp.trans hpπ))
  unfold gcap
  exact mul_nonneg (K_pos d).le
    (sub_nonneg.2 (pow_le_pow_left₀ (zero_le_one.trans h1) hle d))

/-- **Monotonicity in `p`**: for `0 ≤ x ≤ p ≤ p' ≤ π/2`, `gcap d x p ≤ gcap d x p'`. Below `π/4`
both are `0`; above, `−(1/sin p)^d` increases; across, use `gcap_nonneg`. -/
theorem gcap_mono_p {d : ℕ} {x p p' : ℝ} (hx : 0 ≤ x) (hxp : x ≤ p) (hpp : p ≤ p')
    (hp' : p' ≤ π / 2) : gcap d x p ≤ gcap d x p' := by
  have hp0 : 0 ≤ p := hx.trans hxp
  by_cases hp4 : p ≤ π / 4
  · rw [gcap_eq_zero_of_le_quarter hx hxp hp4]
    exact gcap_nonneg hx (hxp.trans hpp) hp'
  · have hp4' : π / 4 ≤ p := (not_le.1 hp4).le
    rw [gcap_eq_of_quarter_le hx hxp hp4' (hpp.trans hp'),
      gcap_eq_of_quarter_le hx (hxp.trans hpp) (hp4'.trans hpp) hp']
    have hsp := aux_pc_sin_pos (by linarith [Real.pi_pos]) (hpp.trans hp')
    have hsp' := aux_pc_sin_pos (by linarith [Real.pi_pos]) hp'
    have hinv : 1 / sin p' ≤ 1 / sin p :=
      one_div_le_one_div_of_le hsp (aux_pc_sin_mono hp0 hpp hp')
    exact mul_le_mul_of_nonneg_left
      (sub_le_sub_left (pow_le_pow_left₀ (by positivity) hinv d) _) (K_pos d).le

/-- **The continuum floor**: for `0 ≤ x ≤ p ≤ π/2`, `fcap d x − gcap d x p ≥ K d − 2`, because
`min (secCap p) (cscCap x) ≤ cscCap x` and `hRad p ≥ 1`. -/
theorem fcap_sub_gcap_ge {d : ℕ} {x p : ℝ} (hx : 0 ≤ x) (hxp : x ≤ p) (hp : p ≤ π / 2) :
    K d - 2 ≤ fcap d x - gcap d x p := by
  have hp0 : 0 ≤ p := hx.trans hxp
  have hpπ : p ≤ π := by linarith [Real.pi_pos]
  have h1 : 1 ≤ hRad p := one_le_wRad le_rfl hp0 hpπ
  have hm0 : 0 ≤ min (secCap p) (cscCap x) :=
    zero_le_one.trans (le_min (one_le_secCap hp0 hp) (one_le_cscCap hx (hxp.trans hpπ)))
  have hA : min (secCap p) (cscCap x) ^ d ≤ cscCap x ^ d :=
    pow_le_pow_left₀ hm0 (min_le_right _ _) d
  have hB : 1 ≤ hRad p ^ d := one_le_pow₀ h1
  have hK := (K_pos d).le
  have e1 := mul_nonneg hK (sub_nonneg.2 hA)
  have e2 := mul_nonneg hK (sub_nonneg.2 hB)
  unfold fcap gcap
  nlinarith

/-- **The tail floor for `fcap`** at `d = 5`: on `[0, π/2]`, `fcap 5 x · sin³ x ≥ K 5 − 2`. On
`[π/4, π/2]` it is `K/sin² x − 2 sin³ x ≥ K − 2`; on `[0, π/4]` it is `(4√2 K − 2) sin³ x ≥ 0`. -/
theorem fcap_mul_sin_cube_ge {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ π / 2) :
    K 5 - 2 ≤ fcap 5 x * sin x ^ 3 := by
  unfold fcap
  rw [Sausage.Cert.K_five]
  have hs : 0 ≤ sin x := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos])
  by_cases h4 : x ≤ π / 4
  · rw [cscCap_eq_sqrt_two h0 h4]
    have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h5 : √2 ^ 5 = 4 * √2 := by
      calc √2 ^ 5 = (√2 ^ 2) ^ 2 * √2 := by ring
        _ = 4 * √2 := by rw [h2]; norm_num
    rw [h5]
    have : 0 ≤ (16 / 15 * (4 * √2) - 2) * sin x ^ 3 :=
      mul_nonneg (by nlinarith [Real.one_lt_sqrt_two]) (pow_nonneg hs 3)
    linarith
  · have h4' : π / 4 ≤ x := (not_le.1 h4).le
    rw [cscCap_eq_inv_sin h4' h1]
    have hs0 := aux_pc_sin_pos (by linarith [Real.pi_pos]) h1
    have hs1 := Real.sin_le_one x
    have e : (16 / 15 * (1 / sin x) ^ 5 - 2) * sin x ^ 3 = 16 / 15 * (1 / sin x ^ 2)
        - 2 * sin x ^ 3 := by
      field_simp
    rw [e]
    have hi : 1 ≤ 1 / sin x ^ 2 := one_le_one_div (by positivity) (pow_le_one₀ hs hs1)
    have hc : sin x ^ 3 ≤ 1 := pow_le_one₀ hs hs1
    linarith

/-- **The tail floor for `gcap`** at `d = 5`: for `π/4 ≤ x ≤ p ≤ π/2`,
`gcap 5 x p · sin³ x = K (1/sin² x − sin³ x / sin⁵ p) ≥ K (1/sin² x − 1/sin² p)`, since
`sin x ≤ sin p`. -/
theorem gcap_mul_sin_cube_ge {x p : ℝ} (hx : π / 4 ≤ x) (hxp : x ≤ p) (hp : p ≤ π / 2) :
    K 5 * (1 / sin x ^ 2 - 1 / sin p ^ 2) ≤ gcap 5 x p * sin x ^ 3 := by
  have hx0 : 0 ≤ x := by linarith [Real.pi_pos]
  rw [gcap_eq_of_quarter_le hx0 hxp (hx.trans hxp) hp, cscCap_eq_inv_sin hx (hxp.trans hp)]
  have hsx := aux_pc_sin_pos (by linarith [Real.pi_pos]) (hxp.trans hp)
  have hsp := aux_pc_sin_pos (by linarith [Real.pi_pos]) hp
  have hle : sin x ≤ sin p := aux_pc_sin_mono hx0 hxp hp
  have e : ((1 / sin x) ^ 5 - (1 / sin p) ^ 5) * sin x ^ 3
      = 1 / sin x ^ 2 - sin x ^ 3 / sin p ^ 5 := by
    field_simp
  rw [mul_assoc, e]
  refine mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ _) (K_pos 5).le
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h3 : sin x ^ 3 ≤ sin p ^ 3 := pow_le_pow_left₀ hsx.le hle 3
  calc sin x ^ 3 * sin p ^ 2 ≤ sin p ^ 3 * sin p ^ 2 :=
        mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = 1 * sin p ^ 5 := by ring

end Sausage.Cert
