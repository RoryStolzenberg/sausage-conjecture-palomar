module

public import SausageLean.Deep.Tri

@[expose] public section

/-!
# (TRI-6), the exact route

At `d = 6` the inner integral of `tri_hb` is elementary:
`∫_0^U u³ (m² + q²u²)^{−2} du = (1/(2q⁴)) [log(1 + s) − s/(1 + s)]`, `s = q²U²/m²`
(`integral_u3_rpow`), and with `g(s) := log(1+s) − s/(1+s) ≤ s²/2 − 2s³/3 + 3s⁴/4` for `s ≥ 0`
(`log_sub_div_le`: the difference vanishes at `0` and has derivative `s(4s³ + 3s⁴)/(1+s)² ≥ 0`),
`tri_hb` gives `Ñ ≥ (q⁵/5)[U⁴/4 − (T_6/ℓ²) g(s)/(2q⁴)]`, which is `≥ 0` as soon as
`m⁴ ℓ² ≥ T_6 (1 − 4s/3 + 3s²/2)`; with `s = 3/(2x) − 1`, `x = m² = ℓ² + q² ∈ [4/3, 3/2]`
(`q ≥ ρ₂`, `q < ρ₃`), that is `x² ℓ² ≥ T_6 (23/6 − 13/(2x) + 27/(8x²))` (`box_ineq_six`), whose
minimum over `ℓ ≥ 1`, `x ∈ [4/3, 3/2]` is at `(1, 4/3)`: **`16/9 ≥ T_6 · 329/384`**, i.e.
`π ≥ 3.084375` (Mathlib's `Real.pi_gt_d2`: `3.14 < π`).

Source: the paper's proof of the near-part bound at `d ∈ {6, 7}`, the case `d = 6`.
-/

open scoped Real

noncomputable section

namespace Sausage.Deep

private lemma aux_tri6_phi_deriv {s : ℝ} (hs : -1 < s) :
    HasDerivAt
      (fun s : ℝ => s ^ 2 / 2 - 2 * s ^ 3 / 3 + 3 * s ^ 4 / 4 - Real.log (1 + s) + s / (1 + s))
      (s ^ 4 * (4 + 3 * s) / (1 + s) ^ 2) s := by
  have h1 : (1 + s) ≠ 0 := by linarith
  have hl : HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 / (1 + s)) s := by
    have := ((hasDerivAt_id s).const_add 1).log h1
    simpa using this
  have hd : HasDerivAt (fun s : ℝ => s / (1 + s)) ((1 * (1 + s) - s * 1) / (1 + s) ^ 2) s :=
    (hasDerivAt_id s).div ((hasDerivAt_id s).const_add 1) h1
  have hp : HasDerivAt (fun s : ℝ => s ^ 2 / 2 - 2 * s ^ 3 / 3 + 3 * s ^ 4 / 4)
      (s - 2 * s ^ 2 + 3 * s ^ 3) s := by
    have := (((hasDerivAt_pow 2 s).div_const 2).sub
      (((hasDerivAt_pow 3 s).const_mul 2).div_const 3)).add
      (((hasDerivAt_pow 4 s).const_mul 3).div_const 4)
    convert this using 1
    push_cast; ring
  convert (hp.sub hl).add hd using 1
  field_simp
  ring

/-- `log(1 + s) − s/(1 + s) ≤ s²/2 − 2s³/3 + 3s⁴/4` for `s ≥ 0`. -/
theorem log_sub_div_le {s : ℝ} (hs : 0 ≤ s) :
    Real.log (1 + s) - s / (1 + s) ≤ s ^ 2 / 2 - 2 * s ^ 3 / 3 + 3 * s ^ 4 / 4 := by
  set φ : ℝ → ℝ :=
    fun s => s ^ 2 / 2 - 2 * s ^ 3 / 3 + 3 * s ^ 4 / 4 - Real.log (1 + s) + s / (1 + s)
    with hφ
  have hmono : MonotoneOn φ (Set.Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (f' := fun s => s ^ 4 * (4 + 3 * s) / (1 + s) ^ 2) ?_ ?_ ?_
    · intro x hx
      exact (aux_tri6_phi_deriv (by simp at hx; linarith)).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      exact (aux_tri6_phi_deriv (by simp at hx; linarith)).hasDerivWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      simp at hx
      positivity
  have := hmono (Set.mem_Ici.2 le_rfl) hs hs
  simp [φ] at this
  linarith

private lemma aux_tri6_rpow {w : ℝ} (hw : 0 < w) :
    w ^ (-((6 : ℝ) - 2) / 2) = (w ^ 2)⁻¹ := by
  rw [show -((6 : ℝ) - 2) / 2 = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hw.le,
    Real.rpow_natCast]

private lemma aux_tri6_Phi_deriv {m q : ℝ} (hm : 0 < m) (hq : 0 < q) (u : ℝ) :
    HasDerivAt (fun u : ℝ => 1 / (2 * q ^ 4) *
        (Real.log (m ^ 2 + q ^ 2 * u ^ 2) + m ^ 2 / (m ^ 2 + q ^ 2 * u ^ 2)))
      (u ^ 3 * ((m ^ 2 + q ^ 2 * u ^ 2) ^ 2)⁻¹) u := by
  have hw : 0 < m ^ 2 + q ^ 2 * u ^ 2 := by positivity
  have hg : HasDerivAt (fun u : ℝ => m ^ 2 + q ^ 2 * u ^ 2) (q ^ 2 * (2 * u)) u := by
    have := ((hasDerivAt_pow 2 u).const_mul (q ^ 2)).const_add (m ^ 2)
    convert this using 1; push_cast; ring
  have h1 := hg.log hw.ne'
  have h2 := (hasDerivAt_const u (m ^ 2)).div hg hw.ne'
  convert ((h1.add h2).const_mul (1 / (2 * q ^ 4))) using 1
  field_simp
  ring

/-- `∫_0^U u³ (m² + q²u²)^{−2} du = (1/(2q⁴)) [log(1 + s) − s/(1 + s)]`, `s = q²U²/m²`
(`m, q > 0`, `U ≥ 0`); the exponent is written as `tri_hb` at `d = 6` produces it. -/
theorem integral_u3_rpow {m q U : ℝ} (hm : 0 < m) (hq : 0 < q) (hU : 0 ≤ U) :
    ∫ u in (0 : ℝ)..U, u ^ 3 * (m ^ 2 + q ^ 2 * u ^ 2) ^ (-((6 : ℝ) - 2) / 2) =
      1 / (2 * q ^ 4) *
        (Real.log (1 + q ^ 2 * U ^ 2 / m ^ 2) -
          (q ^ 2 * U ^ 2 / m ^ 2) / (1 + q ^ 2 * U ^ 2 / m ^ 2)) := by
  have hw : ∀ u : ℝ, 0 < m ^ 2 + q ^ 2 * u ^ 2 := fun u => by positivity
  have hcongr : (fun u : ℝ => u ^ 3 * (m ^ 2 + q ^ 2 * u ^ 2) ^ (-((6 : ℝ) - 2) / 2)) =
      fun u => u ^ 3 * ((m ^ 2 + q ^ 2 * u ^ 2) ^ 2)⁻¹ := by
    funext u; rw [aux_tri6_rpow (hw u)]
  -- FTC with `Φ(u) = (1/(2q⁴)) [log(m² + q²u²) + m²/(m² + q²u²)]`; valid on all of `ℝ`, so
  -- the sign of `U` (`hU`) is not used.
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => aux_tri6_Phi_deriv hm hq u)]
  · have hm2 : 0 < m ^ 2 := by positivity
    have hW := hw U
    have hlog : Real.log (1 + q ^ 2 * U ^ 2 / m ^ 2) =
        Real.log (m ^ 2 + q ^ 2 * U ^ 2) - Real.log (m ^ 2) := by
      rw [← Real.log_div hW.ne' hm2.ne']
      congr 1; field_simp
    rw [hlog]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
    field_simp
    ring
  · exact (Continuous.intervalIntegrable (by
      exact (continuous_pow 3).mul
        (Continuous.inv₀ (by fun_prop) fun u => (pow_pos (hw u) 2).ne')) _ _)

/-- The box inequality: `T_6 (23/6 − 13/(2x) + 27/(8x²)) ≤ x² ℓ²` for `ℓ ≥ 1`,
`x ∈ [4/3, 3/2]`; in words, at the binding corner `(1, 4/3)`: `16/9 ≥ T_6 · 329/384`. -/
theorem box_ineq_six {ℓ x : ℝ} (hℓ : 1 ≤ ℓ) (hx : 4 / 3 ≤ x) (hx' : x ≤ 3 / 2) :
    T 6 * (23 / 6 - 13 / (2 * x) + 27 / (8 * x ^ 2)) ≤ x ^ 2 * ℓ ^ 2 := by
  have hpi := Real.pi_gt_d2
  have hx0 : 0 < x := by linarith
  have hB : 23 / 6 - 13 / (2 * x) + 27 / (8 * x ^ 2) =
      (92 * x ^ 2 - 156 * x + 81) / (24 * x ^ 2) := by
    field_simp; ring
  have hBpos : 0 ≤ (92 * x ^ 2 - 156 * x + 81) := by nlinarith [sq_nonneg (x - 1)]
  have hl2 : x ^ 2 ≤ x ^ 2 * ℓ ^ 2 := le_mul_of_one_le_right (sq_nonneg x) (by nlinarith)
  refine le_trans ?_ hl2
  rw [T_six, hB, div_mul_div_comm, div_le_iff₀ (by positivity)]
  -- `π > 3.14` and `ℓ = 1`: a quartic inequality in `x`, tight (slack ≈ 1.8 %) at `x = 4/3`.
  -- It holds for every `x ≥ 4/3` (the `x⁴` side dominates), so `hx'` is not used.
  have hpoly : 32 * (92 * x ^ 2 - 156 * x + 81) ≤ 3.14 * (5 * (24 * x ^ 4)) := by
    nlinarith [sq_nonneg (x - 4 / 3),
      mul_nonneg (sub_nonneg.2 hx) (sq_nonneg (x - 4 / 3)), pow_le_pow_left₀ (by norm_num) hx 2]
  have : 3.14 * (5 * (24 * x ^ 4)) ≤ π * (5 * (24 * x ^ 4)) :=
    mul_le_mul_of_nonneg_right hpi.le (by positivity)
  nlinarith

/-- **(TRI-6)**. -/
theorem tri_six {ℓ q : ℝ} (hℓ : 1 ≤ ℓ) (hℓ' : ℓ < tau 6) (hq2 : rho2 ℓ ≤ q)
    (hq3 : q < rho3 ℓ) :
    0 ≤ ∫ x in (0 : ℝ)..Real.arccos (q / rho3 ℓ),
      Nprofile 6 ℓ (q / Real.cos x) * Real.sin x ^ 3 := by
  have hT6 : 0 < T 6 := by rw [T_six]; positivity
  have hℓ0 : 0 < ℓ := by linarith
  have hℓ2 : ℓ ^ 2 < 4 / 3 :=
    lt_of_lt_of_le (pow_lt_pow_left₀ hℓ' hℓ0.le (by norm_num)) tau_six_sq_le
  have hρ2 : rho2 ℓ ^ 2 = 4 / 3 - ℓ ^ 2 := Real.sq_sqrt (by linarith)
  have hρ2pos : 0 < rho2 ℓ := Real.sqrt_pos.2 (by linarith)
  have hq0 : 0 < q := lt_of_lt_of_le hρ2pos hq2
  have hq2' : 4 / 3 - ℓ ^ 2 ≤ q ^ 2 := by
    rw [← hρ2]; exact pow_le_pow_left₀ hρ2pos.le hq2 2
  have hρ3sq : ℓ ^ 2 + rho3 ℓ ^ 2 = 3 / 2 := sq_add_rho3_sq (by linarith)
  have hρ3pos : 0 < rho3 ℓ := rho3_pos (by linarith)
  have hq3' : q ^ 2 < rho3 ℓ ^ 2 := pow_lt_pow_left₀ hq3 hq0.le (by norm_num)
  have hA0 : 0 ≤ Real.arccos (q / rho3 ℓ) := Real.arccos_nonneg _
  have hA : Real.arccos (q / rho3 ℓ) < π / 2 :=
    Real.arccos_lt_pi_div_two.2 (div_pos hq0 hρ3pos)
  have hU0 : 0 ≤ Real.tan (Real.arccos (q / rho3 ℓ)) :=
    Real.tan_nonneg_of_nonneg_of_le_pi_div_two hA0 hA.le
  have hU2 : Real.tan (Real.arccos (q / rho3 ℓ)) ^ 2 = rho3 ℓ ^ 2 / q ^ 2 - 1 :=
    tan_arccos_sq hq0 hq3.le
  have hb := tri_hb (d := 6) (by norm_num) hℓ0 hq0 hA0 hA
  simp only [Nat.cast_ofNat, show (6 : ℕ) - 3 = 3 from rfl, show (6 : ℕ) - 1 = 5 from rfl] at hb
  refine le_trans ?_ hb
  set U := Real.tan (Real.arccos (q / rho3 ℓ)) with hUdef
  set m := Real.sqrt (ℓ ^ 2 + q ^ 2) with hmdef
  have hm2 : m ^ 2 = ℓ ^ 2 + q ^ 2 := Real.sq_sqrt (by positivity)
  have hm : 0 < m := Real.sqrt_pos.2 (by positivity)
  set c := T 6 / ℓ ^ 2 with hc
  have hw : ∀ u : ℝ, 0 < m ^ 2 + q ^ 2 * u ^ 2 := fun u => by positivity
  have hfun :
      (fun u : ℝ => u ^ 3 * (1 - c * (ℓ ^ 2 + q ^ 2 + q ^ 2 * u ^ 2) ^ (-((6 : ℝ) - 2) / 2)))
      = fun u => u ^ 3 - c * (u ^ 3 * (m ^ 2 + q ^ 2 * u ^ 2) ^ (-((6 : ℝ) - 2) / 2)) := by
    funext u; rw [hm2]; ring
  have hcont : Continuous fun u : ℝ => u ^ 3 * (m ^ 2 + q ^ 2 * u ^ 2) ^ (-((6 : ℝ) - 2) / 2) :=
    (continuous_pow 3).mul ((by fun_prop : Continuous fun u : ℝ => m ^ 2 + q ^ 2 * u ^ 2).rpow_const
      fun u => Or.inl (hw u).ne')
  rw [hfun, intervalIntegral.integral_sub ((continuous_pow 3).intervalIntegrable _ _)
    ((hcont.const_mul c).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
    integral_pow, integral_u3_rpow hm hq0 hU0]
  -- the algebra
  set x := m ^ 2 with hx
  have hV : q ^ 2 * U ^ 2 = 3 / 2 - x := by
    rw [hU2, hm2]; field_simp; linarith
  set s := q ^ 2 * U ^ 2 / x with hsdef
  have hx0 : 0 < x := by positivity
  have hx43 : 4 / 3 ≤ x := by rw [hm2]; linarith
  have hx32 : x ≤ 3 / 2 := by rw [hm2]; linarith
  have hs0 : 0 ≤ s := div_nonneg (by positivity) hx0.le
  have hsx : q ^ 2 * U ^ 2 = s * x := by rw [hsdef]; field_simp
  have hs : s = 3 / (2 * x) - 1 := by rw [hsdef, hV]; field_simp
  have hB : 1 - 4 * s / 3 + 3 * s ^ 2 / 2 = 23 / 6 - 13 / (2 * x) + 27 / (8 * x ^ 2) := by
    rw [hs]; field_simp; ring
  have hbox := box_ineq_six hℓ hx43 hx32
  rw [← hB] at hbox
  have hg := log_sub_div_le hs0
  set g := Real.log (1 + s) - s / (1 + s)
  have hU4 : U ^ 4 = (s * x) ^ 2 / q ^ 4 := by
    rw [← hsx]; field_simp
  have hc0 : 0 ≤ c := by positivity
  have hnum : 0 ≤ ℓ ^ 2 * (s * x) ^ 2 - 2 * T 6 * g := by
    have h1 : 2 * T 6 * g ≤ 2 * T 6 * (s ^ 2 / 2 - 2 * s ^ 3 / 3 + 3 * s ^ 4 / 4) :=
      mul_le_mul_of_nonneg_left hg (by positivity)
    have h2 : 0 ≤ s ^ 2 * (x ^ 2 * ℓ ^ 2 - T 6 * (1 - 4 * s / 3 + 3 * s ^ 2 / 2)) :=
      mul_nonneg (sq_nonneg s) (sub_nonneg.2 hbox)
    nlinarith
  refine mul_nonneg (by positivity) ?_
  convert (show 0 ≤ (ℓ ^ 2 * (s * x) ^ 2 - 2 * T 6 * g) / (4 * ℓ ^ 2 * q ^ 4) by positivity)
    using 1
  rw [show (3 : ℕ) + 1 = 4 from rfl, hU4, hc]
  push_cast
  field_simp
  ring

end Sausage.Deep
