module

public import SausageLean.EndCell
public import SausageLean.PlanePolar
public import SausageLean.Circle

@[expose] public section

/-!
# The rank-2 kernel `Ĝ`, the Beta integral, and the anchor `J(90°) = π/K_d`

For a code in a plane `L`, `w_2(α_E(u))` depends on `u` only through `P_L u = cos φ · v`
(`PlanePolar.lean`), and `A(u) = cos φ · cos m(v)` with `m(v)` the angular distance on the circle
to the nearest code point. The inner `φ`-integral is

`Ĝ(m) := ∫_0^{π/2} w_2(arccos(cos φ cos m)) · (d − 2) cos φ sin^{d−3}φ dφ`,

for which: `Ĝ(m) = 1` for `m ∈ [90°, 270°]` (`A ≤ 0`, kernel `1`); **`Ĝ(m) = csc² m` for
`m ∈ [45°, 90°)`** (there `w_2 = csc^d` and the integral is the Beta integral
`(d−2) ∫_0^{π/2} (1 − u cos²φ)^{−d/2} cos φ sin^{d−3}φ dφ = 1/(1 − u)`, `u = cos² m`, by the
antiderivative `sin^{d−2}φ (1 − u cos²φ)^{−(d−2)/2} / ((d − 2)(1 − u))`); and `Ĝ` is never
evaluated below `45°`. The anchor `J := ∫_0^{π/2} Ĝ = π/K_d` comes from the END
identity `𝔐({η}, 2) = 0` read in the same coordinates.
-/

open MeasureTheory Metric Set InnerProductGeometry
open scoped RealInnerProductSpace Real ENNReal

noncomputable section

namespace Sausage

variable {d : ℕ}

/-- `Ĝ(m)`, the inner integral of the rank-2 reduction. -/
def Ghat (d : ℕ) (m : ℝ) : ℝ :=
  ∫ φ in (0 : ℝ)..(π / 2), wKernel d 2 (Real.arccos (Real.cos φ * Real.cos m)) *
    (((d : ℝ) - 2) * (Real.cos φ * Real.sin φ ^ (d - 3)))

/-- `B_{2,d} = ∫_0^{π/2} cos φ sin^{d−3}φ dφ = 1/(d − 2)`. -/
private lemma aux_pk_int_cos_sin_pow (n : ℕ) :
    ∫ φ in (0 : ℝ)..(π / 2), Real.cos φ * Real.sin φ ^ n = 1 / ((n : ℝ) + 1) := by
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) (π / 2), HasDerivAt
      (fun x => Real.sin x ^ (n + 1) / ((n : ℝ) + 1)) (Real.cos x * Real.sin x ^ n) x := by
    intro x _
    have h := ((Real.hasDerivAt_sin x).pow (n + 1)).div_const ((n : ℝ) + 1)
    convert h using 1
    have : (n : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Real.continuous_cos.mul (Real.continuous_sin.pow n)).intervalIntegrable _ _)]
  simp

theorem projConst_two (hd : 3 ≤ d) : projConst 2 d = 1 / ((d : ℝ) - 2) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 3 := ⟨d - 3, by omega⟩
  unfold projConst
  rw [show n + 3 - 2 - 1 = n by omega, show (2 : ℕ) - 1 = 1 by rfl]
  simp only [pow_one]
  rw [aux_pk_int_cos_sin_pow]
  push_cast
  ring_nf

/-- The weight `(d − 2) cos φ sin^{d−3} φ` has total mass `1` on `[0, π/2]`. -/
private lemma aux_pk_int_weight (hd : 3 ≤ d) :
    ∫ φ in (0 : ℝ)..(π / 2), ((d : ℝ) - 2) * (Real.cos φ * Real.sin φ ^ (d - 3)) = 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 3 := ⟨d - 3, by omega⟩
  rw [intervalIntegral.integral_const_mul, show n + 3 - 3 = n by omega, aux_pk_int_cos_sin_pow]
  have : (n : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp
  ring

private lemma aux_pk_weight_nonneg {φ : ℝ} (hd : 3 ≤ d) (h0 : 0 ≤ φ) (h1 : φ ≤ π / 2) :
    0 ≤ ((d : ℝ) - 2) * (Real.cos φ * Real.sin φ ^ (d - 3)) := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  refine mul_nonneg (by linarith) (mul_nonneg ?_ (pow_nonneg ?_ _))
  · exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], h1⟩
  · exact Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos])

private lemma aux_pk_continuous_weight :
    Continuous fun φ : ℝ => ((d : ℝ) - 2) * (Real.cos φ * Real.sin φ ^ (d - 3)) := by
  fun_prop

/-- The denominator `D(x) = max(cos x, sin x, min(1, 1 − cos x))`, positive everywhere. -/
private lemma aux_pk_den_pos (x : ℝ) :
    0 < max (Real.cos x) (max (Real.sin x) (min 1 (1 - Real.cos x))) := by
  rcases le_or_gt (Real.cos x) 0 with h | h
  · exact lt_max_of_lt_right (lt_max_of_lt_right (lt_min one_pos (by linarith)))
  · exact lt_max_of_lt_left h

private lemma aux_pk_one_sub_cos_le_sin {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ π / 2) :
    1 - Real.cos x ≤ Real.sin x := by
  have hs : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos])
  have hc : 0 ≤ Real.cos x := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], h1⟩
  nlinarith [Real.sin_sq_add_cos_sq x, Real.sin_le_one x, Real.cos_le_one x,
    mul_nonneg hs (sub_nonneg.2 (Real.sin_le_one x)),
    mul_nonneg hc (sub_nonneg.2 (Real.cos_le_one x))]

/-- `wRad 2 = 1/D` on `[0, π]` (`D` as in `aux_pk_den_pos`): `sec` on `[0, π/4]`, `csc` on
`[π/4, π/2)`, `1` from `π/2`. -/
private lemma aux_pk_wRad_two_eq {x : ℝ} (h0 : 0 ≤ x) (hπ : x ≤ π) :
    wRad 2 x = 1 / max (Real.cos x) (max (Real.sin x) (min 1 (1 - Real.cos x))) := by
  rcases lt_or_ge x (π / 2) with hx | hx
  · have hm : min 1 (1 - Real.cos x) ≤ Real.sin x :=
      (min_le_right _ _).trans (aux_pk_one_sub_cos_le_sin h0 hx.le)
    rw [max_eq_left hm]
    rcases le_or_gt x (π / 4) with h4 | h4
    · have hsc : Real.sin x ≤ Real.cos x := by
        rw [← Real.sin_pi_div_two_sub]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
          (by linarith) (by linarith)
      rw [wRad_two_eq_sec h0 h4, max_eq_left hsc]
    · have hcs : Real.cos x ≤ Real.sin x := by
        rw [← Real.sin_pi_div_two_sub]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
          (by linarith) (by linarith)
      rw [wRad_two_eq_csc h4.le hx, max_eq_right hcs]
  · have hc : Real.cos x ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le hx (by linarith)
    rw [wRad_of_half_pi_le hx, min_eq_left (by linarith), max_eq_right (Real.sin_le_one x),
      max_eq_right (by linarith), div_one]

private lemma aux_pk_wKernel_arccos (y : ℝ) :
    wKernel d 2 (Real.arccos y) = (1 / max (Real.cos (Real.arccos y))
      (max (Real.sin (Real.arccos y)) (min 1 (1 - Real.cos (Real.arccos y))))) ^ d := by
  rw [wKernel, aux_pk_wRad_two_eq (Real.arccos_nonneg y) (Real.arccos_le_pi y)]

private lemma aux_pk_continuous_wKernel_arccos :
    Continuous fun y : ℝ => wKernel d 2 (Real.arccos y) := by
  simp_rw [aux_pk_wKernel_arccos]
  refine Continuous.pow (continuous_const.div ?_ fun y => (aux_pk_den_pos _).ne') d
  fun_prop

/-- The integrand of `Ĝ`, jointly continuous in `(m, φ)`. -/
private lemma aux_pk_continuous_integrand :
    Continuous fun p : ℝ × ℝ => wKernel d 2 (Real.arccos (Real.cos p.2 * Real.cos p.1)) *
      (((d : ℝ) - 2) * (Real.cos p.2 * Real.sin p.2 ^ (d - 3))) :=
  (aux_pk_continuous_wKernel_arccos.comp (by fun_prop)).mul
    (aux_pk_continuous_weight.comp continuous_snd)

private lemma aux_pk_wKernel_arccos_mem (y : ℝ) :
    0 ≤ wKernel d 2 (Real.arccos y) ∧ wKernel d 2 (Real.arccos y) ≤ Real.sqrt 2 ^ d := by
  have h1 := one_le_wRad (L := 2) le_rfl (Real.arccos_nonneg y) (Real.arccos_le_pi y)
  have h2 := wRad_le_sqrt_two (L := 2) (Real.arccos_nonneg y)
  exact ⟨pow_nonneg (by linarith) _, pow_le_pow_left₀ (by linarith) h2 _⟩

theorem Ghat_neg (m : ℝ) : Ghat d (-m) = Ghat d m := by
  simp [Ghat, Real.cos_neg]

theorem continuous_Ghat (hd : 3 ≤ d) : Continuous (Ghat d) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun m φ => wKernel d 2 (Real.arccos (Real.cos φ * Real.cos m)) *
      (((d : ℝ) - 2) * (Real.cos φ * Real.sin φ ^ (d - 3))))
    aux_pk_continuous_integrand _ _

theorem Ghat_nonneg (hd : 3 ≤ d) (m : ℝ) : 0 ≤ Ghat d m :=
  intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun φ hφ =>
    mul_nonneg (aux_pk_wKernel_arccos_mem _).1 (aux_pk_weight_nonneg hd hφ.1 hφ.2)

theorem Ghat_le (hd : 3 ≤ d) (m : ℝ) : Ghat d m ≤ Real.sqrt 2 ^ d := by
  have hc : Continuous fun φ => wKernel d 2 (Real.arccos (Real.cos φ * Real.cos m)) *
      (((d : ℝ) - 2) * (Real.cos φ * Real.sin φ ^ (d - 3))) :=
    (aux_pk_continuous_wKernel_arccos.comp (by fun_prop)).mul aux_pk_continuous_weight
  unfold Ghat
  calc _ ≤ ∫ φ in (0 : ℝ)..(π / 2),
        Real.sqrt 2 ^ d * (((d : ℝ) - 2) * (Real.cos φ * Real.sin φ ^ (d - 3))) :=
        intervalIntegral.integral_mono_on (by linarith [Real.pi_pos]) (hc.intervalIntegrable _ _)
          ((continuous_const.mul aux_pk_continuous_weight).intervalIntegrable _ _)
          fun φ hφ => mul_le_mul_of_nonneg_right (aux_pk_wKernel_arccos_mem _).2
            (aux_pk_weight_nonneg hd hφ.1 hφ.2)
    _ = Real.sqrt 2 ^ d := by
        rw [intervalIntegral.integral_const_mul, aux_pk_int_weight hd, mul_one]

/-- `Ĝ = 1` where the nearest code point is at least `90°` away (`cos m ≤ 0`, kernel `1`). -/
theorem Ghat_eq_one (hd : 3 ≤ d) {m : ℝ} (hm : π / 2 ≤ m) (hm' : m ≤ 3 * π / 2) :
    Ghat d m = 1 := by
  have hcm : Real.cos m ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le hm (by linarith)
  unfold Ghat
  rw [← aux_pk_int_weight hd]
  refine intervalIntegral.integral_congr fun φ hφ => ?_
  rw [uIcc_of_le (by linarith [Real.pi_pos])] at hφ
  have hcφ : 0 ≤ Real.cos φ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hφ.1], hφ.2⟩
  have hx : π / 2 ≤ Real.arccos (Real.cos φ * Real.cos m) :=
    Real.pi_div_two_le_arccos.2 (mul_nonpos_of_nonneg_of_nonpos hcφ hcm)
  simp only [wKernel, wRad_of_half_pi_le hx, one_pow, one_mul]

/-- **The Beta integral** (the rank-2 collapse, in the `φ` variable): for `0 ≤ u < 1`,
`(d − 2) ∫_0^{π/2} (1 − u cos²φ)^{−d/2} cos φ sin^{d−3}φ dφ = 1/(1 − u)`. -/
theorem beta_integral (hd : 3 ≤ d) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    ((d : ℝ) - 2) * ∫ φ in (0 : ℝ)..(π / 2),
      (1 - u * Real.cos φ ^ 2) ^ (-(d : ℝ) / 2) * (Real.cos φ * Real.sin φ ^ (d - 3)) =
      1 / (1 - u) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 3 := ⟨d - 3, by omega⟩
  rw [show n + 3 - 3 = n by omega]
  push_cast
  have hB : ∀ φ : ℝ, 0 < 1 - u * Real.cos φ ^ 2 := fun φ => by
    nlinarith [mul_le_mul_of_nonneg_left (Real.cos_sq_le_one φ) hu0]
  have hN : (n : ℝ) + 1 ≠ 0 := by positivity
  have hu : 1 - u ≠ 0 := by linarith
  have hderiv : ∀ φ ∈ uIcc (0 : ℝ) (π / 2), HasDerivAt
      (fun φ => Real.sin φ ^ (n + 1) * (1 - u * Real.cos φ ^ 2) ^ (-(((n : ℝ) + 1) / 2)) /
        (((n : ℝ) + 1) * (1 - u)))
      ((1 - u * Real.cos φ ^ 2) ^ (-((n : ℝ) + 3) / 2) * (Real.cos φ * Real.sin φ ^ n)) φ := by
    intro φ _
    have hBd : HasDerivAt (fun φ => 1 - u * Real.cos φ ^ 2)
        (-(u * ((2 : ℕ) * Real.cos φ ^ (2 - 1) * -Real.sin φ))) φ :=
      (((Real.hasDerivAt_cos φ).pow 2).const_mul u).const_sub 1
    have h := (((Real.hasDerivAt_sin φ).pow (n + 1)).mul
      (hBd.rpow_const (p := -(((n : ℝ) + 1) / 2)) (Or.inl (hB φ).ne'))).div_const
      (((n : ℝ) + 1) * (1 - u))
    convert h using 1
    have hX : (1 - u * Real.cos φ ^ 2) ^ (-(((n : ℝ) + 1) / 2)) =
        (1 - u * Real.cos φ ^ 2) ^ (-(((n : ℝ) + 1) / 2) - 1) * (1 - u * Real.cos φ ^ 2) := by
      rw [← Real.rpow_add_one (hB φ).ne']; congr 1; ring
    have he : -((n : ℝ) + 3) / 2 = -(((n : ℝ) + 1) / 2) - 1 := by ring
    rw [hX, he, eq_div_iff (mul_ne_zero hN hu)]
    set X := (1 - u * Real.cos φ ^ 2) ^ (-(((n : ℝ) + 1) / 2) - 1)
    simp only [Nat.add_sub_cancel, Pi.pow_apply]
    push_cast
    linear_combination ((n : ℝ) + 1) * Real.sin φ ^ n * Real.cos φ * X * u *
      Real.sin_sq_add_cos_sq φ
  have hcont : Continuous fun φ : ℝ =>
      (1 - u * Real.cos φ ^ 2) ^ (-((n : ℝ) + 3) / 2) * (Real.cos φ * Real.sin φ ^ n) :=
    ((by fun_prop : Continuous fun φ : ℝ => 1 - u * Real.cos φ ^ 2).rpow_const
      fun φ => Or.inl (hB φ).ne').mul (by fun_prop)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  simp only [Real.sin_pi_div_two, Real.cos_pi_div_two, Real.sin_zero, one_pow]
  simp
  field_simp
  ring

/-- The kernel on the cap: for `m ∈ [π/4, π/2)`, `φ ∈ [0, π/2]`,
`w_2(arccos(cos φ cos m)) = (1 − cos²m cos²φ)^{−d/2}` (both sides `1` at `φ = π/2`). -/
private lemma aux_pk_wKernel_csc {m φ : ℝ} (hm : π / 4 ≤ m) (hm' : m < π / 2) (hφ0 : 0 ≤ φ)
    (hφ1 : φ ≤ π / 2) :
    wKernel d 2 (Real.arccos (Real.cos φ * Real.cos m)) =
      (1 - Real.cos m ^ 2 * Real.cos φ ^ 2) ^ (-(d : ℝ) / 2) := by
  have hcm : 0 < Real.cos m := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hm'⟩
  have hcφ : 0 ≤ Real.cos φ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hφ1⟩
  rcases hcφ.eq_or_lt with h0 | hpos
  · rw [← h0]
    simp [wKernel, Real.arccos_zero, wRad_of_half_pi_le le_rfl]
  set y := Real.cos φ * Real.cos m with hy
  have hy0 : 0 < y := mul_pos hpos hcm
  have hx1 : Real.arccos y < π / 2 := Real.arccos_lt_pi_div_two.2 hy0
  have hx0 : π / 4 ≤ Real.arccos y := by
    have : Real.arccos (Real.cos m) ≤ Real.arccos y :=
      Real.arccos_le_arccos (mul_le_of_le_one_left hcm.le (Real.cos_le_one φ))
    rw [Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])] at this
    linarith
  have hsx : 0 < Real.sin (Real.arccos y) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  rw [Real.sin_arccos] at hsx
  have ht : 0 < 1 - y ^ 2 := Real.sqrt_pos.1 hsx
  rw [wKernel, wRad_two_eq_csc hx0 hx1, Real.sin_arccos,
    show 1 - Real.cos m ^ 2 * Real.cos φ ^ 2 = 1 - y ^ 2 by rw [hy]; ring]
  calc (1 / √(1 - y ^ 2)) ^ d = (√(1 - y ^ 2) ^ d)⁻¹ := by rw [one_div, inv_pow]
    _ = ((1 - y ^ 2) ^ ((1 / 2 : ℝ) * d))⁻¹ := by
        rw [Real.rpow_mul_natCast ht.le, Real.sqrt_eq_rpow]
    _ = (1 - y ^ 2) ^ (-(d : ℝ) / 2) := by
        rw [← Real.rpow_neg ht.le]; congr 1; ring

/-- **`Ĝ(m) = csc² m` on `[45°, 90°)`**: there `arccos(cos φ cos m) ∈ [m, 90°)
⊂ [45°, 90°)`, so `w_2 = csc^d` (`wRad_two_eq_csc`) and `csc^d(arccos(cos φ cos m)) =
(1 − cos²φ cos²m)^{−d/2}`. -/
theorem Ghat_eq_csc_sq (hd : 3 ≤ d) {m : ℝ} (hm : π / 4 ≤ m) (hm' : m < π / 2) :
    Ghat d m = 1 / Real.sin m ^ 2 := by
  have hsm : 0 < Real.sin m :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hu1 : Real.cos m ^ 2 < 1 := by nlinarith [Real.sin_sq_add_cos_sq m]
  unfold Ghat
  rw [intervalIntegral.integral_congr (g := fun φ => ((d : ℝ) - 2) *
      ((1 - Real.cos m ^ 2 * Real.cos φ ^ 2) ^ (-(d : ℝ) / 2) *
        (Real.cos φ * Real.sin φ ^ (d - 3)))) ?_,
    intervalIntegral.integral_const_mul, beta_integral hd (sq_nonneg _) hu1, Real.sin_sq]
  intro φ hφ
  rw [uIcc_of_le (by linarith [Real.pi_pos])] at hφ
  simp only
  rw [aux_pk_wKernel_csc hm hm' hφ.1 hφ.2]
  ring

/-- The projection formula on a plane with orthonormal frame `e₁, e₂`, with the circle
parametrised (`integral_starProjection` + `integral_circle` + `projConst_two`). -/
theorem integral_starProjection_plane2 (hd : 3 ≤ d) {e₁ e₂ : E d} (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1)
    (h₁₂ : ⟪e₁, e₂⟫ = 0) {F : E d → ℝ} (hF : Measurable F) {M : ℝ} (hM : ∀ x, |F x| ≤ M) :
    ∫ u, F ((plane2 e₁ e₂).starProjection (u : E d)) ∂(omega d) =
      (∫ θ in (-π)..π, ∫ φ in (0 : ℝ)..(π / 2),
        F (Real.cos φ • (Real.cos θ • e₁ + Real.sin θ • e₂)) *
          (((d : ℝ) - 2) * (Real.cos φ * Real.sin φ ^ (d - 3)))) / (2 * π) := by
  have hfr := finrank_plane2 h₁ h₂ h₁₂
  have hP := integral_starProjection (plane2 e₁ e₂) (by rw [hfr]; norm_num) (by rw [hfr]; omega)
    hF hM
  rw [hfr] at hP
  rw [hP]
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hw : ∀ φ : ℝ, |Real.cos φ ^ (2 - 1) * Real.sin φ ^ (d - 2 - 1)| ≤ 1 := fun φ => by
    rw [abs_mul, abs_pow, abs_pow]
    exact (mul_le_mul (pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _))
      (pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _)) (pow_nonneg (abs_nonneg _) _)
      zero_le_one).trans (by norm_num)
  have hH : Measurable fun p : sphere (0 : plane2 e₁ e₂) 1 × ℝ =>
      F (Real.cos p.2 • ((p.1 : plane2 e₁ e₂) : E d)) *
        (Real.cos p.2 ^ (2 - 1) * Real.sin p.2 ^ (d - 2 - 1)) := by
    refine (hF.comp ?_).mul
      (((Real.continuous_cos.pow _).mul (Real.continuous_sin.pow _)).measurable.comp
        measurable_snd)
    exact (Real.continuous_cos.measurable.comp measurable_snd).smul
      ((measurable_subtype_coe.comp measurable_subtype_coe).comp measurable_fst)
  have hg : Measurable fun v : sphere (0 : plane2 e₁ e₂) 1 =>
      (∫ φ in (0 : ℝ)..(π / 2), F (Real.cos φ • ((v : plane2 e₁ e₂) : E d)) *
        (Real.cos φ ^ (2 - 1) * Real.sin φ ^ (d - 2 - 1))) / projConst 2 d := by
    simp_rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : (0 : ℝ) ≤ π / 2)]
    refine Measurable.div_const ?_ _
    exact (MeasureTheory.StronglyMeasurable.integral_prod_right' (E := ℝ)
      (ν := volume.restrict (Ioc (0 : ℝ) (π / 2))) hH.stronglyMeasurable).measurable
  have hgM : ∀ v : sphere (0 : plane2 e₁ e₂) 1,
      |(∫ φ in (0 : ℝ)..(π / 2), F (Real.cos φ • ((v : plane2 e₁ e₂) : E d)) *
        (Real.cos φ ^ (2 - 1) * Real.sin φ ^ (d - 2 - 1))) / projConst 2 d| ≤
        M * |π / 2 - 0| / projConst 2 d := by
    intro v
    rw [abs_div, abs_of_pos (projConst_pos 2 d)]
    refine div_le_div_of_nonneg_right ?_ (projConst_pos 2 d).le
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun φ _ => ?_
    rw [Real.norm_eq_abs, abs_mul]
    simpa using mul_le_mul (hM _) (hw φ) (abs_nonneg _) hM0
  rw [integral_circle h₁ h₂ h₁₂ hg hgM]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ => ?_
  simp only [coe_circlePt]
  rw [projConst_two hd, div_div_eq_mul_div, div_one, ← intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_congr fun φ _ => ?_
  simp only [show d - 2 - 1 = d - 3 by omega, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
  ring

/-- `α_E(u) = arccos(max_{η ∈ E} ⟨u, η⟩)` for a nonempty code of unit vectors and unit `u`. -/
theorem alphaE_eq_arccos_maxCos {Ecode : Finset (E d)} (hE : ∀ η ∈ Ecode, ‖η‖ = 1)
    (hne : Ecode.Nonempty) {u : E d} (hu : ‖u‖ = 1) :
    alphaE Ecode u = Real.arccos (maxCos Ecode u) := by
  unfold alphaE maxCos
  simp only [hne, ↓reduceDIte]
  have hang : ∀ η ∈ Ecode, angle u η = Real.arccos ⟪u, η⟫ := by
    intro η hη
    rw [InnerProductGeometry.angle, hu, hE η hη, mul_one, div_one]
  obtain ⟨η₀, hη₀, heq⟩ := Finset.exists_mem_eq_sup' hne (fun η => ⟪u, η⟫)
  apply le_antisymm
  · calc Ecode.inf' hne (fun η => angle u η) ≤ angle u η₀ := Finset.inf'_le _ hη₀
      _ = Real.arccos (Ecode.sup' hne (fun η => ⟪u, η⟫)) := by rw [hang η₀ hη₀, heq]
  · exact Finset.le_inf' _ _ fun η hη => by
      rw [hang η hη]
      exact Real.arccos_le_arccos (Finset.le_sup' (fun η => ⟪u, η⟫) hη)

/-- The END identity in integral form: `∫ w_2(∠(u, η)) dω = 1/K_d + 1/2` (`Mnear_singleton_two`). -/
theorem integral_wKernel_singleton (hd : 3 ≤ d) {η : E d} (hη : ‖η‖ = 1) :
    ∫ u, wKernel d 2 (alphaE {η} (u : E d)) ∂(omega d) = 1 / K d + 1 / 2 := by
  have h := Mnear_singleton_two (by omega) hη
  unfold Mnear at h
  rw [thetaCode_singleton_eq_half (by omega) hη] at h
  have hK := K_pos d
  field_simp
  linarith

/-- **The anchor** `J(90°) = ∫_0^{π/2} Ĝ = π/K_d`: the singleton `{η}` in the plane
spanned by `η` and a unit `e₂ ⊥ η` has `m(θ) = |θ|`, so `∫ w_2(∠(u, η)) dω = (1/2π) ∫_{−π}^{π}
Ĝ(|θ|) dθ = (1/π)(J + π/2)`; compare with `integral_wKernel_singleton`. -/
theorem integral_Ghat_half_pi (hd : 3 ≤ d) : ∫ m in (0 : ℝ)..(π / 2), Ghat d m = π / K d := by
  set η : E d := EuclideanSpace.single ⟨0, by omega⟩ 1 with hηdef
  set e₂ : E d := EuclideanSpace.single ⟨1, by omega⟩ 1 with he₂def
  have hη : ‖η‖ = 1 := by simp [η]
  have he₂ : ‖e₂‖ = 1 := by simp [e₂]
  have hηe : ⟪η, e₂⟫ = 0 := by
    simp [η, e₂, EuclideanSpace.inner_single_left]
  set F : E d → ℝ := fun x => wKernel d 2 (Real.arccos ⟪x, η⟫) with hFdef
  have hFm : Measurable F :=
    ((measurable_wRad 2).comp
      (Real.continuous_arccos.comp (continuous_id.inner continuous_const)).measurable).pow_const d
  have hFM : ∀ x, |F x| ≤ Real.sqrt 2 ^ d := fun x => by
    rw [abs_of_nonneg (aux_pk_wKernel_arccos_mem _).1]; exact (aux_pk_wKernel_arccos_mem _).2
  have hS := integral_wKernel_singleton hd hη
  have hmem : η ∈ plane2 η e₂ := Submodule.subset_span (by simp)
  have hL : ∫ u, wKernel d 2 (alphaE {η} (u : E d)) ∂(omega d) =
      ∫ u, F ((plane2 η e₂).starProjection (u : E d)) ∂(omega d) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    simp only [F, inner_starProjection_left _ hmem]
    rw [alphaE_eq_arccos_maxCos (by simpa using hη) (Finset.singleton_nonempty η)
      (mem_sphere_zero_iff_norm.1 u.2)]
    simp [maxCos]
  rw [hL, integral_starProjection_plane2 hd hη he₂ hηe hFm hFM] at hS
  have hin : ∀ θ : ℝ, (∫ φ in (0 : ℝ)..(π / 2),
      F (Real.cos φ • (Real.cos θ • η + Real.sin θ • e₂)) *
        (((d : ℝ) - 2) * (Real.cos φ * Real.sin φ ^ (d - 3)))) = Ghat d θ := by
    intro θ
    unfold Ghat
    refine intervalIntegral.integral_congr fun φ _ => ?_
    simp only [F, real_inner_smul_left, inner_add_left, real_inner_self_eq_norm_sq, hη,
      real_inner_comm η e₂, hηe]
    ring_nf
  simp_rw [hin] at hS
  have hcont := continuous_Ghat hd
  have h1 : ∫ θ in (-π)..0, Ghat d θ = ∫ θ in (0 : ℝ)..π, Ghat d θ := by
    have := intervalIntegral.integral_comp_neg (a := 0) (b := π) (fun x => Ghat d x)
    simp only [neg_zero, Ghat_neg] at this
    exact this.symm
  have h2 : ∫ θ in (0 : ℝ)..π, Ghat d θ = (∫ θ in (0 : ℝ)..(π / 2), Ghat d θ) + π / 2 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := π / 2)
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
    congr 1
    rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) ?_]
    · simp; ring
    intro θ hθ
    rw [uIcc_of_le (by linarith [Real.pi_pos])] at hθ
    exact Ghat_eq_one hd hθ.1 (by linarith [hθ.2, Real.pi_pos])
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
    (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _), h1, h2] at hS
  have hK := K_pos d
  have hpi := Real.pi_pos
  set J := ∫ θ in (0 : ℝ)..(π / 2), Ghat d θ
  field_simp at hS
  rw [eq_div_iff hK.ne']
  linear_combination hS / 4

end Sausage
