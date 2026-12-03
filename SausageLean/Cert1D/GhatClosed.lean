module

public import SausageLean.PairKernel
public import SausageLean.Cert.Psi1Pieces

@[expose] public section

/-!
# `Ĝ(m)` below `45°`: the closed form the certificate evaluates

The `[0°, 45°)` branch of the rank-2 kernel.

`Ĝ(m) = ∫_0^{π/2} w_2(arccos(cos φ cos m))^d · (d − 2) cos φ sin^{d−3} φ dφ` (`PairKernel.lean`).
For `0 < m ≤ π/4` the angle `x = arccos(cos φ cos m)` runs from `m` (at `φ = 0`) to `π/2`, and
the kernel radius `w_2(x) = hRad x` is `sec x` for `x ≤ π/4`, `csc x` for `x ≥ π/4`
(`Cert/Psi1Pieces.lean`: `hRad_eq_inv_cos`, `hRad_eq_inv_sin`; `wKernel d 2 x = wRad 2 x ^ d`
and `hRad = wRad 2`). The switch is at `φ* = arccos(1/(√2 cos m)) ∈ [0, π/2)` (`cos m ≥ 1/√2`),
where `cos φ* cos m = 1/√2`; so with `u = cos² m`:

* on `[0, φ*]`: `cos φ cos m ≥ 1/√2`, `x ≤ π/4`, `w^d = (cos φ cos m)^{−d}`
  (`Real.cos_arccos`), and `(d − 2) ∫_0^{φ*} (cos φ cos m)^{−d} cos φ sin^{d−3} φ dφ
  = cos^{−d} m · [tan^{d−2} φ]_0^{φ*}` (antiderivative `tan^{d−2}`, `d = n + 3`:
  `(tan^{n+1})′ = (n+1) sin^n φ / cos^{n+2} φ`);
* on `[φ*, π/2]`: `x ≥ π/4`, `w^d = (1 − u cos² φ)^{−d/2}` (`Real.sin_arccos`; as
  `PairKernel.lean`'s private `aux_pk_wKernel_csc`, copied), and the Beta antiderivative of
  `beta_integral`, `sin^{d−2} φ (1 − u cos² φ)^{−(d−2)/2} / ((d − 2)(1 − u))`, gives
  `(d − 2) ∫_{φ*}^{π/2} = [1 − sin^{d−2} φ* (1 − u cos² φ*)^{−(d−2)/2}] / (1 − u)`
  with `1 − u cos² φ* = 1/2`, `1 − u = sin² m`.

Then `tan² φ* = 1/cos² φ* − 1 = 2 cos² m − 1 = cos 2m`, so `tan φ* = √(cos 2m)`, and
`sin φ* · (1/2)^{−1/2} = √2 sin φ* = √(2 − 1/cos² m) = √(cos 2m) / cos m`. Hence

`Ĝ(m) = √(cos 2m)^{d−2} / cos^d m + (1 − (√(cos 2m) / cos m)^{d−2}) / sin² m = GhatCF d m`.

At `m = π/4`: `φ* = 0`, the first piece is empty and `GhatCF = 0 + 1/sin²(π/4) = 2 = csc²(π/4)`,
consistent with `Ghat_eq_csc_sq`; the statement includes this endpoint.

`one_le_Ghat`: `w_2 ≥ 1` on `[0, π]` (`one_le_wRad`, `arccos ∈ [0, π]`) and the weight
`(d − 2) cos φ sin^{d−3} φ` has mass `1` on `[0, π/2]` (`PairKernel.lean`'s private
`aux_pk_int_weight`: `∫_0^{π/2} cos φ sin^n φ = 1/(n+1)`; copy).
-/

open MeasureTheory Set
open scoped Real

noncomputable section

namespace Sausage.Cert1D

open Sausage

variable {d : ℕ}

/-! ### Helpers copied from `PairKernel.lean` (private there) -/

private lemma aux_gc_int_cos_sin_pow (n : ℕ) :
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

private lemma aux_gc_int_weight (hd : 3 ≤ d) :
    ∫ φ in (0 : ℝ)..(π / 2), ((d : ℝ) - 2) * (Real.cos φ * Real.sin φ ^ (d - 3)) = 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 3 := ⟨d - 3, by omega⟩
  rw [intervalIntegral.integral_const_mul, show n + 3 - 3 = n by omega, aux_gc_int_cos_sin_pow]
  have : (n : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp
  ring

private lemma aux_gc_weight_nonneg {φ : ℝ} (hd : 3 ≤ d) (h0 : 0 ≤ φ) (h1 : φ ≤ π / 2) :
    0 ≤ ((d : ℝ) - 2) * (Real.cos φ * Real.sin φ ^ (d - 3)) := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  refine mul_nonneg (by linarith) (mul_nonneg ?_ (pow_nonneg ?_ _))
  · exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], h1⟩
  · exact Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos])

private lemma aux_gc_continuous_weight :
    Continuous fun φ : ℝ => ((d : ℝ) - 2) * (Real.cos φ * Real.sin φ ^ (d - 3)) := by
  fun_prop

private lemma aux_gc_den_pos (x : ℝ) :
    0 < max (Real.cos x) (max (Real.sin x) (min 1 (1 - Real.cos x))) := by
  rcases le_or_gt (Real.cos x) 0 with h | h
  · exact lt_max_of_lt_right (lt_max_of_lt_right (lt_min one_pos (by linarith)))
  · exact lt_max_of_lt_left h

private lemma aux_gc_one_sub_cos_le_sin {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ π / 2) :
    1 - Real.cos x ≤ Real.sin x := by
  have hs : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos])
  have hc : 0 ≤ Real.cos x := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], h1⟩
  nlinarith [Real.sin_sq_add_cos_sq x, Real.sin_le_one x, Real.cos_le_one x,
    mul_nonneg hs (sub_nonneg.2 (Real.sin_le_one x)),
    mul_nonneg hc (sub_nonneg.2 (Real.cos_le_one x))]

private lemma aux_gc_wRad_two_eq {x : ℝ} (h0 : 0 ≤ x) (hπ : x ≤ π) :
    wRad 2 x = 1 / max (Real.cos x) (max (Real.sin x) (min 1 (1 - Real.cos x))) := by
  rcases lt_or_ge x (π / 2) with hx | hx
  · have hm : min 1 (1 - Real.cos x) ≤ Real.sin x :=
      (min_le_right _ _).trans (aux_gc_one_sub_cos_le_sin h0 hx.le)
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

private lemma aux_gc_wKernel_arccos (y : ℝ) :
    wKernel d 2 (Real.arccos y) = (1 / max (Real.cos (Real.arccos y))
      (max (Real.sin (Real.arccos y)) (min 1 (1 - Real.cos (Real.arccos y))))) ^ d := by
  rw [wKernel, aux_gc_wRad_two_eq (Real.arccos_nonneg y) (Real.arccos_le_pi y)]

private lemma aux_gc_continuous_wKernel_arccos :
    Continuous fun y : ℝ => wKernel d 2 (Real.arccos y) := by
  simp_rw [aux_gc_wKernel_arccos]
  refine Continuous.pow (continuous_const.div ?_ fun y => (aux_gc_den_pos _).ne') d
  fun_prop

/-- The integrand of `Ĝ` at fixed `m`, continuous in `φ`. -/
private lemma aux_gc_continuous_integrand (m : ℝ) :
    Continuous fun φ : ℝ => wKernel d 2 (Real.arccos (Real.cos φ * Real.cos m)) *
      (((d : ℝ) - 2) * (Real.cos φ * Real.sin φ ^ (d - 3))) :=
  (aux_gc_continuous_wKernel_arccos.comp (by fun_prop)).mul aux_gc_continuous_weight


/-! ### The kernel on the two sides of the switch `cos φ cos m = 1/√2` -/

/-- Where `√2/2 ≤ y ≤ 1`, the angle `arccos y` is at most `π/4` and `w_2 = sec`, so
`wKernel d 2 (arccos y) = (1/y)^d`. -/
private lemma aux_gc_wKernel_sec {y : ℝ} (hy : √2 / 2 ≤ y) (hy1 : y ≤ 1) :
    wKernel d 2 (Real.arccos y) = (1 / y) ^ d := by
  have hy0 : 0 < y := lt_of_lt_of_le (by positivity) hy
  have hx : Real.arccos y ≤ π / 4 := by
    have := Real.arccos_le_arccos (Real.cos_pi_div_four ▸ hy)
    rwa [Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])] at this
  rw [wKernel, wRad_two_eq_sec (Real.arccos_nonneg y) hx,
    Real.cos_arccos (by linarith) hy1]

/-- Where `0 ≤ y ≤ √2/2`, the angle `arccos y` is in `[π/4, π/2]` and `w_2 = csc`, so
`wKernel d 2 (arccos y) = (1 − y²)^{−d/2}` (both sides `1` at `y = 0`). -/
private lemma aux_gc_wKernel_csc {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ √2 / 2) :
    wKernel d 2 (Real.arccos y) = (1 - y ^ 2) ^ (-(d : ℝ) / 2) := by
  rcases hy0.eq_or_lt with h0 | hpos
  · rw [← h0]
    simp [wKernel, Real.arccos_zero, wRad_of_half_pi_le le_rfl]
  have hx1 : Real.arccos y < π / 2 := Real.arccos_lt_pi_div_two.2 hpos
  have hx0 : π / 4 ≤ Real.arccos y := by
    have := Real.arccos_le_arccos (Real.cos_pi_div_four ▸ hy)
    rwa [Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])] at this
  have hsx : 0 < Real.sin (Real.arccos y) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  rw [Real.sin_arccos] at hsx
  have ht : 0 < 1 - y ^ 2 := Real.sqrt_pos.1 hsx
  rw [wKernel, wRad_two_eq_csc hx0 hx1, Real.sin_arccos]
  calc (1 / √(1 - y ^ 2)) ^ d = (√(1 - y ^ 2) ^ d)⁻¹ := by rw [one_div, inv_pow]
    _ = ((1 - y ^ 2) ^ ((1 / 2 : ℝ) * d))⁻¹ := by
        rw [Real.rpow_mul_natCast ht.le, Real.sqrt_eq_rpow]
    _ = (1 - y ^ 2) ^ (-(d : ℝ) / 2) := by
        rw [← Real.rpow_neg ht.le]; congr 1; ring

/-- `(1/2)^{−(n+1)/2} = √2^{n+1}`. -/
private lemma aux_gc_half_rpow (n : ℕ) :
    (1 / 2 : ℝ) ^ (-(((n : ℝ) + 1) / 2)) = Real.sqrt 2 ^ (n + 1) := by
  rw [Real.rpow_neg (by norm_num), one_div, Real.inv_rpow (by norm_num), inv_inv,
    Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (by norm_num)]
  congr 1
  push_cast
  ring

/-- The closed form of `Ĝ` on `(0, π/4]`. -/
def GhatCF (d : ℕ) (m : ℝ) : ℝ :=
  Real.sqrt (Real.cos (2 * m)) ^ (d - 2) / Real.cos m ^ d +
    (1 - (Real.sqrt (Real.cos (2 * m)) / Real.cos m) ^ (d - 2)) / Real.sin m ^ 2

/-- **`Ĝ(m) = GhatCF d m` on `(0, π/4]`**, `d ≥ 3`. -/
theorem Ghat_eq_cf (hd : 3 ≤ d) {m : ℝ} (h0 : 0 < m) (h1 : m ≤ π / 4) :
    Ghat d m = GhatCF d m := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 3 := ⟨d - 3, by omega⟩
  have hcont := aux_gc_continuous_integrand (d := n + 3) m
  unfold Ghat GhatCF
  have hpi := Real.pi_pos
  set c := Real.cos m with hcdef
  set s := Real.sin m with hsdef
  set q := Real.sqrt (Real.cos (2 * m)) with hqdef
  have hc : 0 < c := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hs : 0 < s := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have hsc : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq m
  have hc4 : √2 / 2 ≤ c := by
    rw [← Real.cos_pi_div_four]
    exact Real.cos_le_cos_of_nonneg_of_le_pi h0.le (by linarith) h1
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2p : 0 < Real.sqrt 2 := by positivity
  have hc2m : Real.cos (2 * m) = 2 * c ^ 2 - 1 := Real.cos_two_mul m
  have hc2m0 : 0 ≤ 2 * c ^ 2 - 1 := by nlinarith
  have hq2 : q ^ 2 = 2 * c ^ 2 - 1 := by rw [hqdef, hc2m, Real.sq_sqrt hc2m0]
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  -- the switch angle `φ*`
  set a := 1 / (Real.sqrt 2 * c) with hadef
  have ha0 : 0 < a := by positivity
  have hac : a * c = √2 / 2 := by
    rw [hadef]; field_simp; nlinarith [hs2]
  have ha1 : a ≤ 1 := by
    rw [hadef, div_le_one (by positivity)]; nlinarith [hs2]
  set φs := Real.arccos a with hφsdef
  have hφs0 : 0 ≤ φs := Real.arccos_nonneg a
  have hφs1 : φs < π / 2 := Real.arccos_lt_pi_div_two.2 ha0
  have hcφs : Real.cos φs = a := Real.cos_arccos (by linarith) ha1
  have hsφs : Real.sin φs * Real.sqrt 2 = q / c := by
    have h1a : 0 ≤ 1 - a ^ 2 := by nlinarith
    rw [hφsdef, Real.sin_arccos, ← Real.sqrt_mul h1a,
      Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    have ha2 : a ^ 2 * (2 * c ^ 2) = 1 := by
      rw [show a ^ 2 * (2 * c ^ 2) = (a * c) ^ 2 * 2 by ring, hac, div_pow, hs2]; norm_num
    field_simp
    nlinarith [hq2, ha2]
  have htφs : Real.sin φs / Real.cos φs = q := by
    rw [hcφs, hadef, div_div_eq_mul_div, div_one, ← mul_assoc, hsφs, div_mul_cancel₀ _ hc.ne']
  -- split at `φ*`
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := φs)
    (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
  have hd1 : ∀ x ∈ uIcc 0 φs, HasDerivAt
      (fun φ => (Real.sin φ / Real.cos φ) ^ (n + 1) / c ^ (n + 3))
      (wKernel (n + 3) 2 (Real.arccos (Real.cos x * c)) *
        ((((n + 3 : ℕ) : ℝ) - 2) * (Real.cos x * Real.sin x ^ (n + 3 - 3)))) x := by
    intro x hx
    rw [uIcc_of_le hφs0] at hx
    have hcx : a ≤ Real.cos x :=
      hcφs ▸ Real.cos_le_cos_of_nonneg_of_le_pi hx.1 (by linarith) hx.2
    have hcx0 : 0 < Real.cos x := ha0.trans_le hcx
    have hy : √2 / 2 ≤ Real.cos x * c := hac ▸ mul_le_mul_of_nonneg_right hcx hc.le
    have hy1 : Real.cos x * c ≤ 1 :=
      by nlinarith [Real.cos_le_one x, Real.cos_le_one m]
    rw [aux_gc_wKernel_sec hy hy1]
    have h := (((Real.hasDerivAt_sin x).div (Real.hasDerivAt_cos x) hcx0.ne').pow
      (n + 1)).div_const (c ^ (n + 3))
    convert h using 1
    simp only [Nat.add_sub_cancel, show n + 3 - 3 = n by omega]
    push_cast
    simp only [Pi.div_apply]
    rw [show Real.cos x * Real.cos x - Real.sin x * -Real.sin x = 1 by
      linear_combination Real.sin_sq_add_cos_sq x]
    linear_combination ((n : ℝ) + 1) * Real.sin x ^ n * (Real.cos x)⁻¹ ^ (n + 2) *
      c⁻¹ ^ (n + 3) * inv_mul_cancel₀ hcx0.ne'
  have hd2 : ∀ x ∈ uIcc φs (π / 2), HasDerivAt
      (fun φ => Real.sin φ ^ (n + 1) * (1 - c ^ 2 * Real.cos φ ^ 2) ^ (-(((n : ℝ) + 1) / 2)) /
        (1 - c ^ 2))
      (wKernel (n + 3) 2 (Real.arccos (Real.cos x * c)) *
        ((((n + 3 : ℕ) : ℝ) - 2) * (Real.cos x * Real.sin x ^ (n + 3 - 3)))) x := by
    intro x hx
    rw [uIcc_of_le hφs1.le] at hx
    have hcx : Real.cos x ≤ a :=
      hcφs ▸ Real.cos_le_cos_of_nonneg_of_le_pi hφs0 (by linarith [hx.2]) hx.1
    have hcx0 : 0 ≤ Real.cos x := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hx.1], hx.2⟩
    have hy : Real.cos x * c ≤ √2 / 2 := hac ▸ mul_le_mul_of_nonneg_right hcx hc.le
    have hu1 : c ^ 2 < 1 := by nlinarith
    have hB : ∀ φ : ℝ, 0 < 1 - c ^ 2 * Real.cos φ ^ 2 := fun φ => by
      nlinarith [mul_le_mul_of_nonneg_left (Real.cos_sq_le_one φ) (sq_nonneg c)]
    have hN : (n : ℝ) + 1 ≠ 0 := by positivity
    have hu : 1 - c ^ 2 ≠ 0 := by linarith
    rw [aux_gc_wKernel_csc (mul_nonneg hcx0 hc.le) hy,
      show (Real.cos x * c) ^ 2 = c ^ 2 * Real.cos x ^ 2 by ring]
    have hBd : HasDerivAt (fun φ => 1 - c ^ 2 * Real.cos φ ^ 2)
        (-(c ^ 2 * ((2 : ℕ) * Real.cos x ^ (2 - 1) * -Real.sin x))) x :=
      (((Real.hasDerivAt_cos x).pow 2).const_mul (c ^ 2)).const_sub 1
    have h := (((Real.hasDerivAt_sin x).pow (n + 1)).mul
      (hBd.rpow_const (p := -(((n : ℝ) + 1) / 2)) (Or.inl (hB x).ne'))).div_const (1 - c ^ 2)
    convert h using 1
    have hX : (1 - c ^ 2 * Real.cos x ^ 2) ^ (-(((n : ℝ) + 1) / 2)) =
        (1 - c ^ 2 * Real.cos x ^ 2) ^ (-(((n : ℝ) + 1) / 2) - 1) *
          (1 - c ^ 2 * Real.cos x ^ 2) := by
      rw [← Real.rpow_add_one (hB x).ne']; congr 1; ring
    have he : -(((n + 3 : ℕ) : ℝ)) / 2 = -(((n : ℝ) + 1) / 2) - 1 := by push_cast; ring
    rw [hX, he, eq_div_iff hu]
    set X := (1 - c ^ 2 * Real.cos x ^ 2) ^ (-(((n : ℝ) + 1) / 2) - 1)
    simp only [Nat.add_sub_cancel, show n + 3 - 3 = n by omega, Pi.pow_apply]
    push_cast
    linear_combination ((n : ℝ) + 1) * Real.sin x ^ n * Real.cos x * X * c ^ 2 *
      Real.sin_sq_add_cos_sq x
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd1 (hcont.intervalIntegrable _ _),
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd2 (hcont.intervalIntegrable _ _)]
  have hca : 1 - c ^ 2 * a ^ 2 = 1 / 2 := by
    rw [show c ^ 2 * a ^ 2 = (a * c) ^ 2 by ring, hac, div_pow, hs2]; norm_num
  rw [htφs, hcφs, hca, aux_gc_half_rpow]
  simp only [Real.sin_zero, Real.sin_pi_div_two, Real.cos_pi_div_two, zero_div, one_pow, ne_eq,
    Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, zero_pow, sub_zero, one_mul]
  rw [show (1 : ℝ) - c ^ 2 * 0 ^ 2 = 1 by ring, Real.one_rpow, ← mul_pow, hsφs,
    show n + 3 - 2 = n + 1 by omega, show 1 - c ^ 2 = s ^ 2 by linarith]
  ring

/-- `Ĝ ≥ 1` everywhere (`w_2 ≥ 1`, unit weight), `d ≥ 3`. -/
theorem one_le_Ghat (hd : 3 ≤ d) (m : ℝ) : 1 ≤ Ghat d m := by
  unfold Ghat
  calc (1 : ℝ) = ∫ φ in (0 : ℝ)..(π / 2), ((d : ℝ) - 2) * (Real.cos φ * Real.sin φ ^ (d - 3)) :=
        (aux_gc_int_weight hd).symm
    _ ≤ _ := by
        refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
          (aux_gc_continuous_weight.intervalIntegrable _ _)
          ((aux_gc_continuous_integrand m).intervalIntegrable _ _) fun φ hφ => ?_
        have h1 : 1 ≤ wKernel d 2 (Real.arccos (Real.cos φ * Real.cos m)) :=
          one_le_pow₀ (one_le_wRad le_rfl (Real.arccos_nonneg _) (Real.arccos_le_pi _))
        have hw := aux_gc_weight_nonneg hd hφ.1 hφ.2
        nlinarith

end Sausage.Cert1D

#print axioms Sausage.Cert1D.Ghat_eq_cf
#print axioms Sausage.Cert1D.one_le_Ghat

