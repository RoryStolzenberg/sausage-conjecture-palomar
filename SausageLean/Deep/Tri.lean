module

public import SausageLean.Deep.Consts

@[expose] public section

/-!
# (TRI-d): the cone comparison integral is non-negative

`Ñ(A; q, ℓ) := ∫_0^A N_d(q sec x; ℓ) sin^{d−3} x dx ≥ 0` for `A = arccos(q/ρ₃(ℓ))`,
`ℓ ∈ [1, τ_d)`, `q ∈ [ρ₂(ℓ), ρ₃(ℓ))`, at `d = 7` here and `d = 6` in `Deep/Tri6.lean`.

* `tri_hb` (every `d ≥ 3`): the hand bound (HB) `N_d(R) ≥ (R^{d−1}/(d−1))(1 − T_d/(ℓ²(ℓ² + R²)^{(d−2)/2}))`
  (`hand_bound`, NearPart) under the integral, then `u = tan x` (`(q sec x)^{d−1} sin^{d−3} x dx
  = q^{d−1} u^{d−3} du`):
  `Ñ(A) ≥ (q^{d−1}/(d−1)) ∫_0^{tan A} u^{d−3} [1 − T_d ℓ^{−2} (ℓ² + q² + q²u²)^{−(d−2)/2}] du`.
* `tri_seven`: a second (HB)-type step, `u⁴(M² + u²)^{−5/2} ≤ ((M² + U²)/(5M²)) · d/du[u⁵(M² + u²)^{−5/2}]`
  on `[0, U]` (`M² = (ℓ² + q²)/q²`, `M² + U² = 3/(2q²)`), gives
  `Ñ ≥ (q⁶ U⁵/30) [1 − T_7 (3/2)^{−3/2}/(ℓ²(ℓ² + q²))] ≥ 0` ⟸ `ℓ²(ℓ² + q²)(3/2)^{3/2} ≥ 35/16`
  ⟸ `(4/3)(3/2)^{3/2} = √6 ≥ 35/16` (`6 > 1225/256`), using `ℓ ≥ 1`, `q ≥ ρ₂`.

Source: the paper's proof of the near-part bound at `d ∈ {6, 7}` (the integral `Ñ`, the case
`d = 7`).
-/

open scoped Real

noncomputable section

namespace Sausage.Deep

/-! ### Private helpers -/

/-- `t ↦ (m + q² t²)^a` is continuous for `m > 0`. -/
private lemma aux_tri7_continuous_rpow {m : ℝ} (hm : 0 < m) (q a : ℝ) :
    Continuous fun t : ℝ => (m + q ^ 2 * t ^ 2) ^ a :=
  (continuous_const.add (continuous_const.mul (continuous_pow 2))).rpow_const fun t =>
    Or.inl (add_pos_of_pos_of_nonneg hm (mul_nonneg (sq_nonneg q) (sq_nonneg t))).ne'

/-- `R ↦ N_d(R; ℓ)` is continuous (`ℓ > 0`). -/
private lemma aux_tri7_continuous_Nprofile (d : ℕ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    Continuous (Nprofile d ℓ) := by
  have hc : Continuous fun t : ℝ => (1 - T d * (ℓ ^ 2 + t ^ 2) ^ (-(d : ℝ) / 2)) * t ^ (d - 2) := by
    refine (continuous_const.sub (continuous_const.mul ?_)).mul (continuous_pow _)
    exact (continuous_const.add (continuous_pow 2)).rpow_const fun t =>
      Or.inl (add_pos_of_pos_of_nonneg (pow_pos hℓ 2) (sq_nonneg t)).ne'
  exact intervalIntegral.continuous_primitive (fun a b => hc.intervalIntegrable a b) 0

/-- (HB) pointwise: `N_d(R; ℓ) ≥ (R^{d−1}/(d−1)) (1 − (T_d/ℓ²) (ℓ² + R²)^{−(d−2)/2})`. -/
private lemma aux_tri7_Nprofile_ge {d : ℕ} (hd : 3 ≤ d) {ℓ R : ℝ} (hℓ : 0 < ℓ) (hR : 0 ≤ R) :
    R ^ (d - 1) / ((d : ℝ) - 1) * (1 - T d / ℓ ^ 2 * (ℓ ^ 2 + R ^ 2) ^ (-((d : ℝ) - 2) / 2))
      ≤ Nprofile d ℓ R := by
  have hW : 0 < ℓ ^ 2 + R ^ 2 := by positivity
  have hcont : Continuous fun t : ℝ => (ℓ ^ 2 + t ^ 2) ^ (-(d : ℝ) / 2) :=
    (continuous_const.add (continuous_pow 2)).rpow_const fun t =>
      Or.inl (add_pos_of_pos_of_nonneg (pow_pos hℓ 2) (sq_nonneg t)).ne'
  have hsplit : Nprofile d ℓ R = (∫ t in (0 : ℝ)..R, t ^ (d - 2)) -
      T d * ∫ t in (0 : ℝ)..R, t ^ (d - 2) * (ℓ ^ 2 + t ^ 2) ^ (-(d : ℝ) / 2) := by
    unfold Nprofile
    have e : ∀ t : ℝ, (1 - T d * (ℓ ^ 2 + t ^ 2) ^ (-(d : ℝ) / 2)) * t ^ (d - 2) =
        t ^ (d - 2) - T d * (t ^ (d - 2) * (ℓ ^ 2 + t ^ 2) ^ (-(d : ℝ) / 2)) := fun t => by ring
    simp_rw [e]
    have hc1 : Continuous fun t : ℝ => t ^ (d - 2) := continuous_pow _
    have hc2 : Continuous fun t : ℝ =>
        T d * (t ^ (d - 2) * (ℓ ^ 2 + t ^ 2) ^ (-(d : ℝ) / 2)) :=
      continuous_const.mul ((continuous_pow _).mul hcont)
    rw [intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul]
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hpow : ∫ t in (0 : ℝ)..R, t ^ (d - 2) = R ^ (d - 1) / ((d : ℝ) - 1) := by
    rw [integral_pow, zero_pow (by omega), sub_zero, show d - 2 + 1 = d - 1 by omega]
    congr 1; rw [Nat.cast_sub (by omega : 2 ≤ d)]; push_cast; ring
  have hHB := hand_bound hd hℓ hR
  have hP : 0 < (ℓ ^ 2 + R ^ 2) ^ (((d : ℝ) - 2) / 2) := Real.rpow_pos_of_pos hW _
  have hneg : (ℓ ^ 2 + R ^ 2) ^ (-((d : ℝ) - 2) / 2) =
      ((ℓ ^ 2 + R ^ 2) ^ (((d : ℝ) - 2) / 2))⁻¹ := by
    rw [neg_div, Real.rpow_neg hW.le]
  set P := (ℓ ^ 2 + R ^ 2) ^ (((d : ℝ) - 2) / 2)
  rw [hsplit, hpow, hneg]
  have := mul_le_mul_of_nonneg_left hHB (T_pos d).le
  have e2 : R ^ (d - 1) / ((d : ℝ) - 1) * (1 - T d / ℓ ^ 2 * P⁻¹) =
      R ^ (d - 1) / ((d : ℝ) - 1) - T d * (R ^ (d - 1) / (((d : ℝ) - 1) * ℓ ^ 2 * P)) := by
    field_simp
  rw [e2]
  linarith

/-- `φ(u) = u⁵ (m + q²u²)^{−5/2}` has derivative `5 m u⁴ (m + q²u²)^{−7/2}`. -/
private lemma aux_tri7_hasDerivAt_phi {m q : ℝ} (hm : 0 < m) (u : ℝ) :
    HasDerivAt (fun u : ℝ => u ^ 5 * (m + q ^ 2 * u ^ 2) ^ (-(5 : ℝ) / 2))
      (5 * m * (u ^ 4 * (m + q ^ 2 * u ^ 2) ^ (-(7 : ℝ) / 2))) u := by
  have hw : 0 < m + q ^ 2 * u ^ 2 := add_pos_of_pos_of_nonneg hm (by positivity)
  have h1 := hasDerivAt_pow 5 u
  have h2 : HasDerivAt (fun u : ℝ => m + q ^ 2 * u ^ 2) (q ^ 2 * (((2 : ℕ) : ℝ) * u ^ (2 - 1))) u :=
    ((hasDerivAt_pow 2 u).const_mul (q ^ 2)).const_add m
  have h3 := h2.rpow_const (p := -(5 : ℝ) / 2) (Or.inl hw.ne')
  convert h1.mul h3 using 1
  have hA : (m + q ^ 2 * u ^ 2) ^ (-(5 : ℝ) / 2) =
      (m + q ^ 2 * u ^ 2) ^ (-(7 : ℝ) / 2) * (m + q ^ 2 * u ^ 2) := by
    rw [show -(5 : ℝ) / 2 = -(7 : ℝ) / 2 + 1 by ring, Real.rpow_add hw, Real.rpow_one]
  have hB : (m + q ^ 2 * u ^ 2) ^ (-(5 : ℝ) / 2 - 1) = (m + q ^ 2 * u ^ 2) ^ (-(7 : ℝ) / 2) := by
    congr 1; ring
  rw [hA, hB]
  push_cast
  ring

/-- The second (HB)-type step:
`∫_0^U u⁴ (m + q²u²)^{−5/2} du ≤ ((m + q²U²)/(5m)) U⁵ (m + q²U²)^{−5/2}`. -/
private lemma aux_tri7_hb2 {m q U : ℝ} (hm : 0 < m) (hU : 0 ≤ U) :
    ∫ u in (0 : ℝ)..U, u ^ 4 * (m + q ^ 2 * u ^ 2) ^ (-(5 : ℝ) / 2) ≤
      (m + q ^ 2 * U ^ 2) / (5 * m) * (U ^ 5 * (m + q ^ 2 * U ^ 2) ^ (-(5 : ℝ) / 2)) := by
  have hψc : Continuous fun u : ℝ => 5 * m * (u ^ 4 * (m + q ^ 2 * u ^ 2) ^ (-(7 : ℝ) / 2)) :=
    continuous_const.mul ((continuous_pow _).mul (aux_tri7_continuous_rpow hm q _))
  have hfc : Continuous fun u : ℝ => u ^ 4 * (m + q ^ 2 * u ^ 2) ^ (-(5 : ℝ) / 2) :=
    (continuous_pow _).mul (aux_tri7_continuous_rpow hm q _)
  set K := (m + q ^ 2 * U ^ 2) / (5 * m) with hKdef
  calc ∫ u in (0 : ℝ)..U, u ^ 4 * (m + q ^ 2 * u ^ 2) ^ (-(5 : ℝ) / 2)
      ≤ ∫ u in (0 : ℝ)..U, K * (5 * m * (u ^ 4 * (m + q ^ 2 * u ^ 2) ^ (-(7 : ℝ) / 2))) := by
        refine intervalIntegral.integral_mono_on hU (hfc.intervalIntegrable _ _)
          ((continuous_const.mul hψc).intervalIntegrable _ _) fun u hu => ?_
        have hw : 0 < m + q ^ 2 * u ^ 2 := add_pos_of_pos_of_nonneg hm (by positivity)
        have hA : (m + q ^ 2 * u ^ 2) ^ (-(5 : ℝ) / 2) =
            (m + q ^ 2 * u ^ 2) ^ (-(7 : ℝ) / 2) * (m + q ^ 2 * u ^ 2) := by
          rw [show -(5 : ℝ) / 2 = -(7 : ℝ) / 2 + 1 by ring, Real.rpow_add hw, Real.rpow_one]
        have hle : m + q ^ 2 * u ^ 2 ≤ m + q ^ 2 * U ^ 2 := by
          have : u ^ 2 ≤ U ^ 2 := pow_le_pow_left₀ hu.1 hu.2 2
          nlinarith [sq_nonneg q]
        have hE : 0 ≤ u ^ 4 * (m + q ^ 2 * u ^ 2) ^ (-(7 : ℝ) / 2) := by
          have := Real.rpow_nonneg hw.le (-(7 : ℝ) / 2)
          positivity
        have hK : K * (5 * m * (u ^ 4 * (m + q ^ 2 * u ^ 2) ^ (-(7 : ℝ) / 2))) =
            u ^ 4 * (m + q ^ 2 * u ^ 2) ^ (-(7 : ℝ) / 2) * (m + q ^ 2 * U ^ 2) := by
          rw [hKdef]; field_simp
        rw [hK, hA, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left hle hE
    _ = K * ∫ u in (0 : ℝ)..U, 5 * m * (u ^ 4 * (m + q ^ 2 * u ^ 2) ^ (-(7 : ℝ) / 2)) :=
        intervalIntegral.integral_const_mul _ _
    _ = K * (U ^ 5 * (m + q ^ 2 * U ^ 2) ^ (-(5 : ℝ) / 2) -
          0 ^ 5 * (m + q ^ 2 * 0 ^ 2) ^ (-(5 : ℝ) / 2)) := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun u _ => aux_tri7_hasDerivAt_phi (q := q) hm u) (hψc.intervalIntegrable _ _)]
    _ = K * (U ^ 5 * (m + q ^ 2 * U ^ 2) ^ (-(5 : ℝ) / 2)) := by
        rw [zero_pow (by norm_num), zero_mul, sub_zero]

/-- `(3/2)^{−5/2} ≤ 10/27` (`(3/2)^{5/2} = (9/4)√(3/2) ≥ (9/4)(6/5) = 27/10`). -/
private lemma aux_tri7_three_halves : ((3 : ℝ) / 2) ^ (-(5 : ℝ) / 2) ≤ 10 / 27 := by
  have h32 : (0 : ℝ) < 3 / 2 := by norm_num
  have hs : (6 / 5 : ℝ) ≤ √(3 / 2) := by
    rw [show (6 / 5 : ℝ) = √((6 / 5) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hP : ((3 : ℝ) / 2) ^ ((5 : ℝ) / 2) = 9 / 4 * √(3 / 2) := by
    rw [show (5 : ℝ) / 2 = 2 + 1 / 2 by norm_num, Real.rpow_add h32, Real.sqrt_eq_rpow,
      Real.rpow_two]
    norm_num
  rw [neg_div, Real.rpow_neg h32.le, hP]
  calc (9 / 4 * √(3 / 2))⁻¹ ≤ (27 / 10 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
    _ = 10 / 27 := by norm_num

/-- The inner integral of (TRI-7) is non-negative. -/
private lemma aux_tri7_inner {ℓ q U : ℝ} (hℓ : 1 ≤ ℓ) (hU : 0 ≤ U)
    (hW : ℓ ^ 2 + q ^ 2 + q ^ 2 * U ^ 2 = 3 / 2) (hm : 4 / 3 ≤ ℓ ^ 2 + q ^ 2) :
    0 ≤ ∫ u in (0 : ℝ)..U,
      u ^ 4 * (1 - T 7 / ℓ ^ 2 * (ℓ ^ 2 + q ^ 2 + q ^ 2 * u ^ 2) ^ (-(5 : ℝ) / 2)) := by
  set m := ℓ ^ 2 + q ^ 2 with hmdef
  have hm0 : 0 < m := by linarith
  have hℓ2 : 1 ≤ ℓ ^ 2 := by nlinarith
  set c := T 7 / ℓ ^ 2 with hcdef
  have hc0 : 0 ≤ c := div_nonneg (T_pos 7).le (by positivity)
  have hc : c ≤ 35 / 16 := by
    rw [hcdef, T_seven, div_le_iff₀ (by positivity)]; nlinarith
  have hsplit : (∫ u in (0 : ℝ)..U, u ^ 4 * (1 - c * (m + q ^ 2 * u ^ 2) ^ (-(5 : ℝ) / 2))) =
      (∫ u in (0 : ℝ)..U, u ^ 4) -
        c * ∫ u in (0 : ℝ)..U, u ^ 4 * (m + q ^ 2 * u ^ 2) ^ (-(5 : ℝ) / 2) := by
    have e : ∀ u : ℝ, u ^ 4 * (1 - c * (m + q ^ 2 * u ^ 2) ^ (-(5 : ℝ) / 2)) =
        u ^ 4 - c * (u ^ 4 * (m + q ^ 2 * u ^ 2) ^ (-(5 : ℝ) / 2)) := fun u => by ring
    simp_rw [e]
    have hc2 : Continuous fun u : ℝ => c * (u ^ 4 * (m + q ^ 2 * u ^ 2) ^ (-(5 : ℝ) / 2)) :=
      continuous_const.mul ((continuous_pow _).mul (aux_tri7_continuous_rpow hm0 q _))
    rw [intervalIntegral.integral_sub ((continuous_pow _).intervalIntegrable _ _)
      (hc2.intervalIntegrable _ _), intervalIntegral.integral_const_mul]
  rw [hsplit, integral_pow]
  have hHB := aux_tri7_hb2 (q := q) hm0 hU
  rw [hW] at hHB
  have hs := aux_tri7_three_halves
  have hs0 : 0 ≤ ((3 : ℝ) / 2) ^ (-(5 : ℝ) / 2) := Real.rpow_nonneg (by norm_num) _
  set s := ((3 : ℝ) / 2) ^ (-(5 : ℝ) / 2)
  have hU5 : 0 ≤ U ^ 5 := pow_nonneg hU 5
  have h1 := mul_le_mul_of_nonneg_left hHB hc0
  have key : c * (3 / 2 / (5 * m) * (U ^ 5 * s)) ≤ U ^ 5 / 5 := by
    have e : c * (3 / 2 / (5 * m) * (U ^ 5 * s)) = U ^ 5 / 5 * (c * (3 / 2) * s / m) := by
      field_simp
    rw [e]
    refine mul_le_of_le_one_right (by positivity) ((div_le_one hm0).2 ?_)
    have : c * (3 / 2) * s ≤ 35 / 16 * (3 / 2) * (10 / 27) := by
      have := mul_le_mul hc (le_refl (3 / 2 : ℝ)) (by norm_num) (by norm_num)
      exact mul_le_mul this hs hs0 (by norm_num)
    linarith
  norm_num
  linarith

/-! ### The theorems -/

/-- (HB) under the integral and the substitution `u = tan x`, every `d ≥ 3`, `0 ≤ A < π/2`. -/
theorem tri_hb {d : ℕ} (hd : 3 ≤ d) {ℓ q A : ℝ} (hℓ : 0 < ℓ) (hq : 0 < q) (hA0 : 0 ≤ A)
    (hA : A < π / 2) :
    q ^ (d - 1) / ((d : ℝ) - 1) *
        ∫ u in (0 : ℝ)..Real.tan A,
          u ^ (d - 3) * (1 - T d / ℓ ^ 2 * (ℓ ^ 2 + q ^ 2 + q ^ 2 * u ^ 2) ^ (-((d : ℝ) - 2) / 2))
      ≤ ∫ x in (0 : ℝ)..A, Nprofile d ℓ (q / Real.cos x) * Real.sin x ^ (d - 3) := by
  have hcosA : ∀ x ∈ Set.Icc 0 A, 0 < Real.cos x := fun x hx =>
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2]⟩
  have hm0 : 0 < ℓ ^ 2 + q ^ 2 := by positivity
  set g : ℝ → ℝ := fun u => u ^ (d - 3) *
    (1 - T d / ℓ ^ 2 * (ℓ ^ 2 + q ^ 2 + q ^ 2 * u ^ 2) ^ (-((d : ℝ) - 2) / 2)) with hg
  have hgc : Continuous g := (continuous_pow _).mul
    (continuous_const.sub (continuous_const.mul (aux_tri7_continuous_rpow hm0 q _)))
  have huIcc : Set.uIcc 0 A = Set.Icc 0 A := Set.uIcc_of_le hA0
  have hcos2 : ContinuousOn (fun x => 1 / Real.cos x ^ 2) (Set.Icc 0 A) :=
    continuousOn_const.div (Real.continuous_cos.pow 2).continuousOn
      fun x hx => (pow_pos (hcosA x hx) 2).ne'
  have hsub : ∫ u in (0 : ℝ)..Real.tan A, g u =
      ∫ x in (0 : ℝ)..A, (g ∘ Real.tan) x * (1 / Real.cos x ^ 2) := by
    rw [intervalIntegral.integral_comp_mul_deriv (f := Real.tan)
      (f' := fun x => 1 / Real.cos x ^ 2) ?_ ?_ hgc, Real.tan_zero]
    · intro x hx; rw [huIcc] at hx; exact Real.hasDerivAt_tan (hcosA x hx).ne'
    · rw [huIcc]; exact hcos2
  calc q ^ (d - 1) / ((d : ℝ) - 1) * ∫ u in (0 : ℝ)..Real.tan A, g u
      = ∫ x in (0 : ℝ)..A, q ^ (d - 1) / ((d : ℝ) - 1) *
          ((g ∘ Real.tan) x * (1 / Real.cos x ^ 2)) := by
        rw [hsub, intervalIntegral.integral_const_mul]
    _ ≤ ∫ x in (0 : ℝ)..A, Nprofile d ℓ (q / Real.cos x) * Real.sin x ^ (d - 3) := by
        refine intervalIntegral.integral_mono_on hA0 ?_ ?_ fun x hx => ?_
        · refine ContinuousOn.intervalIntegrable ?_
          rw [huIcc]
          exact continuousOn_const.mul ((hgc.comp_continuousOn
            (Real.continuousOn_tan.mono fun x hx => (hcosA x hx).ne')).mul hcos2)
        · refine ContinuousOn.intervalIntegrable ?_
          rw [huIcc]
          exact ((aux_tri7_continuous_Nprofile d hℓ).comp_continuousOn
            (continuousOn_const.div Real.continuous_cos.continuousOn
              fun x hx => (hcosA x hx).ne')).mul (Real.continuous_sin.pow _).continuousOn
        · have hc := hcosA x hx
          have hs0 : 0 ≤ Real.sin x :=
            Real.sin_nonneg_of_nonneg_of_le_pi hx.1 (by linarith [Real.pi_pos, hx.2])
          have key := aux_tri7_Nprofile_ge hd hℓ (div_pos hq hc).le
          have hbase : ℓ ^ 2 + q ^ 2 + q ^ 2 * Real.tan x ^ 2 = ℓ ^ 2 + (q / Real.cos x) ^ 2 := by
            rw [Real.tan_eq_sin_div_cos, div_pow, div_pow]
            field_simp
            linear_combination q ^ 2 * Real.sin_sq_add_cos_sq x
          have e : q ^ (d - 1) / ((d : ℝ) - 1) * ((g ∘ Real.tan) x * (1 / Real.cos x ^ 2)) =
              (q / Real.cos x) ^ (d - 1) / ((d : ℝ) - 1) *
                (1 - T d / ℓ ^ 2 * (ℓ ^ 2 + (q / Real.cos x) ^ 2) ^ (-((d : ℝ) - 2) / 2)) *
                Real.sin x ^ (d - 3) := by
            simp only [Function.comp, hg]
            rw [hbase, Real.tan_eq_sin_div_cos]
            generalize (1 - T d / ℓ ^ 2 * (ℓ ^ 2 + (q / Real.cos x) ^ 2) ^ (-((d : ℝ) - 2) / 2))
              = F
            rw [show d - 1 = (d - 3) + 2 by omega, pow_add, div_pow, div_pow, pow_add]
            have hd1 : (d : ℝ) - 1 ≠ 0 := by
              have : (3 : ℝ) ≤ d := by exact_mod_cast hd
              linarith
            field_simp
            ring
          rw [e]
          exact mul_le_mul_of_nonneg_right key (pow_nonneg hs0 _)

/-- `tan(arccos(q/ρ))² = ρ²/q² − 1` for `0 < q ≤ ρ`. -/
theorem tan_arccos_sq {q ρ : ℝ} (hq : 0 < q) (hqρ : q ≤ ρ) :
    Real.tan (Real.arccos (q / ρ)) ^ 2 = ρ ^ 2 / q ^ 2 - 1 := by
  have hρ : 0 < ρ := lt_of_lt_of_le hq hqρ
  have ht1 : q / ρ ≤ 1 := (div_le_one hρ).2 hqρ
  have ht0 : 0 < q / ρ := div_pos hq hρ
  rw [Real.tan_arccos, div_pow, Real.sq_sqrt (by nlinarith)]
  field_simp

/-- **(TRI-7)**. -/
theorem tri_seven {ℓ q : ℝ} (hℓ : 1 ≤ ℓ) (hℓ' : ℓ < tau 7) (hq2 : rho2 ℓ ≤ q)
    (hq3 : q < rho3 ℓ) :
    0 ≤ ∫ x in (0 : ℝ)..Real.arccos (q / rho3 ℓ),
      Nprofile 7 ℓ (q / Real.cos x) * Real.sin x ^ 4 := by
  have hτ := tau_seven_sq_le
  have hℓ0 : 0 < ℓ := by linarith
  have hℓsq : ℓ ^ 2 < 4 / 3 := by
    have := pow_lt_pow_left₀ hℓ' hℓ0.le two_ne_zero
    linarith
  have hρ3 := rho3_pos (ℓ := ℓ) (by linarith)
  have hsum := sq_add_rho3_sq (ℓ := ℓ) (by linarith)
  have hρ2sq : rho2 ℓ ^ 2 = 4 / 3 - ℓ ^ 2 := Real.sq_sqrt (by linarith)
  have hρ2pos : 0 < rho2 ℓ := Real.sqrt_pos.2 (by linarith)
  have hq : 0 < q := lt_of_lt_of_le hρ2pos hq2
  have hqsq : rho2 ℓ ^ 2 ≤ q ^ 2 := pow_le_pow_left₀ hρ2pos.le hq2 2
  have hA0 := Real.arccos_nonneg (q / rho3 ℓ)
  have hA := Real.arccos_lt_pi_div_two.2 (div_pos hq hρ3)
  have hU0 := Real.tan_nonneg_of_nonneg_of_le_pi_div_two hA0 hA.le
  have hU2 := tan_arccos_sq hq hq3.le
  have hW : ℓ ^ 2 + q ^ 2 + q ^ 2 * Real.tan (Real.arccos (q / rho3 ℓ)) ^ 2 = 3 / 2 := by
    have : q ^ 2 * (rho3 ℓ ^ 2 / q ^ 2 - 1) = rho3 ℓ ^ 2 - q ^ 2 := by field_simp
    rw [hU2, this]; linarith
  have h := tri_hb (d := 7) (by norm_num) hℓ0 hq hA0 hA
  have hin := aux_tri7_inner hℓ hU0 hW (by linarith)
  refine le_trans ?_ h
  have e : (-(((7 : ℕ) : ℝ) - 2) / 2) = -(5 : ℝ) / 2 := by norm_num
  rw [e]
  exact mul_nonneg (div_nonneg (pow_nonneg hq.le _) (by norm_num)) hin

end Sausage.Deep
