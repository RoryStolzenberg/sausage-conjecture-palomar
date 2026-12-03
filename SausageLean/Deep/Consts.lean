module

public import SausageLean.Deep.Bridge

@[expose] public section

/-!
# The constants of the near-part bound at `d ∈ {6, 7}` and the radial profile's monotonicity

* `T_six : T 6 = 32/(5π)`, `T_seven : T 7 = 35/16` (`kappa_add_two`, as `Analytic.lean`'s
  `T_eight`).
* The side conditions, each an inequality between a rational (or `√6`) and `T_d`, stated in words in
  its docstring; the float values:
  `τ_d² ≤ 4/3` (`2.037 ≤ 2.370`, `2.1875 ≤ 2.741`), `τ_d² ≤ 3/2`,
  `ℓ² (3/2)^{(d−2)/2} ≥ T_d` for `ℓ ≥ 1` (`2.25 ≥ 2.037`, `2.756 ≥ 2.1875`).
* `Nprofile_mono_of_tau_sq_le`: `N_d(·; ℓ)` is non-decreasing on `[a, b]` once
  `τ_d² ≤ ℓ² + a²` (the integrand `g t^{d−2}` is `≥ 0` there).
* `Nprofile_rho3_nonneg`: `N_d(ρ₃(ℓ); ℓ) ≥ 0` at `d ∈ {6, 7}`, `ℓ ≥ 1`, by (HB)
  (`hand_bound`) and `ℓ² (3/2)^{(d−2)/2} ≥ T_d` — the mirror of `Nprofile_rho2_nonneg`.

Every `π` fact used is `Real.pi_gt_three` (`3 < π`): the binding inequality `16/9 ≥ T_6·329/384`
(`π > 3.0844`) lives in `Deep/Tri6.lean` and uses `Real.pi_gt_d2`.
-/

open scoped Real

noncomputable section

namespace Sausage.Deep

private lemma aux_dc_kappa_four : kappa 4 = π ^ 2 / 2 := by
  rw [show (4 : ℕ) = 2 + 2 from rfl, kappa_add_two, kappa_two]; push_cast; ring

private lemma aux_dc_kappa_five : kappa 5 = 8 * π ^ 2 / 15 := by
  rw [show (5 : ℕ) = 3 + 2 from rfl, kappa_add_two, kappa_three]; push_cast; ring

private lemma aux_dc_kappa_six : kappa 6 = π ^ 3 / 6 := by
  rw [show (6 : ℕ) = 4 + 2 from rfl, kappa_add_two, aux_dc_kappa_four]; push_cast; ring

private lemma aux_dc_kappa_seven : kappa 7 = 16 * π ^ 3 / 105 := by
  rw [show (7 : ℕ) = 5 + 2 from rfl, kappa_add_two, aux_dc_kappa_five]; push_cast; ring

/-- `T_6 = 32/(5π)` (`κ_6 = π³/6`, `κ_5 = 8π²/15`). -/
theorem T_six : T 6 = 32 / (5 * π) := by
  unfold T K
  rw [show (6 - 1 : ℕ) = 5 from rfl, aux_dc_kappa_six, aux_dc_kappa_five]
  have := Real.pi_pos.ne'
  field_simp
  ring

/-- `T_7 = 35/16` (`κ_7 = 16π³/105`, `κ_6 = π³/6`). -/
theorem T_seven : T 7 = 35 / 16 := by
  unfold T K
  rw [show (7 - 1 : ℕ) = 6 from rfl, aux_dc_kappa_seven, aux_dc_kappa_six]
  have := Real.pi_pos.ne'
  field_simp
  ring

/-- `τ_d² ≤ c` once `T_d ≤ c^{d/2}` (`d ≥ 1`, `c > 0`), the pattern of `tau_sq_le_four_thirds`. -/
private lemma aux_dc_tau_sq_le {d : ℕ} (hd : 1 ≤ d) {c : ℝ} (hc : 0 < c)
    (hT : T d ≤ c ^ ((d : ℝ) / 2)) : tau d ^ 2 ≤ c := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hT0 := (T_pos d).le
  have h2 : tau d ^ 2 = T d ^ ((2 : ℝ) / d) := by
    rw [tau, ← Real.rpow_natCast, ← Real.rpow_mul hT0]; congr 1; push_cast; ring
  rw [h2]
  calc T d ^ ((2 : ℝ) / d) ≤ (c ^ ((d : ℝ) / 2)) ^ ((2 : ℝ) / d) :=
        Real.rpow_le_rpow hT0 hT (by positivity)
    _ = c := by
        rw [← Real.rpow_mul hc.le, show (d : ℝ) / 2 * (2 / d) = 1 by field_simp, Real.rpow_one]

/-- `(4/3)^{6/2} = 64/27`. -/
private lemma aux_dc_four_thirds_three : ((4 : ℝ) / 3) ^ ((6 : ℕ) / (2 : ℝ)) = 64 / 27 := by
  rw [show ((6 : ℕ) : ℝ) / 2 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num

/-- `τ_6² ≤ 4/3`: in words, `T_6 = 32/(5π) ≤ (4/3)³ = 64/27` (`2.037 ≤ 2.370`). -/
theorem tau_six_sq_le : tau 6 ^ 2 ≤ 4 / 3 := by
  refine aux_dc_tau_sq_le (by norm_num) (by norm_num) ?_
  rw [aux_dc_four_thirds_three, T_six, div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [Real.pi_gt_three]

/-- `τ_7² ≤ 4/3`: in words, `T_7 = 35/16 ≤ (4/3)^{7/2} = (64/27)√(4/3)` (`2.1875 ≤ 2.741`). -/
theorem tau_seven_sq_le : tau 7 ^ 2 ≤ 4 / 3 := by
  refine aux_dc_tau_sq_le (by norm_num) (by norm_num) ?_
  rw [T_seven]
  have h1 : ((4 : ℝ) / 3) ^ ((7 : ℕ) / (2 : ℝ)) = 64 / 27 * (4 / 3) ^ ((1 : ℝ) / 2) := by
    rw [show ((7 : ℕ) : ℝ) / 2 = ((3 : ℕ) : ℝ) + 1 / 2 by norm_num,
      Real.rpow_add (by norm_num : (0 : ℝ) < 4 / 3), Real.rpow_natCast]
    norm_num
  have h2 : (1 : ℝ) ≤ (4 / 3) ^ ((1 : ℝ) / 2) := Real.one_le_rpow (by norm_num) (by norm_num)
  rw [h1]
  nlinarith

/-- `τ_d² ≤ 4/3` at `d ∈ {6, 7}`. -/
theorem tau_sq_le_four_thirds_of_six_seven {d : ℕ} (hd : 6 ≤ d) (hd' : d ≤ 7) :
    tau d ^ 2 ≤ 4 / 3 := by
  interval_cases d
  · exact tau_six_sq_le
  · exact tau_seven_sq_le

/-- `ρ₃(ℓ) ≥ ρ₂(ℓ)`. -/
theorem rho2_le_rho3 (ℓ : ℝ) : rho2 ℓ ≤ rho3 ℓ :=
  Real.sqrt_le_sqrt (by norm_num)

/-- `ρ₃(ℓ) ≤ 1/√2 < 1` for `ℓ ≥ 1`. -/
theorem rho3_lt_one {ℓ : ℝ} (hℓ : 1 ≤ ℓ) : rho3 ℓ < 1 := by
  unfold rho3
  rw [Real.sqrt_lt' one_pos]; nlinarith

/-- `ρ₃(ℓ) > 0` for `ℓ² < 3/2`. -/
theorem rho3_pos {ℓ : ℝ} (hℓ : ℓ ^ 2 < 3 / 2) : 0 < rho3 ℓ :=
  Real.sqrt_pos.2 (by linarith)

/-- `ℓ² + ρ₃(ℓ)² = 3/2` for `ℓ² ≤ 3/2`. -/
theorem sq_add_rho3_sq {ℓ : ℝ} (hℓ : ℓ ^ 2 ≤ 3 / 2) : ℓ ^ 2 + rho3 ℓ ^ 2 = 3 / 2 := by
  unfold rho3; rw [Real.sq_sqrt (by linarith)]; ring

/-- `t ↦ (ℓ² + t²)^a` is continuous for `ℓ > 0`. -/
private lemma aux_dc_continuous_rpow {ℓ : ℝ} (hℓ : 0 < ℓ) (a : ℝ) :
    Continuous fun t : ℝ => (ℓ ^ 2 + t ^ 2) ^ a :=
  (continuous_const.add (continuous_pow 2)).rpow_const fun t =>
    Or.inl (add_pos_of_pos_of_nonneg (pow_pos hℓ 2) (sq_nonneg t)).ne'

/-- The near integrand times `t^{d−2}` is continuous (`ℓ > 0`). -/
theorem continuous_near_integrand (d : ℕ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    Continuous fun t : ℝ => (1 - T d * (ℓ ^ 2 + t ^ 2) ^ (-(d : ℝ) / 2)) * t ^ (d - 2) :=
  (continuous_const.sub (continuous_const.mul (aux_dc_continuous_rpow hℓ _))).mul
    (continuous_pow _)

/-- `R ↦ N_d(R; ℓ)` is continuous (`ℓ > 0`). -/
theorem continuous_Nprofile (d : ℕ) {ℓ : ℝ} (hℓ : 0 < ℓ) : Continuous (Nprofile d ℓ) :=
  intervalIntegral.continuous_primitive
    (fun a b => (continuous_near_integrand d hℓ).intervalIntegrable a b) 0

/-- `N_d(·; ℓ)` is non-decreasing on `[a, b]` once the integrand is non-negative there, i.e.
`τ_d² ≤ ℓ² + a²` (`d ≥ 1`). -/
theorem Nprofile_mono_of_tau_sq_le {d : ℕ} (hd : 1 ≤ d) {ℓ a b : ℝ} (hℓ : 0 < ℓ) (ha : 0 ≤ a)
    (hab : a ≤ b) (hτ : tau d ^ 2 ≤ ℓ ^ 2 + a ^ 2) :
    Nprofile d ℓ a ≤ Nprofile d ℓ b := by
  have hc := continuous_near_integrand d hℓ
  unfold Nprofile
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 a)
    (hc.intervalIntegrable a b)]
  have : 0 ≤ ∫ t in a..b, (1 - T d * (ℓ ^ 2 + t ^ 2) ^ (-(d : ℝ) / 2)) * t ^ (d - 2) := by
    refine intervalIntegral.integral_nonneg hab fun t ht => ?_
    exact mul_nonneg (near_integrand_nonneg hd (by nlinarith [ht.1]))
      (pow_nonneg (ha.trans ht.1) _)
  linarith

/-- `N_d(ρ₃(ℓ); ℓ) ≥ 0` at `d ∈ {6, 7}`, `ℓ ≥ 1`, `ℓ² ≤ 3/2`: by (HB) with
`ℓ² + ρ₃² = 3/2`, it suffices that `ℓ² (3/2)^{(d−2)/2} ≥ T_d` — in words, `(3/2)² = 2.25 ≥ T_6`
and `(3/2)^{5/2} = 2.756 ≥ T_7 = 2.1875`. -/
theorem Nprofile_rho3_nonneg {d : ℕ} (hd : 6 ≤ d) (hd' : d ≤ 7) {ℓ : ℝ} (hℓ : 1 ≤ ℓ)
    (hℓ' : ℓ ^ 2 ≤ 3 / 2) : 0 ≤ Nprofile d ℓ (rho3 ℓ) := by
  have hR : 0 ≤ rho3 ℓ := Real.sqrt_nonneg _
  have hW : ℓ ^ 2 + rho3 ℓ ^ 2 = 3 / 2 := sq_add_rho3_sq hℓ'
  have hℓ0 : 0 < ℓ := by linarith
  have hcont := aux_dc_continuous_rpow hℓ0 (-(d : ℝ) / 2)
  have hsplit : Nprofile d ℓ (rho3 ℓ) = (∫ t in (0 : ℝ)..rho3 ℓ, t ^ (d - 2)) -
      T d * ∫ t in (0 : ℝ)..rho3 ℓ, t ^ (d - 2) * (ℓ ^ 2 + t ^ 2) ^ (-(d : ℝ) / 2) := by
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
    have : (6 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hpow : ∫ t in (0 : ℝ)..rho3 ℓ, t ^ (d - 2) = rho3 ℓ ^ (d - 1) / ((d : ℝ) - 1) := by
    rw [integral_pow, zero_pow (by omega), sub_zero, show d - 2 + 1 = d - 1 by omega]
    congr 1; rw [Nat.cast_sub (by omega : 2 ≤ d)]; push_cast; ring
  have hHB := hand_bound (by omega : 3 ≤ d) hℓ0 hR
  rw [hW] at hHB
  -- the `d`-inequality: `T_d ≤ (3/2)^{(d−2)/2}`
  have hT : T d ≤ ((3 : ℝ) / 2) ^ (((d : ℝ) - 2) / 2) := by
    interval_cases d
    · rw [T_six, show (((6 : ℕ) : ℝ) - 2) / 2 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [div_le_iff₀ (by positivity)]
      nlinarith [Real.pi_gt_three]
    · rw [T_seven, show (((7 : ℕ) : ℝ) - 2) / 2 = ((2 : ℕ) : ℝ) + 1 / 2 by norm_num,
        Real.rpow_add (by norm_num : (0 : ℝ) < 3 / 2), Real.rpow_natCast]
      have h2 : (1 : ℝ) ≤ (3 / 2) ^ ((1 : ℝ) / 2) := Real.one_le_rpow (by norm_num) (by norm_num)
      nlinarith
  have hP : 0 < ((3 : ℝ) / 2) ^ (((d : ℝ) - 2) / 2) := by positivity
  set P := ((3 : ℝ) / 2) ^ (((d : ℝ) - 2) / 2)
  set A := rho3 ℓ ^ (d - 1)
  have hA : 0 ≤ A := pow_nonneg hR _
  rw [hsplit, hpow]
  have hTP : T d ≤ ℓ ^ 2 * P := by
    nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ ℓ ^ 2 by nlinarith) hP.le]
  have key : T d * (A / (((d : ℝ) - 1) * ℓ ^ 2 * P)) ≤ A / ((d : ℝ) - 1) := by
    have : T d * (A / (((d : ℝ) - 1) * ℓ ^ 2 * P)) = A / ((d : ℝ) - 1) * (T d / (ℓ ^ 2 * P)) := by
      field_simp
    rw [this]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 hTP)
  have := mul_le_mul_of_nonneg_left hHB (T_pos d).le
  linarith

/-- `τ_d² ≤ 3/2` at `d ∈ {6, 7}` (from `τ_d² ≤ 4/3`). -/
theorem tau_sq_le_three_halves_of_six_seven {d : ℕ} (hd : 6 ≤ d) (hd' : d ≤ 7) :
    tau d ^ 2 ≤ 3 / 2 :=
  (tau_sq_le_four_thirds_of_six_seven hd hd').trans (by norm_num)

end Sausage.Deep
