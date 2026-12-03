module

public import SausageLean.Basic

@[expose] public section

/-!
# Analytic facts about `K_d`, `T_d`, `τ_d` (where `d ≥ 5` enters)

Every statement here is a closed-form inequality between the constants of `Basic.lean`, proved
for a stated range of `d`: the growth step `T_{d+1}/T_d ≤ (d+1)/d` and `(4/3)^{(d−2)/2} ≥ T_d`
for `d ≥ 8` (the `d`-inequality of the near-part bound at `d ≥ 8`); the sign of the closed-form
`Γ₂` on `[90°, 180°]`, every `d ≥ 3`; `τ_d < √2`, so the `√2` cap is inert on `χ`. The monotonicity `K_{n+2} ≤ K_{n+1}` and the product `K_{n+2} K_{n+1} = 2π/(n+2)`
are public copies of `Basic.lean`'s private helpers.
-/

open Real

noncomputable section

namespace Sausage

/-! ### Log-concavity of `κ`, monotonicity of `K` (public copies of `Basic.lean`'s helpers) -/

/-- Log-convexity of `Γ` at a midpoint: `Γ(a + 1/2)² ≤ Γ(a) Γ(a + 1)` for `a > 0`. -/
private lemma aux_an_Gamma_sq_le {a : ℝ} (ha : 0 < a) :
    Real.Gamma (a + 1 / 2) ^ 2 ≤ Real.Gamma a * Real.Gamma (a + 1) := by
  have h := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma (s := a) (t := a + 1)
    (a := 1 / 2) (b := 1 / 2) ha (by linarith) (by norm_num) (by norm_num) (by norm_num)
  rw [show (1 / 2 : ℝ) * a + 1 / 2 * (a + 1) = a + 1 / 2 by ring] at h
  have p0 : 0 < Real.Gamma (a + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  have p1 : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha
  have p2 : 0 < Real.Gamma (a + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hsq : (Real.Gamma a ^ (1 / 2 : ℝ) * Real.Gamma (a + 1) ^ (1 / 2 : ℝ)) ^ 2
      = Real.Gamma a * Real.Gamma (a + 1) := by
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast (Real.Gamma (a + 1) ^ (1 / 2 : ℝ)),
      ← Real.rpow_mul p1.le, ← Real.rpow_mul p2.le]
    norm_num
  rw [← hsq]
  exact pow_le_pow_left₀ p0.le h 2

/-- Log-concavity of `κ`: `κ_m κ_{m+2} ≤ κ_{m+1}²`. -/
theorem kappa_mul_add_two_le (m : ℕ) : kappa m * kappa (m + 2) ≤ kappa (m + 1) ^ 2 := by
  unfold kappa
  have ha : 0 < (m : ℝ) / 2 + 1 := by positivity
  have h1 : ((m + 1 : ℕ) : ℝ) / 2 + 1 = ((m : ℝ) / 2 + 1) + 1 / 2 := by push_cast; ring
  have h2 : ((m + 2 : ℕ) : ℝ) / 2 + 1 = ((m : ℝ) / 2 + 1) + 1 := by push_cast; ring
  rw [h1, h2]
  have hG := aux_an_Gamma_sq_le ha
  have p1 := Real.Gamma_pos_of_pos ha
  have p2 := Real.Gamma_pos_of_pos (by linarith : 0 < (m : ℝ) / 2 + 1 + 1)
  have p3 := Real.Gamma_pos_of_pos (by linarith : 0 < (m : ℝ) / 2 + 1 + 1 / 2)
  rw [div_mul_div_comm, div_pow, ← pow_add, ← pow_mul,
    show m + (m + 2) = (m + 1) * 2 by ring]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hG

/-- `K_{n+2} ≤ K_{n+1}`: `K` is non-increasing from `d = 1` on. -/
theorem K_succ_le (n : ℕ) : K (n + 2) ≤ K (n + 1) := by
  unfold K
  rw [show n + 2 - 1 = n + 1 by omega, show n + 1 - 1 = n by omega,
    div_le_div_iff₀ (kappa_pos _) (kappa_pos _)]
  nlinarith [kappa_mul_add_two_le n]

/-- `K_{n+2} K_{n+1} = κ_{n+2}/κ_n = 2π/(n+2)`. -/
theorem K_mul_succ (n : ℕ) : K (n + 2) * K (n + 1) = 2 * π / (n + 2) := by
  unfold K
  rw [show n + 2 - 1 = n + 1 by omega, show n + 1 - 1 = n by omega, kappa_add_two]
  have := kappa_pos n
  have := kappa_pos (n + 1)
  field_simp

/-- `K` is antitone on `d ≥ 1`. -/
theorem K_antitone {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) : K n ≤ K m := by
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    exact (K_succ_le k).trans ih

theorem kappa_two : kappa 2 = π := by
  rw [show (2 : ℕ) = 0 + 2 by rfl, kappa_add_two, kappa_zero]; push_cast; ring

theorem kappa_three : kappa 3 = 4 * π / 3 := by
  have h : kappa (1 + 2) = 2 * π / ((1 : ℕ) + 2) * kappa 1 := kappa_add_two 1
  rw [kappa_one] at h
  norm_num at h
  rw [h]; ring

theorem K_two : K 2 = π / 2 := by
  unfold K; rw [kappa_two, show (2 : ℕ) - 1 = 1 by rfl, kappa_one]

theorem K_three : K 3 = 4 / 3 := by
  unfold K; rw [kappa_three, show (3 : ℕ) - 1 = 2 by rfl, kappa_two]; field_simp

/-- `K_d ≤ 4/3` for `d ≥ 3` (the range of the closed-form `Γ₂` sign below). -/
theorem K_le_four_thirds {d : ℕ} (hd : 3 ≤ d) : K d ≤ 4 / 3 :=
  K_three ▸ K_antitone (by norm_num) hd

/-- `K_d < 2` for `d ≥ 2` (`K_1 = 2` exactly). -/
theorem K_lt_two {d : ℕ} (hd : 2 ≤ d) : K d < 2 :=
  lt_of_le_of_lt (K_antitone (by norm_num) hd) (by rw [K_two]; linarith [Real.pi_lt_four])

/-- `T_d > 1` for `d ≥ 2`. -/
theorem one_lt_T {d : ℕ} (hd : 2 ≤ d) : 1 < T d := by
  unfold T; rw [lt_div_iff₀ (K_pos d)]; linarith [K_lt_two hd]

/-- `τ_d > 1` for `d ≥ 2`. -/
theorem one_lt_tau {d : ℕ} (hd : 2 ≤ d) : 1 < tau d := by
  unfold tau
  exact Real.one_lt_rpow (one_lt_T hd) (by positivity)

/-- `T_d² ≤ 2(d+1)/π` for `d ≥ 1`, from `K_d² ≥ K_d K_{d+1} = 2π/(d+1)` (log-convexity). -/
theorem T_sq_le {d : ℕ} (hd : 1 ≤ d) : T d ^ 2 ≤ 2 * ((d : ℝ) + 1) / π := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have hm := K_succ_le n
  have hp := K_mul_succ n
  have hK := K_pos (n + 1)
  have hK2 := K_pos (n + 2)
  have hn0 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hpi := Real.pi_pos
  have h1 : 2 * π ≤ ((n : ℝ) + 2) * K (n + 1) ^ 2 := by
    have : 2 * π = ((n : ℝ) + 2) * (K (n + 2) * K (n + 1)) := by
      rw [hp]; field_simp
    rw [this]
    apply mul_le_mul_of_nonneg_left _ hn0.le
    nlinarith
  unfold T
  rw [div_pow, div_le_div_iff₀ (by positivity) hpi]
  push_cast
  nlinarith

/-- `2(d+1) < 3 · 2^d` for `d ≥ 1`. -/
private lemma aux_an_lin_lt_pow {d : ℕ} (hd : 1 ≤ d) : 2 * ((d : ℝ) + 1) < 3 * 2 ^ d := by
  induction d, hd using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    rw [pow_succ]; push_cast; nlinarith

/-- `T_d < √2^d` for `d ≥ 1`: the `√2` cap never binds below `T_d^{1/d}`. -/
theorem T_lt_sqrt_two_pow {d : ℕ} (hd : 1 ≤ d) : T d < Real.sqrt 2 ^ d := by
  have hsq := T_sq_le hd
  have hpi := Real.pi_gt_three
  have hlin := aux_an_lin_lt_pow hd
  have h2 : (Real.sqrt 2 ^ d) ^ 2 = 2 ^ d := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]
  have hlt : 2 * ((d : ℝ) + 1) / π < 2 ^ d := by
    rw [div_lt_iff₀ (by linarith)]
    have : (0 : ℝ) < 2 ^ d := by positivity
    nlinarith
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  rw [h2]
  linarith

/-- `τ_d < √2` for `d ≥ 1`. -/
theorem tau_lt_sqrt_two {d : ℕ} (hd : 1 ≤ d) : tau d < Real.sqrt 2 := by
  have h := T_lt_sqrt_two_pow hd
  rw [← tau_pow hd] at h
  exact lt_of_pow_lt_pow_left₀ d (by positivity) h

/-- The growth step: `T_{d+1} ≤ T_d · (d+1)/d` for `d ≥ 2`
(`T_{d+1}/T_d = K_d/K_{d+1} = K_d²(d+1)/(2π) ≤ (d+1)/d` since `K_d² ≤ K_d K_{d−1} = 2π/d`). -/
theorem T_succ_le {d : ℕ} (hd : 2 ≤ d) : T (d + 1) ≤ T d * (((d : ℝ) + 1) / d) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := ⟨d - 2, by omega⟩
  have hm := K_succ_le n
  have hp1 := K_mul_succ n
  have hp2 := K_mul_succ (n + 1)
  have ha := K_pos (n + 1)
  have hb := K_pos (n + 2)
  have hc := K_pos (n + 1 + 2)
  have hn0 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  push_cast at hp2 ⊢
  rw [show (n : ℝ) + 1 + 2 = (n : ℝ) + 3 by ring] at hp2
  rw [show n + 2 + 1 = n + 1 + 2 by ring]
  -- `b (n+2) ≤ c (n+3)`: times `b`, `b²(n+2) ≤ ab(n+2) = 2π = bc(n+3)`.
  have hkey : K (n + 2) * ((n : ℝ) + 2) ≤ K (n + 1 + 2) * ((n : ℝ) + 2 + 1) := by
    have e1 : K (n + 2) * K (n + 1) * ((n : ℝ) + 2) = 2 * π := by
      rw [hp1]; field_simp
    have e2 : K (n + 1 + 2) * K (n + 2) * ((n : ℝ) + 3) = 2 * π := by
      rw [hp2]; field_simp
    have h3 : K (n + 2) * (K (n + 2) * ((n : ℝ) + 2)) ≤
        K (n + 2) * (K (n + 1 + 2) * ((n : ℝ) + 2 + 1)) := by
      have : K (n + 2) * K (n + 2) * ((n : ℝ) + 2) ≤ K (n + 2) * K (n + 1) * ((n : ℝ) + 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hb.le) hn0.le
      nlinarith
    exact le_of_mul_le_mul_left h3 hb
  unfold T
  rw [div_mul_div_comm, div_le_div_iff₀ hc (by positivity)]
  nlinarith

private lemma aux_an_kappa_four : kappa 4 = π ^ 2 / 2 := by
  rw [show (4 : ℕ) = 2 + 2 from rfl, kappa_add_two, kappa_two]; push_cast; ring

private lemma aux_an_kappa_six : kappa 6 = π ^ 3 / 6 := by
  rw [show (6 : ℕ) = 4 + 2 from rfl, kappa_add_two, aux_an_kappa_four]; push_cast; ring

private lemma aux_an_kappa_eight : kappa 8 = π ^ 4 / 24 := by
  rw [show (8 : ℕ) = 6 + 2 from rfl, kappa_add_two, aux_an_kappa_six]; push_cast; ring

private lemma aux_an_kappa_five : kappa 5 = 8 * π ^ 2 / 15 := by
  rw [show (5 : ℕ) = 3 + 2 from rfl, kappa_add_two, kappa_three]; push_cast; ring

private lemma aux_an_kappa_seven : kappa 7 = 16 * π ^ 3 / 105 := by
  rw [show (7 : ℕ) = 5 + 2 from rfl, kappa_add_two, aux_an_kappa_five]; push_cast; ring

/-- `T_8 = 256/(35π)` (`κ_8 = π⁴/24`, `κ_7 = 16π³/105`). -/
theorem T_eight : T 8 = 256 / (35 * π) := by
  unfold T K
  rw [show (8 - 1 : ℕ) = 7 from rfl, aux_an_kappa_eight, aux_an_kappa_seven]
  have := Real.pi_pos.ne'
  field_simp
  ring

/-- **The near-part `d`-inequality** (every `d ≥ 8`): `(4/3)^{(d−2)/2} ≥ T_d`.
Base `d = 8`: `64/27 > 256/(35π)` (⟺ `π > 3.0857`); step: `T_{d+1}/T_d ≤ (d+1)/d ≤ 9/8 < 2/√3`.
Fails at `d = 7` (`2.053 < 2.1875`), as it must (the foot-disc bound of `NearPart.lean` fails at `d = 7`). -/
theorem T_le_four_thirds_pow {d : ℕ} (hd : 8 ≤ d) :
    T d ≤ ((4 : ℝ) / 3) ^ (((d : ℝ) - 2) / 2) := by
  induction d, hd using Nat.le_induction with
  | base =>
    rw [show (((8 : ℕ) : ℝ) - 2) / 2 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, T_eight,
      div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_gt_d2]
  | succ n hn ih =>
    have hs := T_succ_le (by omega : 2 ≤ n)
    have hn8 : (8 : ℝ) ≤ n := by exact_mod_cast hn
    have hr : ((n : ℝ) + 1) / n ≤ 9 / 8 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have hsq : (9 / 8 : ℝ) ≤ (4 / 3) ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have hexp : (((n + 1 : ℕ) : ℝ) - 2) / 2 = ((n : ℝ) - 2) / 2 + 1 / 2 := by push_cast; ring
    rw [hexp, Real.rpow_add (by norm_num)]
    calc T (n + 1) ≤ T n * (((n : ℝ) + 1) / n) := hs
      _ ≤ ((4 : ℝ) / 3) ^ (((n : ℝ) - 2) / 2) * (9 / 8) :=
          mul_le_mul ih hr (by positivity) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hsq (by positivity)

/-! ### The closed-form `Γ₂` on `[90°, 180°]` -/

/-- The closed form of the two-claimant route floor on `[90°, 180°]`:
`Γ₂(γ) = [(π − γ) − K_d cot(γ/2)]/π` (every
`d ≥ 3`). `cot` is written `cos/sin`. -/
def gamma2Closed (d : ℕ) (γ : ℝ) : ℝ :=
  ((π - γ) - K d * (Real.cos (γ / 2) / Real.sin (γ / 2))) / π

/-- `Γ₂` rewritten through `s = π − γ`: `cot(γ/2) = tan(s/2)`. -/
private lemma aux_an_gamma2Closed_eq (d : ℕ) (γ : ℝ) :
    gamma2Closed d γ =
      ((π - γ) - K d * (Real.sin ((π - γ) / 2) / Real.cos ((π - γ) / 2))) / π := by
  unfold gamma2Closed
  rw [show γ / 2 = π / 2 - (π - γ) / 2 by ring, Real.cos_pi_div_two_sub,
    Real.sin_pi_div_two_sub]

/-- The numerator bound: for `s ∈ [0, π/2]`, `K_d tan(s/2) ≤ (4/3)(s/2)/(√2/2) ≤ s`, strictly
when `s > 0` (`d ≥ 3`). -/
private lemma aux_an_gamma2_num {d : ℕ} (hd : 3 ≤ d) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ π / 2) :
    K d * (Real.sin (s / 2) / Real.cos (s / 2)) ≤ s ∧
      (0 < s → K d * (Real.sin (s / 2) / Real.cos (s / 2)) < s) := by
  have hpi := Real.pi_pos
  have hsq2 : (4 : ℝ) / 3 < √2 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hc : √2 / 2 ≤ Real.cos (s / 2) := by
    rw [← Real.cos_pi_div_four]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  have hc0 : 0 < Real.cos (s / 2) := by linarith
  have hsn : Real.sin (s / 2) ≤ s / 2 := Real.sin_le (by linarith)
  have hs0 : 0 ≤ Real.sin (s / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hK := K_le_four_thirds hd
  have htan : Real.sin (s / 2) / Real.cos (s / 2) ≤ (s / 2) / (√2 / 2) :=
    div_le_div₀ (by linarith) hsn (by linarith) hc
  have hmain : K d * (Real.sin (s / 2) / Real.cos (s / 2)) ≤ (4 / 3) * ((s / 2) / (√2 / 2)) :=
    mul_le_mul hK htan (div_nonneg hs0 hc0.le) (by norm_num)
  have hX : (4 / 3 : ℝ) * ((s / 2) / (√2 / 2)) * √2 = (4 / 3) * s := by
    field_simp
  set X : ℝ := (4 / 3 : ℝ) * ((s / 2) / (√2 / 2)) with hXdef
  have hr0 : (0 : ℝ) < √2 := by linarith
  constructor
  · have : X ≤ s := by nlinarith [mul_nonneg h0 (by linarith : (0 : ℝ) ≤ √2 - 4 / 3)]
    linarith
  · intro hs
    have : X < s := by nlinarith [mul_pos hs (by linarith : (0 : ℝ) < √2 - 4 / 3)]
    linarith

/-- **The closed-form `Γ₂`, the sign**: `Γ₂(γ) ≥ 0` on `[90°, 180°]` for every `d ≥ 3`.
Proof: with `s = π − γ ∈ [0, π/2]`, `cot(γ/2) = tan(s/2) ≤ (s/2)/cos(π/4) = s/√2`, and
`K_d ≤ 4/3 < √2`, so `(π − γ) − K_d cot(γ/2) ≥ s (1 − K_d/√2) ≥ 0`. -/
theorem gamma2Closed_nonneg {d : ℕ} (hd : 3 ≤ d) {γ : ℝ} (h1 : π / 2 ≤ γ) (h2 : γ ≤ π) :
    0 ≤ gamma2Closed d γ := by
  have h := aux_an_gamma2_num hd (s := π - γ) (by linarith) (by linarith)
  rw [aux_an_gamma2Closed_eq]
  exact div_nonneg (by linarith [h.1]) Real.pi_pos.le

/-- **Strict positivity**: the closed-form `Γ₂` is strictly positive on `[90°, 180°)`; its only zero is
`γ = 180°` (the antipodal pair, `Γ₂(π) = 0`). -/
theorem gamma2Closed_pos {d : ℕ} (hd : 3 ≤ d) {γ : ℝ} (h1 : π / 2 ≤ γ) (h2 : γ < π) :
    0 < gamma2Closed d γ := by
  have h := aux_an_gamma2_num hd (s := π - γ) (by linarith) (by linarith)
  rw [aux_an_gamma2Closed_eq]
  exact div_pos (by linarith [h.2 (by linarith)]) Real.pi_pos

theorem gamma2Closed_pi (d : ℕ) : gamma2Closed d π = 0 := by
  simp [gamma2Closed]

end Sausage
