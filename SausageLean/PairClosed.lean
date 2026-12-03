module

public import SausageLean.PairKernel

@[expose] public section

/-!
# The two-claimant closed form on `[90°, 180°]` (every `d ≥ 3`)

`𝔐({η, η′}, 2) = [(π − γ) − K_d cot(γ/2)]/π` for a pair of unit vectors at angle `γ ∈ [90°, 180°]`
(`gamma2Closed d γ`). A telescoping identity, in the coordinates of `PairKernel.lean`:

* `γ = 180°` (antipodal): `α_E(u) = min(x, π − x)` with `x = ∠(u, η)`, so `∫ w_2(α_E) dω =
  2 ∫_0^{π/2} h^d sin^{d−2}/I = 2/K_d` by the END identity, and `θ = 0`: `𝔐 = 0 = Γ₂(π)`.
* `γ ∈ [90°, 180°)`: the **symmetric frame** `e₁ = (η + η′)/|η + η′|`, `e₂ = (η′ − η)/|η′ − η|`
  has `η = cos(γ/2) e₁ − sin(γ/2) e₂`, `η′ = cos(γ/2) e₁ + sin(γ/2) e₂`; on the circle
  `v_θ = cos θ e₁ + sin θ e₂` the nearest code point is at angular distance `||θ| − γ/2|`, so
  `max(⟨v_θ, η⟩, ⟨v_θ, η′⟩) = cos(|θ| − γ/2)`. Hence (`integral_starProjection_plane2`)
  `∫ w_2(α_E) dω = (1/2π) ∫_{−π}^{π} Ĝ(|θ| − γ/2) dθ = (1/π) ∫_0^π Ĝ(θ − γ/2) dθ`
  `= (1/π)[∫_0^{γ/2} Ĝ + ∫_0^{π/2} Ĝ + (π − γ)/2] = (1/π)[2J − cot(γ/2) + (π − γ)/2]`
  with `∫_{γ/2}^{π/2} Ĝ = ∫ csc² = cot(γ/2)` (`Ghat_eq_csc_sq`, `γ/2 ≥ 45°`) and `J = π/K_d`;
  and `θ({η, η′}) = (π − γ)/(2π)` (the directions with `cos(|θ| − γ/2) ≤ 0`). Then
  `𝔐 = K_d (2/K_d − cot(γ/2)/π + (π − γ)/(2π)) + (2 − K_d)(π − γ)/(2π) − 2 = Γ₂(γ)`.
-/

open MeasureTheory Metric Set InnerProductGeometry
open scoped RealInnerProductSpace Real ENNReal

noncomputable section

namespace Sausage

variable {d : ℕ}

/-! ### Private helpers -/

/-- For a pair, `maxCos {η, η'} u = max ⟨u, η⟩ ⟨u, η'⟩`. -/
private lemma aux_pc_maxCos_pair (η η' u : E d) :
    maxCos {η, η'} u = max ⟪u, η⟫ ⟪u, η'⟫ := by
  classical
  simp only [maxCos, Finset.insert_nonempty, dite_true]
  rw [Finset.sup'_insert (H := Finset.singleton_nonempty η'), Finset.sup'_singleton]

/-- For a pair, `alphaE {η, η'} u = min (∠(u, η)) (∠(u, η'))`. -/
private lemma aux_pc_alphaE_pair (η η' u : E d) :
    alphaE {η, η'} u = min (angle u η) (angle u η') := by
  classical
  simp only [alphaE, Finset.insert_nonempty, dite_true]
  rw [Finset.inf'_insert (H := Finset.singleton_nonempty η'), Finset.inf'_singleton]

/-- `|w_2(x)^d| ≤ √2^d` on `[0, π]`. -/
private lemma aux_pc_abs_wKernel_le {x : ℝ} (hx0 : 0 ≤ x) (hxπ : x ≤ π) :
    |wKernel d 2 x| ≤ Real.sqrt 2 ^ d := by
  have h1 := one_le_wRad (L := 2) le_rfl hx0 hxπ
  have h2 := wRad_le_sqrt_two (L := 2) hx0
  unfold wKernel
  rw [abs_pow, abs_of_nonneg (by linarith)]
  exact pow_le_pow_left₀ (by linarith) h2 d

/-- The END identity in integral form, from `Mnear_singleton_two`. -/
private lemma aux_pc_integral_singleton (hd : 2 ≤ d) {η : E d} (hη : ‖η‖ = 1) :
    ∫ u, wKernel d 2 (alphaE {η} (u : E d)) ∂(omega d) = 1 / K d + 1 / 2 := by
  have h := Mnear_singleton_two hd hη
  unfold Mnear at h
  rw [thetaCode_singleton_eq_half (by omega) hη] at h
  have hK := K_pos d
  set I := ∫ u, wKernel d 2 (alphaE {η} (u : E d)) ∂(omega d)
  have hI : K d * I = K d * (1 / K d + 1 / 2) := by
    rw [mul_add, mul_one_div_cancel hK.ne']
    linarith
  exact mul_left_cancel₀ hK.ne' hI

/-- `w_2(min(x, π − x)) = w_2(x) + w_2(π − x) − 1`: one of the two is beyond `90°`. -/
private lemma aux_pc_wKernel_min (x : ℝ) :
    wKernel d 2 (min x (π - x)) = wKernel d 2 x + wKernel d 2 (π - x) - 1 := by
  unfold wKernel
  rcases le_or_gt x (π / 2) with hx | hx
  · rw [min_eq_left (by linarith), wRad_of_half_pi_le (by linarith : π / 2 ≤ π - x), one_pow]
    ring
  · rw [min_eq_right (by linarith), wRad_of_half_pi_le hx.le, one_pow]
    ring

/-- `∫_{−π}^{π} f(|θ|) dθ = 2 ∫_0^π f`. -/
private lemma aux_pc_integral_abs {f : ℝ → ℝ}
    (hf : IntervalIntegrable (fun θ => f |θ|) volume (-π) π) :
    ∫ θ in (-π)..π, f |θ| = 2 * ∫ θ in (0 : ℝ)..π, f θ := by
  have hp := Real.pi_pos
  have h1 : IntervalIntegrable (fun θ => f |θ|) volume (-π) 0 :=
    hf.mono_set (by
      rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
      exact Icc_subset_Icc le_rfl hp.le)
  have h2 : IntervalIntegrable (fun θ => f |θ|) volume 0 π :=
    hf.mono_set (by
      rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
      exact Icc_subset_Icc (by linarith) le_rfl)
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hneg : ∫ θ in (-π)..0, f |θ| = ∫ θ in (0 : ℝ)..π, f |θ| := by
    have := intervalIntegral.integral_comp_neg (a := 0) (b := π) (fun θ => f |θ|)
    simp only [abs_neg, neg_zero] at this
    exact this.symm
  have hpos : ∫ θ in (0 : ℝ)..π, f |θ| = ∫ θ in (0 : ℝ)..π, f θ := by
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [uIcc_of_le hp.le] at hθ
    simp only [abs_of_nonneg hθ.1]
  rw [hneg, hpos]
  ring

/-- A bounded measurable function is interval integrable. -/
private lemma aux_pc_intervalIntegrable {g : ℝ → ℝ} (hg : Measurable g) {M : ℝ}
    (hM : ∀ x, |g x| ≤ M) (a b : ℝ) : IntervalIntegrable g volume a b := by
  refine (intervalIntegrable_const (c := M)).mono_fun hg.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  simp only [Real.norm_eq_abs]
  exact (hM x).trans (le_abs_self M)

/-- `∫_0^{π/2} (d − 2) cos φ sin^{d−3}φ dφ = 1` (`d ≥ 3`; antiderivative `sin^{d−2}`). -/
private lemma aux_pc_weight (hd : 3 ≤ d) :
    ∫ φ in (0 : ℝ)..(π / 2), ((d : ℝ) - 2) * (Real.cos φ * Real.sin φ ^ (d - 3)) = 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 3 := ⟨d - 3, by omega⟩
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) (π / 2), HasDerivAt (fun y => Real.sin y ^ (n + 1))
      ((((n + 3 : ℕ) : ℝ) - 2) * (Real.cos x * Real.sin x ^ (n + 3 - 3))) x := by
    intro x _
    have := (Real.hasDerivAt_sin x).pow (n + 1)
    convert this using 1
    simp only [Nat.add_sub_cancel]
    push_cast
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun φ : ℝ =>
      (((n + 3 : ℕ) : ℝ) - 2) * (Real.cos φ * Real.sin φ ^ (n + 3 - 3))).intervalIntegrable _ _)]
  simp

/-! ### The antipodal pair -/

/-- `𝔐({η, −η}, 2) = 0` (`d ≥ 3`): `α_E = min(x, π − x)`, the kernel integral is `2/K_d` by the
END identity and the symmetry `x ↦ π − x`, and `θ = 0`. -/
theorem Mnear_pair_antipodal (hd : 3 ≤ d) {η η' : E d} (hη : ‖η‖ = 1) (hη' : ‖η'‖ = 1)
    (h : angle η η' = π) : Mnear d {η, η'} 2 = 0 := by
  have hθ := thetaCode_pair_eq_zero_of_antipodal hη hη' h
  obtain ⟨-, r, hr, rfl⟩ := angle_eq_pi_iff.1 h
  have hr1 : r = -1 := by
    rw [norm_smul, hη, mul_one, Real.norm_eq_abs, abs_of_neg hr] at hη'
    linarith
  subst hr1
  rw [neg_one_smul] at hθ ⊢
  have hη2 : ‖-η‖ = 1 := by rw [norm_neg, hη]
  have hpt : ∀ u : sphere (0 : E d) 1, wKernel d 2 (alphaE {η, -η} (u : E d)) =
      wKernel d 2 (alphaE {η} (u : E d)) + wKernel d 2 (alphaE {-η} (u : E d)) - 1 := by
    intro u
    rw [aux_pc_alphaE_pair, alphaE_singleton, alphaE_singleton, angle_neg_right,
      aux_pc_wKernel_min]
  have hint : ∫ u, wKernel d 2 (alphaE {η, -η} (u : E d)) ∂(omega d) = 2 / K d := by
    have hi1 := integrable_wKernel (d := d) {η} (L := 2) (by norm_num)
    have hi2 := integrable_wKernel (d := d) {-η} (L := 2) (by norm_num)
    simp_rw [hpt]
    rw [integral_sub (f := fun u : sphere (0 : E d) 1 =>
        wKernel d 2 (alphaE {η} (u : E d)) + wKernel d 2 (alphaE {-η} (u : E d)))
        (by exact hi1.add hi2) (integrable_const (1 : ℝ)), integral_add hi1 hi2,
      aux_pc_integral_singleton (by omega) hη, aux_pc_integral_singleton (by omega) hη2,
      integral_const, measureReal_def, omega_univ (by omega)]
    simp only [ENNReal.toReal_one, smul_eq_mul, mul_one]
    ring
  unfold Mnear
  rw [hint, hθ, mul_div_cancel₀ _ (K_pos d).ne']
  ring

/-! ### The symmetric frame of a non-antipodal pair -/

/-- The symmetric frame: `e₁ ∝ η + η′`, `e₂ ∝ η′ − η`, orthonormal, with
`η = cos(γ/2) e₁ − sin(γ/2) e₂` and `η′ = cos(γ/2) e₁ + sin(γ/2) e₂`, `γ = ∠(η, η′) ∈ (0, π)`. -/
theorem exists_symmetric_frame {η η' : E d} (hη : ‖η‖ = 1) (hη' : ‖η'‖ = 1)
    (h0 : 0 < angle η η') (hπ : angle η η' < π) :
    ∃ e₁ e₂ : E d, ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ ⟪e₁, e₂⟫ = 0 ∧
      η = Real.cos (angle η η' / 2) • e₁ - Real.sin (angle η η' / 2) • e₂ ∧
      η' = Real.cos (angle η η' / 2) • e₁ + Real.sin (angle η η' / 2) • e₂ := by
  set γ := angle η η' with hγdef
  set c := Real.cos (γ / 2)
  set s := Real.sin (γ / 2)
  have hp := Real.pi_pos
  have hc : 0 < c := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hs : 0 < s := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hin : ⟪η, η'⟫ = Real.cos γ := by
    rw [hγdef, cos_angle, hη, hη', mul_one, div_one]
  have hcos : Real.cos γ = 2 * c ^ 2 - 1 := by
    rw [← Real.cos_two_mul]; congr 1; ring
  have hsc : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have hn1 : ‖η + η'‖ = 2 * c := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), norm_add_sq_real, hη, hη', hin, hcos]
    ring
  have hn2 : ‖η' - η‖ = 2 * s := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), norm_sub_sq_real, hη, hη',
      real_inner_comm, hin, hcos]
    nlinarith
  refine ⟨(2 * c)⁻¹ • (η + η'), (2 * s)⁻¹ • (η' - η), ?_, ?_, ?_, ?_, ?_⟩
  · rw [norm_smul, hn1, norm_inv, Real.norm_eq_abs, abs_of_pos (by positivity),
      inv_mul_cancel₀ (by positivity)]
  · rw [norm_smul, hn2, norm_inv, Real.norm_eq_abs, abs_of_pos (by positivity),
      inv_mul_cancel₀ (by positivity)]
  · rw [real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_sub_right,
      inner_sub_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hη, hη',
      real_inner_comm η η']
    ring
  · rw [smul_smul, smul_smul, show c * (2 * c)⁻¹ = 1 / 2 by field_simp,
      show s * (2 * s)⁻¹ = 1 / 2 by field_simp]
    module
  · rw [smul_smul, smul_smul, show c * (2 * c)⁻¹ = 1 / 2 by field_simp,
      show s * (2 * s)⁻¹ = 1 / 2 by field_simp]
    module

/-- On the circle of the symmetric frame, `max(⟨t v_θ, η⟩, ⟨t v_θ, η′⟩) = t cos(|θ| − γ/2)` for
`t ≥ 0`, `θ ∈ [−π, π]` and `γ ∈ [π/2, π)`. -/
theorem maxCos_pair_circle {η η' : E d} {e₁ e₂ : E d} {γ : ℝ} (hγ : π / 2 ≤ γ) (hγ' : γ < π)
    (hηe : η = Real.cos (γ / 2) • e₁ - Real.sin (γ / 2) • e₂)
    (hη'e : η' = Real.cos (γ / 2) • e₁ + Real.sin (γ / 2) • e₂) (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1)
    (h₁₂ : ⟪e₁, e₂⟫ = 0) {θ : ℝ} (hθ : θ ∈ Icc (-π) π) {t : ℝ} (ht : 0 ≤ t) :
    maxCos {η, η'} (t • (Real.cos θ • e₁ + Real.sin θ • e₂)) = t * Real.cos (|θ| - γ / 2) := by
  have hp := Real.pi_pos
  have hs : 0 < Real.sin (γ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have he₁ : ⟪e₁, e₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h₁, one_pow]
  have he₂ : ⟪e₂, e₂⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h₂, one_pow]
  have h₂₁ : ⟪e₂, e₁⟫ = 0 := by rw [real_inner_comm, h₁₂]
  set A := Real.cos θ * Real.cos (γ / 2)
  set B := Real.sin θ * Real.sin (γ / 2)
  have hi1 : ⟪t • (Real.cos θ • e₁ + Real.sin θ • e₂), η⟫ = t * (A - B) := by
    rw [hηe]
    simp only [real_inner_smul_left, inner_add_left, inner_sub_right, real_inner_smul_right,
      he₁, he₂, h₁₂, h₂₁, A, B]
    ring
  have hi2 : ⟪t • (Real.cos θ • e₁ + Real.sin θ • e₂), η'⟫ = t * (A + B) := by
    rw [hη'e]
    simp only [real_inner_smul_left, inner_add_left, inner_add_right, real_inner_smul_right,
      he₁, he₂, h₁₂, h₂₁, A, B]
    ring
  have hsabs : Real.sin |θ| = |Real.sin θ| := by
    rcases le_total 0 θ with h0 | h0
    · rw [abs_of_nonneg h0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0 hθ.2)]
    · rw [abs_of_nonpos h0, Real.sin_neg, abs_of_nonpos]
      have := Real.sin_nonneg_of_nonneg_of_le_pi (x := -θ) (by linarith) (by linarith [hθ.1])
      rw [Real.sin_neg] at this
      linarith
  have hrhs : Real.cos (|θ| - γ / 2) = A + |B| := by
    rw [Real.cos_sub, Real.cos_abs, hsabs, abs_mul, abs_of_pos hs]
  rw [aux_pc_maxCos_pair, hi1, hi2, ← mul_max_of_nonneg _ _ ht, hrhs]
  congr 1
  rcases le_total 0 B with hB | hB
  · rw [abs_of_nonneg hB, max_eq_right (by linarith)]
  · rw [abs_of_nonpos hB, max_eq_left (by linarith)]
    ring

/-! ### The two integrals -/

/-- `∫_{−π}^{π} Ĝ(|θ| − γ/2) dθ = 4π/K_d − 2 cot(γ/2) + (π − γ)` for `γ ∈ [π/2, π)`. -/
theorem integral_Ghat_abs_sub (hd : 3 ≤ d) {γ : ℝ} (hγ : π / 2 ≤ γ) (hγ' : γ < π) :
    ∫ θ in (-π)..π, Ghat d (|θ| - γ / 2) =
      4 * π / K d - 2 * (Real.cos (γ / 2) / Real.sin (γ / 2)) + (π - γ) := by
  have hp := Real.pi_pos
  have hc := continuous_Ghat hd
  have hii : ∀ a b : ℝ, IntervalIntegrable (Ghat d) volume a b :=
    fun a b => hc.intervalIntegrable a b
  have hcont : Continuous fun θ : ℝ => Ghat d (|θ| - γ / 2) :=
    hc.comp (f := fun θ : ℝ => |θ| - γ / 2) (by fun_prop)
  have habs : ∫ θ in (-π)..π, Ghat d (|θ| - γ / 2) = 2 * ∫ θ in (0 : ℝ)..π, Ghat d (θ - γ / 2) :=
    aux_pc_integral_abs (f := fun θ => Ghat d (θ - γ / 2)) (hcont.intervalIntegrable _ _)
  rw [habs, intervalIntegral.integral_comp_sub_right (fun x => Ghat d x) (γ / 2), zero_sub,
    ← intervalIntegral.integral_add_adjacent_intervals (hii (-(γ / 2)) 0) (hii 0 (π - γ / 2)),
    ← intervalIntegral.integral_add_adjacent_intervals (hii 0 (π / 2)) (hii (π / 2) (π - γ / 2))]
  have hA : ∫ x in -(γ / 2)..0, Ghat d x = ∫ x in (0 : ℝ)..γ / 2, Ghat d x := by
    have := intervalIntegral.integral_comp_neg (a := 0) (b := γ / 2) (Ghat d)
    simp only [Ghat_neg, neg_zero] at this
    exact this.symm
  have hsin : ∀ x ∈ uIcc (γ / 2) (π / 2), 0 < Real.sin x := by
    intro x hx
    rw [uIcc_of_le (by linarith)] at hx
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2])
  have hcsc : ∫ x in γ / 2..π / 2, Ghat d x = Real.cos (γ / 2) / Real.sin (γ / 2) := by
    have heq : EqOn (Ghat d) (fun x => 1 / Real.sin x ^ 2) (uIcc (γ / 2) (π / 2)) := by
      intro x hx
      rw [uIcc_of_le (by linarith)] at hx
      rcases hx.2.lt_or_eq with hlt | heq
      · exact Ghat_eq_csc_sq hd (by linarith [hx.1]) hlt
      · rw [heq, Ghat_eq_one hd le_rfl (by linarith)]
        simp [Real.sin_pi_div_two]
    rw [intervalIntegral.integral_congr heq]
    have hderiv : ∀ x ∈ uIcc (γ / 2) (π / 2), HasDerivAt
        (fun y => -(Real.cos y / Real.sin y)) (1 / Real.sin x ^ 2) x := by
      intro x hx
      have hs := (hsin x hx).ne'
      have h := ((Real.hasDerivAt_cos x).div (Real.hasDerivAt_sin x) hs).neg
      convert h using 1
      field_simp
      nlinarith [Real.sin_sq_add_cos_sq x]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv]
    · simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
    · refine ContinuousOn.intervalIntegrable ?_
      exact continuousOn_const.div (Real.continuous_sin.continuousOn.pow 2)
        fun x hx => pow_ne_zero 2 (hsin x hx).ne'
  have hB : ∫ x in (0 : ℝ)..γ / 2, Ghat d x =
      π / K d - Real.cos (γ / 2) / Real.sin (γ / 2) := by
    rw [← integral_Ghat_half_pi hd, ← intervalIntegral.integral_add_adjacent_intervals
      (hii 0 (γ / 2)) (hii (γ / 2) (π / 2)), hcsc]
    ring
  have hone : ∫ x in π / 2..π - γ / 2, Ghat d x = π / 2 - γ / 2 := by
    have heq : EqOn (Ghat d) (fun _ => 1) (uIcc (π / 2) (π - γ / 2)) := by
      intro x hx
      rw [uIcc_of_le (by linarith)] at hx
      exact Ghat_eq_one hd hx.1 (by linarith [hx.2])
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const, smul_eq_mul,
      mul_one]
    ring
  rw [hA, hB, hone, integral_Ghat_half_pi hd]
  ring

/-- The kernel integral of a non-antipodal obtuse pair. -/
theorem integral_wKernel_pair (hd : 3 ≤ d) {η η' : E d} (hη : ‖η‖ = 1) (hη' : ‖η'‖ = 1)
    (hγ : π / 2 ≤ angle η η') (hγ' : angle η η' < π) :
    ∫ u, wKernel d 2 (alphaE {η, η'} (u : E d)) ∂(omega d) =
      2 / K d - (Real.cos (angle η η' / 2) / Real.sin (angle η η' / 2)) / π +
        (π - angle η η') / (2 * π) := by
  have hp := Real.pi_pos
  obtain ⟨e₁, e₂, h₁, h₂, h₁₂, hηe, hη'e⟩ := exists_symmetric_frame hη hη' (by linarith) hγ'
  set γ := angle η η' with hγdef
  set L := plane2 e₁ e₂ with hLdef
  have hηL : η ∈ L := (mem_plane2_iff _ _ _).2
    ⟨Real.cos (γ / 2), -Real.sin (γ / 2), by rw [neg_smul, ← sub_eq_add_neg]; exact hηe⟩
  have hη'L : η' ∈ L := (mem_plane2_iff _ _ _).2 ⟨_, _, hη'e⟩
  have hmeas : Measurable fun x : E d => max ⟪x, η⟫ ⟪x, η'⟫ :=
    ((continuous_id.inner continuous_const).max (continuous_id.inner continuous_const)).measurable
  set F : E d → ℝ := fun x => wKernel d 2 (Real.arccos (max ⟪x, η⟫ ⟪x, η'⟫)) with hFdef
  have hFm : Measurable F :=
    ((measurable_wRad 2).comp (Real.continuous_arccos.measurable.comp hmeas)).pow_const d
  have hFb : ∀ x, |F x| ≤ Real.sqrt 2 ^ d :=
    fun x => aux_pc_abs_wKernel_le (Real.arccos_nonneg _) (Real.arccos_le_pi _)
  have hE : ∀ x ∈ ({η, η'} : Finset (E d)), ‖x‖ = 1 := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hpt : ∀ u : sphere (0 : E d) 1,
      wKernel d 2 (alphaE {η, η'} (u : E d)) = F (L.starProjection (u : E d)) := by
    intro u
    rw [alphaE_eq_arccos_maxCos hE (Finset.insert_nonempty _ _) (norm_eq_of_mem_sphere u),
      aux_pc_maxCos_pair]
    simp only [F, inner_starProjection_left L hηL, inner_starProjection_left L hη'L]
  simp_rw [hpt]
  rw [integral_starProjection_plane2 hd h₁ h₂ h₁₂ hFm hFb]
  have hθ : ∀ θ ∈ uIcc (-π) π, (∫ φ in (0 : ℝ)..(π / 2),
      F (Real.cos φ • (Real.cos θ • e₁ + Real.sin θ • e₂)) *
        (((d : ℝ) - 2) * (Real.cos φ * Real.sin φ ^ (d - 3)))) = Ghat d (|θ| - γ / 2) := by
    intro θ hθ
    rw [uIcc_of_le (by linarith)] at hθ
    unfold Ghat
    refine intervalIntegral.integral_congr fun φ hφ => ?_
    rw [uIcc_of_le (by linarith)] at hφ
    have hc : 0 ≤ Real.cos φ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hφ.1], hφ.2⟩
    have hmc := maxCos_pair_circle hγ hγ' hηe hη'e h₁ h₂ h₁₂ hθ hc
    rw [aux_pc_maxCos_pair] at hmc
    simp only [F, hmc]
  rw [intervalIntegral.integral_congr hθ, integral_Ghat_abs_sub hd hγ hγ']
  have hK := (K_pos d).ne'
  have hs : Real.sin (γ / 2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  field_simp
  ring

/-- `θ({η, η′}) = (π − γ)/(2π)`. -/
theorem thetaCode_pair_eq (hd : 3 ≤ d) {η η' : E d} (hη : ‖η‖ = 1) (hη' : ‖η'‖ = 1)
    (hγ : π / 2 ≤ angle η η') (hγ' : angle η η' < π) :
    thetaCode {η, η'} = (π - angle η η') / (2 * π) := by
  have hp := Real.pi_pos
  obtain ⟨e₁, e₂, h₁, h₂, h₁₂, hηe, hη'e⟩ := exists_symmetric_frame hη hη' (by linarith) hγ'
  set γ := angle η η' with hγdef
  set L := plane2 e₁ e₂ with hLdef
  have hηL : η ∈ L := (mem_plane2_iff _ _ _).2
    ⟨Real.cos (γ / 2), -Real.sin (γ / 2), by rw [neg_smul, ← sub_eq_add_neg]; exact hηe⟩
  have hη'L : η' ∈ L := (mem_plane2_iff _ _ _).2 ⟨_, _, hη'e⟩
  have hmeas : Measurable fun x : E d => max ⟪x, η⟫ ⟪x, η'⟫ :=
    ((continuous_id.inner continuous_const).max (continuous_id.inner continuous_const)).measurable
  set F : E d → ℝ := fun x => if max ⟪x, η⟫ ⟪x, η'⟫ ≤ 0 then 1 else 0 with hFdef
  have hFm : Measurable F :=
    Measurable.ite (measurableSet_le hmeas measurable_const) measurable_const measurable_const
  have hFb : ∀ x, |F x| ≤ 1 := by
    intro x
    simp only [F]
    split_ifs <;> simp
  have hset : MeasurableSet {u : sphere (0 : E d) 1 | π / 2 ≤ alphaE {η, η'} (u : E d)} :=
    measurableSet_le measurable_const (measurable_alphaE _)
  unfold thetaCode
  rw [← integral_indicator_one hset]
  have hpt : ∀ u : sphere (0 : E d) 1,
      {u : sphere (0 : E d) 1 | π / 2 ≤ alphaE {η, η'} (u : E d)}.indicator 1 u =
        F (L.starProjection (u : E d)) := by
    intro u
    have hiff : π / 2 ≤ alphaE {η, η'} (u : E d) ↔
        max ⟪L.starProjection (u : E d), η⟫ ⟪L.starProjection (u : E d), η'⟫ ≤ 0 := by
      rw [half_pi_le_alphaE_iff_forall (Finset.insert_nonempty _ _),
        inner_starProjection_left L hηL, inner_starProjection_left L hη'L, max_le_iff]
      simp
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, F, hiff]
  simp_rw [hpt]
  rw [integral_starProjection_plane2 hd h₁ h₂ h₁₂ hFm hFb]
  set c : ℝ → ℝ := fun x => if Real.cos (x - γ / 2) ≤ 0 then 1 else 0 with hcdef
  have hθ : ∀ θ ∈ uIcc (-π) π, (∫ φ in (0 : ℝ)..(π / 2),
      F (Real.cos φ • (Real.cos θ • e₁ + Real.sin θ • e₂)) *
        (((d : ℝ) - 2) * (Real.cos φ * Real.sin φ ^ (d - 3)))) = c |θ| := by
    intro θ hθ
    rw [uIcc_of_le (by linarith)] at hθ
    have heq : EqOn (fun φ => F (Real.cos φ • (Real.cos θ • e₁ + Real.sin θ • e₂)) *
        (((d : ℝ) - 2) * (Real.cos φ * Real.sin φ ^ (d - 3))))
        (fun φ => c |θ| * (((d : ℝ) - 2) * (Real.cos φ * Real.sin φ ^ (d - 3))))
        (uIcc 0 (π / 2)) := by
      intro φ hφ
      rw [uIcc_of_le (by linarith)] at hφ
      have hc : 0 ≤ Real.cos φ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hφ.1], hφ.2⟩
      have hmc := maxCos_pair_circle hγ hγ' hηe hη'e h₁ h₂ h₁₂ hθ hc
      rw [aux_pc_maxCos_pair] at hmc
      simp only [F, c, hmc]
      rcases hc.eq_or_lt with h0 | h0
      · rw [← h0]
        simp
      · by_cases hC : Real.cos (|θ| - γ / 2) ≤ 0
        · rw [ite_eq_left (mul_nonpos_of_nonneg_of_nonpos h0.le hC), ite_eq_left hC]
        · rw [ite_eq_right (not_le.2 (mul_pos h0 (not_le.1 hC))), ite_eq_right hC]
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const_mul,
      aux_pc_weight hd, mul_one]
  rw [intervalIntegral.integral_congr hθ]
  have hcm : Measurable c :=
    Measurable.ite (measurableSet_le (by fun_prop) measurable_const) measurable_const
      measurable_const
  have hcb : ∀ x, |c x| ≤ 1 := by
    intro x
    simp only [c]
    split_ifs <;> simp
  rw [aux_pc_integral_abs (aux_pc_intervalIntegrable (hcm.comp measurable_abs)
    (fun x => hcb |x|) _ _)]
  set a := (π + γ) / 2 with ha
  have hii := aux_pc_intervalIntegrable hcm hcb
  rw [← intervalIntegral.integral_add_adjacent_intervals (hii 0 a) (hii a π)]
  have h0a : ∫ x in (0 : ℝ)..a, c x = 0 := by
    have hae : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Set.uIoc (0 : ℝ) a → c x = 0 := by
      have hne : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ a := by
        rw [ae_iff]
        simp
      filter_upwards [hne] with x hxa hx
      rw [uIoc_of_le (by linarith)] at hx
      have hlt : x < a := lt_of_le_of_ne hx.2 hxa
      have hpos : 0 < Real.cos (x - γ / 2) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1], by linarith⟩
      simp only [c, ite_eq_right (not_le.2 hpos)]
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_zero]
  have haπ : ∫ x in a..π, c x = π - a := by
    have heq : EqOn c (fun _ => 1) (uIcc a π) := by
      intro x hx
      rw [uIcc_of_le (by linarith)] at hx
      simp only [c]
      rw [ite_eq_left (Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [hx.1])
        (by linarith [hx.2]))]
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const, smul_eq_mul,
      mul_one]
  rw [h0a, haπ, ha]
  field_simp
  ring

/-! ### The two-claimant closed form -/

/-- **The two-claimant closed form, the identity** (every `d ≥ 3`):
binder-identical to `KeyProp.lean`'s `pair_rung_closed`, which is this theorem. -/
theorem pair_rung_closed_aux (hd : 3 ≤ d) {η η' : E d} (hη : ‖η‖ = 1) (hη' : ‖η'‖ = 1)
    (h1 : π / 2 ≤ angle η η') :
    Mnear d {η, η'} 2 = gamma2Closed d (angle η η') := by
  rcases (angle_le_pi η η').lt_or_eq with hlt | heq
  · unfold Mnear
    rw [integral_wKernel_pair hd hη hη' h1 hlt, thetaCode_pair_eq hd hη hη' h1 hlt]
    unfold gamma2Closed
    have hK := (K_pos d).ne'
    have hp := Real.pi_pos.ne'
    field_simp
    ring
  · rw [heq, gamma2Closed_pi]
    exact Mnear_pair_antipodal hd hη hη' heq

end Sausage
