module

public import SausageLean.PairClosed

@[expose] public section

/-!
# The rank-2 reduction of the pair bound on the ACUTE side, `γ ∈ (0°, 90°]`

`PairClosed.lean` proves the
reduction of `𝔐({η, η′}, 2)` to the one-variable kernel `Ĝ` for `γ ∈ [90°, 180°)` and closes it
there in closed form (`Ĝ = csc²` on `[45°, 90°)`). The certificate for `Γ₂ > 0` needs the
same reduction for `γ ∈ [γ₀, 90°]`, where `γ/2 < 45°` and `∫_0^{γ/2} Ĝ` is not closed-form (it is
what the kernel integrates numerically, `GhatClosed.lean`).

Every proof here is a transcription of its `PairClosed.lean` counterpart with the hypothesis
`π/2 ≤ γ` weakened; `π/2 ≤ γ` is used there only in `integral_Ghat_abs_sub` (through
`Ghat_eq_csc_sq` on `[γ/2, π/2)`). Private lemmas of `PairClosed.lean` (`aux_pc_maxCos_pair`,
`aux_pc_alphaE_pair`, `aux_pc_abs_wKernel_le`, `aux_pc_integral_abs`,
`aux_pc_intervalIntegrable`, `aux_pc_weight`) are private there, so those needed are copied here.

* `maxCos_pair_circle_acute`: as `maxCos_pair_circle`, for every `γ ∈ (0, π)` (its proof uses
  `hγ` only for `0 < sin(γ/2)`).
* `thetaCode_pair_eq_acute`: as `thetaCode_pair_eq`, for `γ ∈ (0, π)` (the set
  `{x ∈ [0, π] : cos(x − γ/2) ≤ 0} = [(π + γ)/2, π]` needs only `0 < γ < π`).
* `integral_Ghat_abs_sub_acute`: `∫_{−π}^{π} Ĝ(|θ| − γ/2) dθ = 2 ∫_0^{γ/2} Ĝ + 2π/K_d + (π − γ)`
  for `γ ∈ (0, π/2]`: as `integral_Ghat_abs_sub` up to the point where `∫_{−γ/2}^{π−γ/2} Ĝ` is
  split as `∫_{−γ/2}^0 + ∫_0^{π/2} + ∫_{π/2}^{π−γ/2}`; the first is `∫_0^{γ/2} Ĝ` by `Ghat_neg`,
  the second is `π/K_d` (`integral_Ghat_half_pi`), the third is `(π − γ)/2` (`Ghat_eq_one` on
  `[π/2, π − γ/2] ⊆ [π/2, 3π/2]`). No `csc²` step.
* `integral_wKernel_pair_acute`: as `integral_wKernel_pair` with the acute integral.
* `Mnear_pair_acute`: `𝔐({η, η′}, 2) = (K_d/π) ∫_0^{γ/2} Ĝ − γ/π` — unfold `Mnear`, substitute
  the two integrals, `field_simp; ring`.
* `angle_pos_of_unit_ne`: two distinct unit vectors have `0 < ∠(η, η′)` (`angle = 0` forces
  `⟪η, η′⟫ = 1 = ‖η‖‖η′‖`, hence `η = η′` by the equality case of Cauchy–Schwarz:
  `inner_eq_norm_mul_iff_real` / `InnerProductGeometry.angle_eq_zero_iff` or `norm_sub_sq_real`).
-/

open MeasureTheory Metric Set InnerProductGeometry
open scoped RealInnerProductSpace Real ENNReal

noncomputable section

namespace Sausage.Cert1D

open Sausage

variable {d : ℕ}

/-! ### Private helpers (copies of `PairClosed.lean`'s private lemmas) -/

/-- For a pair, `maxCos {η, η'} u = max ⟨u, η⟩ ⟨u, η'⟩`. -/
private lemma aux_pa_maxCos_pair (η η' u : E d) :
    maxCos {η, η'} u = max ⟪u, η⟫ ⟪u, η'⟫ := by
  classical
  simp only [maxCos, Finset.insert_nonempty, dite_true]
  rw [Finset.sup'_insert (H := Finset.singleton_nonempty η'), Finset.sup'_singleton]

/-- `|w_2(x)^d| ≤ √2^d` on `[0, π]`. -/
private lemma aux_pa_abs_wKernel_le {x : ℝ} (hx0 : 0 ≤ x) (hxπ : x ≤ π) :
    |wKernel d 2 x| ≤ Real.sqrt 2 ^ d := by
  have h1 := one_le_wRad (L := 2) le_rfl hx0 hxπ
  have h2 := wRad_le_sqrt_two (L := 2) hx0
  unfold wKernel
  rw [abs_pow, abs_of_nonneg (by linarith)]
  exact pow_le_pow_left₀ (by linarith) h2 d

/-- `∫_{−π}^{π} f(|θ|) dθ = 2 ∫_0^π f`. -/
private lemma aux_pa_integral_abs {f : ℝ → ℝ}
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
private lemma aux_pa_intervalIntegrable {g : ℝ → ℝ} (hg : Measurable g) {M : ℝ}
    (hM : ∀ x, |g x| ≤ M) (a b : ℝ) : IntervalIntegrable g volume a b := by
  refine (intervalIntegrable_const (c := M)).mono_fun hg.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  simp only [Real.norm_eq_abs]
  exact (hM x).trans (le_abs_self M)

/-- `∫_0^{π/2} (d − 2) cos φ sin^{d−3}φ dφ = 1` (`d ≥ 3`; antiderivative `sin^{d−2}`). -/
private lemma aux_pa_weight (hd : 3 ≤ d) :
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

/-- Two distinct unit vectors are at a positive angle. -/
theorem angle_pos_of_unit_ne {η η' : E d} (hη : ‖η‖ = 1) (hη' : ‖η'‖ = 1) (hne : η ≠ η') :
    0 < angle η η' := by
  rcases (angle_nonneg η η').lt_or_eq with h | h
  · exact h
  · exfalso
    obtain ⟨-, r, hr, hy⟩ := angle_eq_zero_iff.1 h.symm
    have hr1 : r = 1 := by
      rw [hy, norm_smul, hη, mul_one, Real.norm_eq_abs, abs_of_pos hr] at hη'
      exact hη'
    rw [hr1, one_smul] at hy
    exact hne hy.symm

/-- On the circle of the symmetric frame, `max(⟨t v_θ, η⟩, ⟨t v_θ, η′⟩) = t cos(|θ| − γ/2)` for
`t ≥ 0`, `θ ∈ [−π, π]` and every `γ ∈ (0, π)` (`PairClosed.lean`'s `maxCos_pair_circle` without
`π/2 ≤ γ`). -/
theorem maxCos_pair_circle_acute {η η' : E d} {e₁ e₂ : E d} {γ : ℝ} (hγ : 0 < γ) (hγ' : γ < π)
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
  rw [aux_pa_maxCos_pair, hi1, hi2, ← mul_max_of_nonneg _ _ ht, hrhs]
  congr 1
  rcases le_total 0 B with hB | hB
  · rw [abs_of_nonneg hB, max_eq_right (by linarith)]
  · rw [abs_of_nonpos hB, max_eq_left (by linarith)]
    ring

/-- `θ({η, η′}) = (π − γ)/(2π)` for every `γ ∈ (0, π)`. -/
theorem thetaCode_pair_eq_acute (hd : 3 ≤ d) {η η' : E d} (hη : ‖η‖ = 1) (hη' : ‖η'‖ = 1)
    (hγ : 0 < angle η η') (hγ' : angle η η' < π) :
    thetaCode {η, η'} = (π - angle η η') / (2 * π) := by
  have hp := Real.pi_pos
  obtain ⟨e₁, e₂, h₁, h₂, h₁₂, hηe, hη'e⟩ := exists_symmetric_frame hη hη' hγ hγ'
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
      have hmc := maxCos_pair_circle_acute hγ hγ' hηe hη'e h₁ h₂ h₁₂ hθ hc
      rw [aux_pa_maxCos_pair] at hmc
      simp only [F, c, hmc]
      rcases hc.eq_or_lt with h0 | h0
      · rw [← h0]
        simp
      · by_cases hC : Real.cos (|θ| - γ / 2) ≤ 0
        · rw [ite_eq_left (mul_nonpos_of_nonneg_of_nonpos h0.le hC), ite_eq_left hC]
        · rw [ite_eq_right (not_le.2 (mul_pos h0 (not_le.1 hC))), ite_eq_right hC]
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const_mul,
      aux_pa_weight hd, mul_one]
  rw [intervalIntegral.integral_congr hθ]
  have hcm : Measurable c :=
    Measurable.ite (measurableSet_le (by fun_prop) measurable_const) measurable_const
      measurable_const
  have hcb : ∀ x, |c x| ≤ 1 := by
    intro x
    simp only [c]
    split_ifs <;> simp
  rw [aux_pa_integral_abs (aux_pa_intervalIntegrable (hcm.comp measurable_abs)
    (fun x => hcb |x|) _ _)]
  set a := (π + γ) / 2 with ha
  have hii := aux_pa_intervalIntegrable hcm hcb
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

/-- `∫_{−π}^{π} Ĝ(|θ| − γ/2) dθ = 2 ∫_0^{γ/2} Ĝ + 2π/K_d + (π − γ)` for `γ ∈ (0, π/2]`. -/
theorem integral_Ghat_abs_sub_acute (hd : 3 ≤ d) {γ : ℝ} (hγ : 0 < γ) (hγ' : γ ≤ π / 2) :
    ∫ θ in (-π)..π, Ghat d (|θ| - γ / 2) =
      2 * (∫ m in (0 : ℝ)..(γ / 2), Ghat d m) + 2 * π / K d + (π - γ) := by
  have hp := Real.pi_pos
  have hc := continuous_Ghat hd
  have hii : ∀ a b : ℝ, IntervalIntegrable (Ghat d) volume a b :=
    fun a b => hc.intervalIntegrable a b
  have hcont : Continuous fun θ : ℝ => Ghat d (|θ| - γ / 2) :=
    hc.comp (f := fun θ : ℝ => |θ| - γ / 2) (by fun_prop)
  have habs : ∫ θ in (-π)..π, Ghat d (|θ| - γ / 2) = 2 * ∫ θ in (0 : ℝ)..π, Ghat d (θ - γ / 2) :=
    aux_pa_integral_abs (f := fun θ => Ghat d (θ - γ / 2)) (hcont.intervalIntegrable _ _)
  rw [habs, intervalIntegral.integral_comp_sub_right (fun x => Ghat d x) (γ / 2), zero_sub,
    ← intervalIntegral.integral_add_adjacent_intervals (hii (-(γ / 2)) 0) (hii 0 (π - γ / 2)),
    ← intervalIntegral.integral_add_adjacent_intervals (hii 0 (π / 2)) (hii (π / 2) (π - γ / 2))]
  have hA : ∫ x in -(γ / 2)..0, Ghat d x = ∫ x in (0 : ℝ)..γ / 2, Ghat d x := by
    have := intervalIntegral.integral_comp_neg (a := 0) (b := γ / 2) (Ghat d)
    simp only [Ghat_neg, neg_zero] at this
    exact this.symm
  have hone : ∫ x in π / 2..π - γ / 2, Ghat d x = π / 2 - γ / 2 := by
    have heq : EqOn (Ghat d) (fun _ => 1) (uIcc (π / 2) (π - γ / 2)) := by
      intro x hx
      rw [uIcc_of_le (by linarith)] at hx
      exact Ghat_eq_one hd hx.1 (by linarith [hx.2])
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const, smul_eq_mul,
      mul_one]
    ring
  rw [hA, hone, integral_Ghat_half_pi hd]
  ring

/-- The kernel integral of a non-degenerate acute pair, `γ ∈ (0, π/2]`. -/
theorem integral_wKernel_pair_acute (hd : 3 ≤ d) {η η' : E d} (hη : ‖η‖ = 1) (hη' : ‖η'‖ = 1)
    (hγ : 0 < angle η η') (hγ' : angle η η' ≤ π / 2) :
    ∫ u, wKernel d 2 (alphaE {η, η'} (u : E d)) ∂(omega d) =
      ((∫ m in (0 : ℝ)..(angle η η' / 2), Ghat d m) + π / K d + (π - angle η η') / 2) / π := by
  have hp := Real.pi_pos
  have hγπ : angle η η' < π := by linarith
  obtain ⟨e₁, e₂, h₁, h₂, h₁₂, hηe, hη'e⟩ := exists_symmetric_frame hη hη' hγ hγπ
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
    fun x => aux_pa_abs_wKernel_le (Real.arccos_nonneg _) (Real.arccos_le_pi _)
  have hE : ∀ x ∈ ({η, η'} : Finset (E d)), ‖x‖ = 1 := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hpt : ∀ u : sphere (0 : E d) 1,
      wKernel d 2 (alphaE {η, η'} (u : E d)) = F (L.starProjection (u : E d)) := by
    intro u
    rw [alphaE_eq_arccos_maxCos hE (Finset.insert_nonempty _ _) (norm_eq_of_mem_sphere u),
      aux_pa_maxCos_pair]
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
    have hmc := maxCos_pair_circle_acute hγ hγπ hηe hη'e h₁ h₂ h₁₂ hθ hc
    rw [aux_pa_maxCos_pair] at hmc
    simp only [F, hmc]
  rw [intervalIntegral.integral_congr hθ, integral_Ghat_abs_sub_acute hd hγ hγ']
  have hK := (K_pos d).ne'
  field_simp

/-- **The rank-2 reduction on the acute side**: `𝔐({η, η′}, 2) = (K_d/π) ∫_0^{γ/2} Ĝ − γ/π` for
`γ ∈ (0, π/2]`, `d ≥ 3`. -/
theorem Mnear_pair_acute (hd : 3 ≤ d) {η η' : E d} (hη : ‖η‖ = 1) (hη' : ‖η'‖ = 1)
    (hγ : 0 < angle η η') (hγ' : angle η η' ≤ π / 2) :
    Mnear d {η, η'} 2 =
      K d / π * (∫ m in (0 : ℝ)..(angle η η' / 2), Ghat d m) - angle η η' / π := by
  have hp := Real.pi_pos
  unfold Mnear
  rw [integral_wKernel_pair_acute hd hη hη' hγ hγ',
    thetaCode_pair_eq_acute hd hη hη' hγ (by linarith)]
  have hK := (K_pos d).ne'
  field_simp
  ring

#print axioms angle_pos_of_unit_ne
#print axioms maxCos_pair_circle_acute
#print axioms thetaCode_pair_eq_acute
#print axioms integral_Ghat_abs_sub_acute
#print axioms integral_wKernel_pair_acute
#print axioms Mnear_pair_acute

end Sausage.Cert1D
