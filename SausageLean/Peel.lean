module

public import SausageLean.FarRay

@[expose] public section

/-!
# Far claimants peel off

The objects (`Mcap`, `Mnear`, `routeRad`, `wRad`) are in `Kernel.lean`. This file states:

* **Far-claimant monotonicity** `far_monotone`: for a claimant list `B` with
  norms `≥ 2` and `f` with `L_f ≥ 2√2`, `M_cap(B ∪ {f}) ≥ M_cap(B)`; its one numerical
  input is `Ψ₁^{(d)} ≥ 0` on `[0, π/2]`, carried as a
  hypothesis so that the `d`-free reduction and the bound `Ψ₁ ≥ 0` (`AllD.Psi1_nonneg`, every
  `d ≥ 4`) are separate declarations. **F-STRICT** `far_strict`:
  strict when `θ(B) > 0` and the cut `P_B ∩ {⟨u, η_f⟩ > 0}` has positive measure, which is
  written as `θ(B ∪ {f}) < θ(B)` (equivalent to `η_f ∉ cone(η_B)`).
* **Reduction to the near code** `reduction_to_near`:
  `μ_i ≥ M_cap(𝒴_i) ≥ M_cap(𝒴_i^<) ≥ 𝔐(E_i, L_min)`. The first link is Proposition floor
  (the capsule and the walls, no packing beyond `L_j ≥ 2`); the second is far-claimant
  monotonicity claimant by claimant; the third is the corrected last rung (with the
  length-aware kernel `w_{L_min}`, not the norm-free one).
* **Low near arity**: `k = 0` (every claimant far) ⟹ `μ_i > 0`; `k = 1` with a far claimant ⟹
  `μ_i > 0` (F-STRICT at the base `{y₁}`); `k = 1` without far claimants is the END cell.
* **The pointwise near-kernel floor** `mu_ge_near_kernel`: the pointwise floor
  `ρ_i ≥ wRad(L_min, α_{E_i})` (wall floor (ii)) gives
  `μ_i ≥ K_d ∫ w_{L_min}(α_{E_i}) dω − 2 + (2 − K_d) θ_i` directly.
  The form `μ_i ≥ 𝔐(E_i, L_min)`, i.e. with `θ(E_i)` in place of `θ_i`, does not follow
  pointwise, since `θ(E_i) ≥ θ_i` (a far claimant can cut the near polar cone) — it is the
  reduction to the near code, which needs far-claimant monotonicity. The `θ_i`-form proved here
  is what a `c = 1` row needs (`∫ w dG ≥ T_d` gives `μ_i ≥ 2ε + (2 − K_d) θ_i ≥ 0`), so
  far-claimant monotonicity is needed only at `k ≤ 3` and on the tree cells.
-/

open MeasureTheory Metric Set InnerProductGeometry
open scoped RealInnerProductSpace Real

noncomputable section

namespace Sausage

/-! ### Far-claimant monotonicity and F-STRICT -/

/-! ### The per-ray bound and its integration. The pointwise objects are in `FarRay.lean`. -/

section FarAssembly

variable {d : ℕ}

/-! #### Private helpers -/

private lemma aux_far_abs_sin_pow_le (n : ℕ) (x : ℝ) : |Real.sin x ^ n| ≤ 1 := by
  rw [abs_pow]
  exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one x)

private lemma aux_far_sin_pow_nonneg (n : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hxπ : x ≤ π) :
    0 ≤ Real.sin x ^ n :=
  pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hx0 hxπ) n

private lemma aux_far_abs_mul_sin_le {a M : ℝ} (h : |a| ≤ M) (n : ℕ) (x : ℝ) :
    |a * Real.sin x ^ n| ≤ M := by
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (aux_far_abs_sin_pow_le n x)).trans h

/-- Interval integrability of a measurable function bounded on the open interval. -/
private lemma aux_far_intervalIntegrable {g : ℝ → ℝ} (hg : Measurable g) {a b M : ℝ}
    (hab : a ≤ b) (hM : ∀ x ∈ Ioo a b, |g x| ≤ M) : IntervalIntegrable g volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
  exact Measure.integrableOn_of_bounded measure_Ioo_lt_top.ne hg.aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx => by
      rw [Real.norm_eq_abs]; exact hM x hx)

private lemma aux_far_ray_facts {c f : E d} (hfc : f ≠ c) (w : sphere (0 : (ℝ ∙ dir c f)ᗮ) 1) :
    ‖dir c f‖ = 1 ∧ ‖(w : E d)‖ = 1 ∧ ⟪dir c f, (w : E d)⟫ = 0 :=
  ⟨norm_dir hfc, by rw [Submodule.norm_coe]; exact norm_eq_of_mem_sphere w,
    inner_orthogonal_singleton (w : (ℝ ∙ dir c f)ᗮ)⟩

private lemma aux_far_measurable_fcap (d : ℕ) : Measurable (fcap d) := by
  unfold fcap
  exact (measurable_const.mul (measurable_cscCap.pow_const d)).sub measurable_const

private lemma aux_far_measurable_gcap (d : ℕ) (a : ℝ) : Measurable fun x => gcap d x (a + x) := by
  have hsec : Measurable secCap := Measurable.ite measurableSet_Iio
    ((measurable_const.div Real.measurable_cos).min measurable_const) measurable_const
  have hp : Measurable fun x : ℝ => a + x := measurable_const.add measurable_id
  unfold gcap
  exact measurable_const.mul ((((hsec.comp hp).min measurable_cscCap).pow_const d).sub
    (((measurable_wRad 2).comp hp).pow_const d))

/-- `|f_cap| ≤ K_d √2^d + 2` on `[0, π]`. -/
private lemma aux_far_abs_fcap_le (d : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hxπ : x ≤ π) :
    |fcap d x| ≤ K d * Real.sqrt 2 ^ d + 2 := by
  have h1 := one_le_cscCap hx0 hxπ
  have h2 := cscCap_le_sqrt_two x
  have hp : 0 ≤ cscCap x ^ d := pow_nonneg (by linarith) d
  have hq : cscCap x ^ d ≤ Real.sqrt 2 ^ d := pow_le_pow_left₀ (by linarith) h2 d
  have hK := K_pos d
  unfold fcap
  rw [abs_le]
  constructor <;> nlinarith

/-- Off the cut, below `90°`, the gain along the ray is non-negative (`csc` of the smaller angle
`min(x, φ_Q)` is the larger). This is `rayDelta_nonneg` with the off-cut hypothesis `hφ`. -/
private lemma aux_far_rayDelta_nonneg_off_cut (c : E d) (Q : Finset (E d)) {f : E d}
    (hf : 2 * Real.sqrt 2 ≤ dist f c) (hfc : f ≠ c) (w : sphere (0 : (ℝ ∙ dir c f)ᗮ) 1) {x : ℝ}
    (hφ : rayAngle c Q (dir c f) (w : E d) x < π / 2) :
    0 ≤ rayDelta d c Q hfc w x := by
  have hφ' : alphaE (dirs c Q) (geod (dir c f) (w : E d) x) < π / 2 := hφ
  have hsQ : 0 < maxCos (dirs c Q) (geod (dir c f) (w : E d) x) := by
    by_contra h
    exact absurd ((half_pi_le_alphaE_iff _ _).2 (not_lt.1 h)) (not_le.2 hφ')
  have hsF : 0 < maxCos (dirs c (insert f Q)) (geod (dir c f) (w : E d) x) := by
    simp only [dirs, Finset.image_insert]
    exact (maxCos_insert_pos_iff _ _ _).2 (Or.inr hsQ)
  have hcsc : cscCap (alphaE (dirs c Q) (geod (dir c f) (w : E d) x)) ≤
      cscCap (min (angle (geod (dir c f) (w : E d) x) (dir c f))
        (alphaE (dirs c Q) (geod (dir c f) (w : E d) x))) := by
    have h0 : 0 ≤ min (angle (geod (dir c f) (w : E d) x) (dir c f))
        (alphaE (dirs c Q) (geod (dir c f) (w : E d) x)) :=
      le_min (angle_nonneg _ _) (alphaE_nonneg _ _)
    exact cscCap_antitoneOn ⟨h0, (min_le_right _ _).trans hφ'.le⟩
      ⟨alphaE_nonneg _ _, hφ'.le⟩ (min_le_right _ _)
  have hr : routeRad c Q (geod (dir c f) (w : E d) x) ≤
      routeRad c (insert f Q) (geod (dir c f) (w : E d) x) := by
    rw [routeRad_insert_far hf]
    unfold routeRad
    exact min_le_min_left _ hcsc
  have hpow := pow_le_pow_left₀ (routeRad_nonneg c Q _) hr d
  have hK := K_pos d
  unfold rayDelta capIntegrand
  simp only [coe_geodPolar, hsF, hsQ, ↓reduceIte]
  nlinarith

/-- `|capIntegrand(Q ∪ {f}) − capIntegrand(Q)| ≤ 2 (K_d √2^d + 2)`. -/
private lemma aux_far_abs_capIntegrand_sub_le (c : E d) (Q : Finset (E d)) (f : E d)
    (u : sphere (0 : E d) 1) :
    |capIntegrand d c (insert f Q) u - capIntegrand d c Q u| ≤ 2 * (K d * Real.sqrt 2 ^ d + 2) := by
  have h1 := abs_capIntegrand_le c (insert f Q) u
  have h2 := abs_capIntegrand_le c Q u
  exact (abs_sub _ _).trans (by linarith)

/-- `A(x₁) = ∫_0^{x₁} g_cap(x, π/2 − x₁ + x) sin^{d−2}x dx`, the first summand of `Ψ₁(x₁)`. -/
private def aux_far_A (d : ℕ) (x₁ : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..x₁, gcap d x (π / 2 - x₁ + x) * Real.sin x ^ (d - 2)

/-- `B(S, x₁) = ∫_{x₁}^{π/2} 1_S f_cap sin^{d−2}`, the cut's contribution. -/
private def aux_far_B (d : ℕ) (S : Set ℝ) (x₁ : ℝ) : ℝ :=
  ∫ x in x₁..(π / 2), S.indicator (fcap d) x * Real.sin x ^ (d - 2)

private lemma aux_far_Psi1_eq (d : ℕ) (x₁ : ℝ) :
    Psi1 d x₁ = aux_far_A d x₁ + ∫ x in x₁..(π / 2), fcap d x * Real.sin x ^ (d - 2) := rfl

private lemma aux_far_A_nonneg (d : ℕ) {x₁ : ℝ} (h0 : 0 ≤ x₁) (h1 : x₁ ≤ π / 2) :
    0 ≤ aux_far_A d x₁ := by
  unfold aux_far_A
  refine intervalIntegral.integral_nonneg h0 fun x hx => ?_
  exact mul_nonneg (gcap_nonneg d hx.1 (by linarith [hx.2]) (by linarith [hx.2]))
    (aux_far_sin_pow_nonneg _ hx.1 (by linarith [hx.2, Real.pi_pos]))

private lemma aux_far_B_integrable (d : ℕ) {S : Set ℝ} (hS : MeasurableSet S) {x₁ : ℝ}
    (h0 : 0 ≤ x₁) (h1 : x₁ ≤ π / 2) :
    IntervalIntegrable (fun x => S.indicator (fcap d) x * Real.sin x ^ (d - 2)) volume x₁
      (π / 2) := by
  refine aux_far_intervalIntegrable
    (((aux_far_measurable_fcap d).indicator hS).mul (Real.continuous_sin.pow _).measurable) h1
    (M := K d * Real.sqrt 2 ^ d + 2) fun x hx => aux_far_abs_mul_sin_le ?_ _ _
  have hM := aux_far_abs_fcap_le d (x := x) (by linarith [hx.1]) (by linarith [hx.2, Real.pi_pos])
  by_cases hxS : x ∈ S
  · rwa [indicator_of_mem hxS]
  · rw [indicator_of_notMem hxS, abs_zero]
    exact (abs_nonneg _).trans hM

private lemma aux_far_fcap_integrable (d : ℕ) {x₁ : ℝ} (h0 : 0 ≤ x₁) (h1 : x₁ ≤ π / 2) :
    IntervalIntegrable (fun x => fcap d x * Real.sin x ^ (d - 2)) volume x₁ (π / 2) :=
  aux_far_intervalIntegrable
    ((aux_far_measurable_fcap d).mul (Real.continuous_sin.pow _).measurable) h1
    (M := K d * Real.sqrt 2 ^ d + 2) fun x hx => aux_far_abs_mul_sin_le
      (aux_far_abs_fcap_le d (by linarith [hx.1]) (by linarith [hx.2, Real.pi_pos])) _ _

/-- The lower bound `A(x₁) + B(S, x₁) ≤ ∫_0^π Δ sin^{d−2}` on a ray with a nonempty cut. -/
private lemma aux_far_ray_lower (c : E d) (Q : Finset (E d)) (hQ : ∀ b ∈ Q, 2 ≤ dist b c)
    {f : E d} (hf : 2 * Real.sqrt 2 ≤ dist f c) (hfc : f ≠ c)
    (w : sphere (0 : (ℝ ∙ dir c f)ᗮ) 1) (hne : (rayCut c Q (dir c f) (w : E d)).Nonempty) :
    aux_far_A d (sInf (rayCut c Q (dir c f) (w : E d))) +
        aux_far_B d (rayCut c Q (dir c f) (w : E d)) (sInf (rayCut c Q (dir c f) (w : E d))) ≤
      ∫ x in (0 : ℝ)..π, rayDelta d c Q hfc w x * Real.sin x ^ (d - 2) := by
  obtain ⟨hη, hw, hηw⟩ := aux_far_ray_facts hfc w
  have hx₁S := csInf_mem_rayCut c Q (dir c f) (w : E d) hne
  set S := rayCut c Q (dir c f) (w : E d) with hSdef
  set x₁ := sInf S with hx₁def
  have hx₁0 : 0 ≤ x₁ := hx₁S.1.1
  have hx₁π : x₁ < π / 2 := hx₁S.1.2
  have hφx₁ : π / 2 ≤ rayAngle c Q (dir c f) (w : E d) x₁ := hx₁S.2
  have hbdd : BddBelow S := ⟨0, fun y hy => hy.1.1⟩
  have hpi : π / 2 ≤ π := by linarith [Real.pi_pos]
  set M := 2 * (K d * Real.sqrt 2 ^ d + 2) with hMdef
  set g : ℝ → ℝ := fun x => rayDelta d c Q hfc w x * Real.sin x ^ (d - 2) with hg
  have hgm : Measurable g :=
    (measurable_rayDelta c Q hfc w).mul (Real.continuous_sin.pow _).measurable
  have hgM : ∀ x, |g x| ≤ M := fun x => aux_far_abs_mul_sin_le (abs_rayDelta_le c Q hfc w x) _ _
  have hgI : ∀ a b : ℝ, a ≤ b → IntervalIntegrable g volume a b := fun a b hab =>
    aux_far_intervalIntegrable hgm hab fun x _ => hgM x
  rw [← intervalIntegral.integral_add_adjacent_intervals (hgI 0 x₁ hx₁0)
      (hgI x₁ π (by linarith)),
    ← intervalIntegral.integral_add_adjacent_intervals (hgI x₁ (π / 2) hx₁π.le)
      (hgI (π / 2) π hpi)]
  have h3 : 0 ≤ ∫ x in (π / 2)..π, g x := intervalIntegral.integral_nonneg hpi fun x hx => by
    simp only [hg]
    rw [rayDelta_eq_zero_of_half_pi_le c Q hf hfc w hx.1 hx.2, zero_mul]
  -- the first piece: `g_cap(x, π/2 − x₁ + x) ≤ Δ(x)` on `(0, x₁)`
  have hA : ∀ x ∈ Ioo 0 x₁, 0 ≤ gcap d x (π / 2 - x₁ + x) * Real.sin x ^ (d - 2) ∧
      gcap d x (π / 2 - x₁ + x) * Real.sin x ^ (d - 2) ≤ g x := by
    intro x hx
    have hs := aux_far_sin_pow_nonneg (d - 2) hx.1.le (by linarith [hx.2])
    have hxS : x ∉ S := fun h => absurd (csInf_le hbdd h) (not_le.2 hx.2)
    have hxI : x ∈ Ico 0 (π / 2) := ⟨hx.1.le, by linarith [hx.2]⟩
    have hφ : rayAngle c Q (dir c f) (w : E d) x < π / 2 := by
      by_contra h
      exact hxS ⟨hxI, not_lt.1 h⟩
    have hlip := rayAngle_le_add c Q hη hw hηw (x := x₁) (y := x)
      ⟨hx₁0, by linarith⟩ ⟨hx.1.le, by linarith [hx.2]⟩
    rw [abs_of_pos (by linarith [hx.2])] at hlip
    have hp1 : x ≤ π / 2 - x₁ + x := by linarith
    have hp2 : π / 2 - x₁ + x ≤ rayAngle c Q (dir c f) (w : E d) x := by linarith
    have hxφ : x < rayAngle c Q (dir c f) (w : E d) x := by linarith
    refine ⟨mul_nonneg (gcap_nonneg d hx.1.le hp1 (by linarith [hx.2])) hs, ?_⟩
    exact mul_le_mul_of_nonneg_right ((gcap_mono_p d hx.1.le hp1 hp2 hφ.le).trans
      (gcap_le_rayDelta c Q hQ hf hfc w hxI hxφ hφ)) hs
  have hAI : IntervalIntegrable (fun x => gcap d x (π / 2 - x₁ + x) * Real.sin x ^ (d - 2))
      volume 0 x₁ :=
    aux_far_intervalIntegrable ((aux_far_measurable_gcap d (π / 2 - x₁)).mul
      (Real.continuous_sin.pow _).measurable) hx₁0 (M := M) fun x hx => by
        show |gcap d x (π / 2 - x₁ + x) * Real.sin x ^ (d - 2)| ≤ M
        rw [abs_of_nonneg (hA x hx).1]
        exact (hA x hx).2.trans ((le_abs_self _).trans (hgM x))
  have h1 : aux_far_A d x₁ ≤ ∫ x in (0 : ℝ)..x₁, g x :=
    intervalIntegral.integral_mono_on_of_le_Ioo hx₁0 hAI (hgI 0 x₁ hx₁0)
      fun x hx => (hA x hx).2
  -- the second piece: `1_S f_cap ≤ Δ` on `(x₁, π/2)`
  have h2 : aux_far_B d S x₁ ≤ ∫ x in x₁..(π / 2), g x := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo hx₁π.le
      (aux_far_B_integrable d (measurableSet_rayCut c Q _ _) hx₁0 hx₁π.le)
      (hgI x₁ (π / 2) hx₁π.le) fun x hx => ?_
    simp only [hg]
    by_cases hxS : x ∈ S
    · rw [indicator_of_mem hxS, rayDelta_eq_fcap_of_mem_rayCut c Q hf hfc w hxS]
    · rw [indicator_of_notMem hxS, zero_mul]
      have hxI : x ∈ Ico 0 (π / 2) := ⟨by linarith [hx.1], hx.2⟩
      have hφ : rayAngle c Q (dir c f) (w : E d) x < π / 2 := by
        by_contra h
        exact hxS ⟨hxI, not_lt.1 h⟩
      exact mul_nonneg (aux_far_rayDelta_nonneg_off_cut c Q hf hfc w hφ)
        (aux_far_sin_pow_nonneg _ hxI.1 (by linarith [hx.2]))
  linarith

/-- First case of the per-ray bound: if `f_cap(y) < 0` somewhere on the cut then
`∫_{x₁}^{π/2} f_cap s ≤ B(S, x₁)` (R1: the complement of `S` in `[x₁, π/2)` lies beyond `y`). -/
private lemma aux_far_C_le_B (c : E d) (Q : Finset (E d)) {η w : E d} (hη : ‖η‖ = 1)
    (hw : ‖w‖ = 1) (hηw : ⟪η, w⟫ = 0) (hne : (rayCut c Q η w).Nonempty)
    (hy : ∃ y ∈ rayCut c Q η w, fcap d y < 0) :
    (∫ x in sInf (rayCut c Q η w)..(π / 2), fcap d x * Real.sin x ^ (d - 2)) ≤
      aux_far_B d (rayCut c Q η w) (sInf (rayCut c Q η w)) := by
  obtain ⟨y, hyS, hy0⟩ := hy
  have hx₁S := csInf_mem_rayCut c Q η w hne
  set S := rayCut c Q η w with hSdef
  set x₁ := sInf S with hx₁def
  have hx₁0 : 0 ≤ x₁ := hx₁S.1.1
  have hx₁π : x₁ < π / 2 := hx₁S.1.2
  have hbdd : BddBelow S := ⟨0, fun y hy => hy.1.1⟩
  refine intervalIntegral.integral_mono_on_of_le_Ioo hx₁π.le
    (aux_far_fcap_integrable d hx₁0 hx₁π.le)
    (aux_far_B_integrable d (measurableSet_rayCut c Q _ _) hx₁0 hx₁π.le) fun x hx => ?_
  by_cases hxS : x ∈ S
  · rw [indicator_of_mem hxS]
  · rw [indicator_of_notMem hxS, zero_mul]
    have hyx : y < x := by
      by_contra h
      exact hxS ((rayCut_ordConnected c Q hη hw hηw).out hx₁S hyS ⟨hx.1.le, not_lt.1 h⟩)
    have hfx : fcap d x ≤ fcap d y := fcap_antitoneOn d ⟨hyS.1.1, hyS.1.2.le⟩
      ⟨by linarith [hx.1], hx.2.le⟩ hyx.le
    have hs := aux_far_sin_pow_nonneg (d - 2) (x := x) (by linarith [hx.1])
      (by linarith [hx.2, Real.pi_pos])
    nlinarith

/-- Second case: `f_cap ≥ 0` on the cut gives `B(S, x₁) ≥ 0`. -/
private lemma aux_far_B_nonneg (c : E d) (Q : Finset (E d)) {η w : E d}
    (hne : (rayCut c Q η w).Nonempty) (hpos : ∀ y ∈ rayCut c Q η w, 0 ≤ fcap d y) :
    0 ≤ aux_far_B d (rayCut c Q η w) (sInf (rayCut c Q η w)) := by
  have hx₁S := csInf_mem_rayCut c Q η w hne
  unfold aux_far_B
  refine intervalIntegral.integral_nonneg hx₁S.1.2.le fun x hx => ?_
  have hs := aux_far_sin_pow_nonneg (d - 2) (x := x) (by linarith [hx.1, hx₁S.1.1])
    (by linarith [hx.2, Real.pi_pos])
  by_cases hxS : x ∈ rayCut c Q η w
  · rw [indicator_of_mem hxS]
    exact mul_nonneg (hpos x hxS) hs
  · rw [indicator_of_notMem hxS, zero_mul]

/-- Second case, strict: on a cut of positive length with `f_cap ≥ 0` on it, `B(S, x₁) > 0`
(`f_cap sin^{d−2} > 0` on `S` off `x₁`, `0` and the at most one zero of `f_cap`). -/
private lemma aux_far_B_pos (hd : 3 ≤ d) (c : E d) (Q : Finset (E d)) (η w : E d)
    (hS : 0 < volume (rayCut c Q η w)) (hpos : ∀ y ∈ rayCut c Q η w, 0 ≤ fcap d y) :
    0 < aux_far_B d (rayCut c Q η w) (sInf (rayCut c Q η w)) := by
  have hne : (rayCut c Q η w).Nonempty := nonempty_of_measure_ne_zero hS.ne'
  have hx₁S := csInf_mem_rayCut c Q η w hne
  have hSm : MeasurableSet (rayCut c Q η w) := measurableSet_rayCut c Q η w
  set S := rayCut c Q η w with hSdef
  set x₁ := sInf S with hx₁def
  have hbdd : BddBelow S := ⟨0, fun y hy => hy.1.1⟩
  set h : ℝ → ℝ := fun x => fcap d x * Real.sin x ^ (d - 2) with hhdef
  have hB : aux_far_B d S x₁ = ∫ x in Ioc x₁ (π / 2) ∩ S, h x := by
    unfold aux_far_B
    rw [intervalIntegral.integral_of_le hx₁S.1.2.le, ← setIntegral_indicator hSm]
    congr 1
    funext x
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx, indicator_of_mem hx]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, zero_mul]
  have hmeas : Measurable h :=
    (aux_far_measurable_fcap d).mul (Real.continuous_sin.pow _).measurable
  rw [hB, setIntegral_pos_iff_support_of_nonneg_ae]
  · set Z : Set ℝ := {x | x ∈ S ∧ fcap d x = 0} with hZdef
    have hZ : Z.Subsingleton := by
      have hge : ∀ x ∈ Z, x ∈ Icc (π / 4) (π / 2) := by
        intro x hx
        refine ⟨?_, hx.1.1.2.le⟩
        by_contra hlt
        exact (fcap_pos_of_le_pi_div_four (by omega) hx.1.1.1 (not_le.1 hlt).le).ne' hx.2
      intro x hx y hy
      exact (fcap_strictAntiOn (by omega)).injOn (hge x hx) (hge y hy) (hx.2.trans hy.2.symm)
    have hnull : volume (({x₁} ∪ {0}) ∪ Z) = 0 :=
      measure_union_null (measure_union_null (measure_singleton _) (measure_singleton _))
        (hZ.measure_zero _)
    have hsub : S \ (({x₁} ∪ {0}) ∪ Z) ⊆ Function.support h ∩ (Ioc x₁ (π / 2) ∩ S) := by
      rintro x ⟨hxS, hxT⟩
      have hx1 : x ≠ x₁ := fun h' => hxT (Or.inl (Or.inl h'))
      have hx0 : x ≠ 0 := fun h' => hxT (Or.inl (Or.inr h'))
      have hxZ : fcap d x ≠ 0 := fun h' => hxT (Or.inr ⟨hxS, h'⟩)
      have hlt : x₁ < x := lt_of_le_of_ne (csInf_le hbdd hxS) (Ne.symm hx1)
      have hsin : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi
        (lt_of_le_of_ne hxS.1.1 (Ne.symm hx0)) (by linarith [hxS.1.2, Real.pi_pos])
      refine ⟨?_, ⟨hlt, hxS.1.2.le⟩, hxS⟩
      rw [Function.mem_support]
      exact mul_ne_zero hxZ (pow_ne_zero _ hsin.ne')
    calc (0 : ENNReal) < volume S := hS
      _ = volume (S \ (({x₁} ∪ {0}) ∪ Z)) := (measure_sdiff_null hnull).symm
      _ ≤ _ := measure_mono hsub
  · exact ae_restrict_of_forall_mem (measurableSet_Ioc.inter hSm) fun x hx =>
      mul_nonneg (hpos x hx.2) (aux_far_sin_pow_nonneg _ hx.2.1.1
        (by linarith [hx.2.1.2, Real.pi_pos]))
  · refine Measure.integrableOn_of_bounded
      ((measure_mono inter_subset_left).trans_lt measure_Ioc_lt_top).ne
      hmeas.aestronglyMeasurable (M := K d * Real.sqrt 2 ^ d + 2)
      (ae_restrict_of_forall_mem (measurableSet_Ioc.inter hSm) fun x hx => ?_)
    rw [Real.norm_eq_abs]
    exact aux_far_abs_mul_sin_le (aux_far_abs_fcap_le d hx.2.1.1
      (by linarith [hx.2.1.2, Real.pi_pos])) _ _

/-- **The per-ray bound**: on every ray from `η_f` the weighted
gain `∫_0^π Δ(x) sin^{d−2}x dx` is non-negative. With `S` the cut and `x₁ = inf S`: `Δ = 0` beyond
`90°`; `Δ ≥ g_cap(x, π/2 − x₁ + x)` on `[0, x₁)` (R2 + `g_cap` monotone in `p`); `Δ = f_cap` on `S`;
`Δ ≥ 0` elsewhere. If some `y ∈ S` has `f_cap(y) < 0` then `f_cap ≤ 0` on `[y, π/2)`, which
contains `[x₁, π/2) ∖ S` (R1), so `∫_S f_cap s ≥ ∫_{x₁}^{π/2} f_cap s` and the total is
`≥ Ψ₁(x₁) ≥ 0`; otherwise `f_cap ≥ 0` on `S` and every piece is `≥ 0`. An empty cut gives `Δ ≥ 0`
outright. -/
theorem ray_gain_nonneg (hd : 3 ≤ d) (hΨ : ∀ x ∈ Icc (0 : ℝ) (π / 2), 0 ≤ Psi1 d x) (c : E d)
    (Q : Finset (E d)) (hQ : ∀ b ∈ Q, 2 ≤ dist b c) {f : E d} (hf : 2 * Real.sqrt 2 ≤ dist f c)
    (hfc : f ≠ c) (w : sphere (0 : (ℝ ∙ dir c f)ᗮ) 1) :
    0 ≤ ∫ x in (0 : ℝ)..π, rayDelta d c Q hfc w x * Real.sin x ^ (d - 2) := by
  rcases (rayCut c Q (dir c f) (w : E d)).eq_empty_or_nonempty with hS | hne
  · refine intervalIntegral.integral_nonneg Real.pi_pos.le fun x hx => ?_
    rcases lt_or_ge x (π / 2) with hxπ | hxπ
    · have hφ : rayAngle c Q (dir c f) (w : E d) x < π / 2 := by
        by_contra h
        have hmem : x ∈ rayCut c Q (dir c f) (w : E d) := ⟨⟨hx.1, hxπ⟩, not_lt.1 h⟩
        rw [hS] at hmem
        exact hmem
      exact mul_nonneg (aux_far_rayDelta_nonneg_off_cut c Q hf hfc w hφ)
        (aux_far_sin_pow_nonneg _ hx.1 hx.2)
    · rw [rayDelta_eq_zero_of_half_pi_le c Q hf hfc w hxπ hx.2, zero_mul]
  · obtain ⟨hη, hw, hηw⟩ := aux_far_ray_facts hfc w
    have hx₁S := csInf_mem_rayCut c Q (dir c f) (w : E d) hne
    refine le_trans ?_ (aux_far_ray_lower c Q hQ hf hfc w hne)
    have hA := aux_far_A_nonneg d hx₁S.1.1 hx₁S.1.2.le
    by_cases hy : ∃ y ∈ rayCut c Q (dir c f) (w : E d), fcap d y < 0
    · have hC := aux_far_C_le_B c Q hη hw hηw hne hy
      have hΨx := hΨ _ ⟨hx₁S.1.1, hx₁S.1.2.le⟩
      rw [aux_far_Psi1_eq] at hΨx
      linarith
    · push Not at hy
      linarith [aux_far_B_nonneg c Q hne hy]

/-- **The per-ray bound, strict**: on a ray whose cut has positive
length the gain is positive — in the first case of `ray_gain_nonneg` it is `≥ Ψ₁(x₁) > 0`
(`x₁ < π/2`); in the second `f_cap ≥ 0` on `S`, and `f_cap sin^{d−2} > 0` on `S` off the
single possible zero of `f_cap` in `[0, π/2)` (`f_cap > 0` on `[0, π/4]`, strictly decreasing on
`[π/4, π/2]`) and off `x = 0`, so `∫_S f_cap s > 0`. -/
theorem ray_gain_pos (hd : 3 ≤ d) (hΨ' : ∀ x ∈ Ico (0 : ℝ) (π / 2), 0 < Psi1 d x) (c : E d)
    (Q : Finset (E d)) (hQ : ∀ b ∈ Q, 2 ≤ dist b c) {f : E d} (hf : 2 * Real.sqrt 2 ≤ dist f c)
    (hfc : f ≠ c) (w : sphere (0 : (ℝ ∙ dir c f)ᗮ) 1)
    (hS : 0 < volume (rayCut c Q (dir c f) (w : E d))) :
    0 < ∫ x in (0 : ℝ)..π, rayDelta d c Q hfc w x * Real.sin x ^ (d - 2) := by
  have hne : (rayCut c Q (dir c f) (w : E d)).Nonempty := nonempty_of_measure_ne_zero hS.ne'
  obtain ⟨hη, hw, hηw⟩ := aux_far_ray_facts hfc w
  have hx₁S := csInf_mem_rayCut c Q (dir c f) (w : E d) hne
  refine lt_of_lt_of_le ?_ (aux_far_ray_lower c Q hQ hf hfc w hne)
  have hA := aux_far_A_nonneg d hx₁S.1.1 hx₁S.1.2.le
  by_cases hy : ∃ y ∈ rayCut c Q (dir c f) (w : E d), fcap d y < 0
  · have hC := aux_far_C_le_B c Q hη hw hηw hne hy
    have hΨx := hΨ' _ hx₁S.1
    rw [aux_far_Psi1_eq] at hΨx
    linarith
  · push Not at hy
    linarith [aux_far_B_pos hd c Q (dir c f) (w : E d) hS hy]

/-- **Polar coordinates about `η_f`**: `M_cap(Q ∪ {f}) − M_cap(Q) = ∫_{S_η} N_f(w)
ds(w)` with `N_f(w) = ∫_0^π Δ(x) sin^{d−2}x dx / ∫_0^π sin^{d−2}`. -/
theorem Mcap_insert_sub_eq (hd : 3 ≤ d) (c : E d) (Q : Finset (E d)) {f : E d} (hfc : f ≠ c) :
    Mcap d c (insert f Q) - Mcap d c Q =
      ∫ w, (∫ x in (0 : ℝ)..π, rayDelta d c Q hfc w x * Real.sin x ^ (d - 2)) /
        (∫ t in (0 : ℝ)..π, Real.sin t ^ (d - 2)) ∂(omegaOf (ℝ ∙ dir c f)ᗮ) := by
  have hd2 : 2 ≤ d := by omega
  have hF : Measurable fun u => capIntegrand d c (insert f Q) u - capIntegrand d c Q u :=
    (measurable_capIntegrand c _).sub (measurable_capIntegrand c Q)
  have hM := aux_far_abs_capIntegrand_sub_le (d := d) c Q f
  have hI : ∀ Q' : Finset (E d), Integrable (capIntegrand d c Q') (omega d) := fun Q' =>
    Integrable.of_bound (measurable_capIntegrand c Q').aestronglyMeasurable
      (K d * Real.sqrt 2 ^ d + 2) (Filter.Eventually.of_forall fun u => by
        rw [Real.norm_eq_abs]; exact abs_capIntegrand_le c Q' u)
  rw [Mcap_eq_integral_capIntegrand, Mcap_eq_integral_capIntegrand, ← integral_sub (hI _) (hI _),
    integral_geodPolar hd2 (norm_dir hfc) hF hM]
  rfl

/-- The set of rays whose cut has positive length has positive `s`-measure when the cut
`P_Q ∩ {⟨u, η_f⟩ > 0}` has positive `ω`-measure, i.e. when `θ(Q ∪ {f}) < θ(Q)` (by Fubini in
the chart about `η_f`). -/
theorem omegaOf_rayCut_pos (hd : 3 ≤ d) (c : E d) (Q : Finset (E d)) {f : E d} (hfc : f ≠ c)
    (hcut : thetaCode (dirs c (insert f Q)) < thetaCode (dirs c Q)) :
    0 < omegaOf (ℝ ∙ dir c f)ᗮ {w | 0 < volume (rayCut c Q (dir c f) (w : E d))} := by
  have hd2 : 2 ≤ d := by omega
  have hη := norm_dir hfc
  set P : Set (sphere (0 : E d) 1) := {u | π / 2 ≤ alphaE (dirs c Q) (u : E d)} with hP
  set P' : Set (sphere (0 : E d) 1) :=
    {u | π / 2 ≤ alphaE (dirs c (insert f Q)) (u : E d)} with hP'
  have hPm : MeasurableSet P := measurableSet_le measurable_const (measurable_alphaE _)
  have hP'm : MeasurableSet P' := measurableSet_le measurable_const (measurable_alphaE _)
  have hD : omega d (P \ P') ≠ 0 := by
    intro h0
    have hle : omega d P ≤ omega d P' :=
      calc omega d P ≤ omega d (P' ∪ (P \ P')) := by
            rw [union_sdiff_self]; exact measure_mono subset_union_right
        _ ≤ omega d P' + omega d (P \ P') := measure_union_le _ _
        _ = omega d P' := by rw [h0, add_zero]
    have h' : thetaCode (dirs c Q) ≤ thetaCode (dirs c (insert f Q)) :=
      ENNReal.toReal_mono (measure_ne_top _ _) hle
    linarith
  have hTm : MeasurableSet (geodPolar (dir c f) hη ⁻¹' (P \ P')) :=
    (hPm.diff hP'm).preimage (measurable_geodPolar hη)
  rw [omega_eq_map_geodPolar hd2 hη, Measure.map_apply (measurable_geodPolar hη)
    (hPm.diff hP'm), Ne, Measure.measure_prod_null hTm, Filter.EventuallyEq, ae_iff] at hD
  refine lt_of_lt_of_le (pos_iff_ne_zero.2 hD) (measure_mono fun w hw => ?_)
  obtain ⟨hw1, hw2, hηw⟩ := aux_far_ray_facts hfc w
  have hw' : angleLaw d (Prod.mk w ⁻¹' (geodPolar (dir c f) hη ⁻¹' (P \ P'))) ≠ 0 := hw
  have hvol : volume (Prod.mk w ⁻¹' (geodPolar (dir c f) hη ⁻¹' (P \ P')) ∩ Ioo 0 π) ≠ 0 := by
    intro h0
    apply hw'
    have h1 : ((volume : Measure ℝ).restrict (Ioo 0 π))
        (Prod.mk w ⁻¹' (geodPolar (dir c f) hη ⁻¹' (P \ P'))) = 0 := by
      rw [Measure.restrict_apply' measurableSet_Ioo]; exact h0
    exact withDensity_absolutelyContinuous _ _ h1
  refine lt_of_lt_of_le (pos_iff_ne_zero.2 hvol) (measure_mono ?_)
  rintro x ⟨⟨hxP, hxP'⟩, hx0, hxπ⟩
  have hxP0 : π / 2 ≤ alphaE (dirs c Q) (geod (dir c f) (w : E d) x) := hxP
  have hxP1 : ¬ π / 2 ≤ alphaE (dirs c (insert f Q)) (geod (dir c f) (w : E d) x) := hxP'
  simp only [dirs, Finset.image_insert, alphaE_insert] at hxP1
  rw [angle_geod_left hw1 hw2 hηw hx0.le hxπ.le] at hxP1
  have hx2 : x < π / 2 := by
    by_contra h
    exact hxP1 (le_min (not_lt.1 h) hxP0)
  exact ⟨⟨hx0.le, hx2⟩, hxP0⟩

end FarAssembly

/-- **Far-claimant monotonicity**: let
`d ≥ 3` be such that `Ψ₁^{(d)}(x₁) ≥ 0` for all `x₁ ∈ [0, π/2]`. Let `B = {L_j η_j}` be a finite
claimant set with all `L_j ≥ 2`, and `f = L_f η_f` with `L_f ≥ 2√2`. Then
`M_cap(B ∪ {f}) ≥ M_cap(B)`. No packing condition between `f` and `B`, no separation, no
pointedness, no facet-definingness. Ingredients: polar coordinates about `η_f`, the interval cut
(R1), the 1-Lipschitz nearest angle (R2), the per-ray bound and the collapse to `Ψ₁`. -/
theorem far_monotone {d : ℕ} (hd : 3 ≤ d) (hΨ : ∀ x ∈ Icc (0 : ℝ) (π / 2), 0 ≤ Psi1 d x)
    (c : E d) (Q : Finset (E d)) (hQ : ∀ b ∈ Q, 2 ≤ dist b c) {f : E d}
    (hf : 2 * Real.sqrt 2 ≤ dist f c) : Mcap d c Q ≤ Mcap d c (insert f Q) := by
  have hfc : f ≠ c := by
    rintro rfl
    rw [dist_self] at hf
    linarith [Real.sqrt_pos.2 (show (0 : ℝ) < 2 by norm_num)]
  rw [← sub_nonneg, Mcap_insert_sub_eq hd c Q hfc]
  exact integral_nonneg fun w =>
    div_nonneg (ray_gain_nonneg hd hΨ c Q hQ hf hfc w) (integral_sin_pow_pos d).le

/-- **F-STRICT**: with `θ(B) > 0` and a cut of
positive measure — written as `θ(B ∪ {f}) < θ(B)`, equivalent to `η_f ∉ cone{η_j}`
— `M_cap(B ∪ {f}) > M_cap(B)`, given `Ψ₁ > 0` on `[0, π/2)`. For `B = ∅` the cut
condition reads `θ({η_f}) < 1`, always true. Proved on top of the
per-ray bound. -/
theorem far_strict {d : ℕ} (hd : 3 ≤ d) (hΨ : ∀ x ∈ Ico (0 : ℝ) (π / 2), 0 < Psi1 d x)
    (c : E d) (Q : Finset (E d)) (hQ : ∀ b ∈ Q, 2 ≤ dist b c) {f : E d}
    (hf : 2 * Real.sqrt 2 ≤ dist f c) (hθ : 0 < thetaCode (dirs c Q))
    (hcut : thetaCode (dirs c (insert f Q)) < thetaCode (dirs c Q)) :
    Mcap d c Q < Mcap d c (insert f Q) := by
  have hfc : f ≠ c := by
    rintro rfl
    rw [dist_self] at hf
    linarith [Real.sqrt_pos.2 (show (0 : ℝ) < 2 by norm_num)]
  have hΨ0 : ∀ x ∈ Icc (0 : ℝ) (π / 2), 0 ≤ Psi1 d x := by
    intro x hx
    rcases hx.2.lt_or_eq with h | h
    · exact (hΨ x ⟨hx.1, h⟩).le
    · rw [h, Psi1_half_pi]
  have hη := norm_dir hfc
  have hI := integral_sin_pow_pos d
  rw [← sub_pos, Mcap_insert_sub_eq hd c Q hfc]
  have hF : Measurable fun u => capIntegrand d c (insert f Q) u - capIntegrand d c Q u :=
    (measurable_capIntegrand c _).sub (measurable_capIntegrand c Q)
  have hM := aux_far_abs_capIntegrand_sub_le (d := d) c Q f
  have hint : Integrable (fun w : sphere (0 : (ℝ ∙ dir c f)ᗮ) 1 =>
      (∫ x in (0 : ℝ)..π, rayDelta d c Q hfc w x * Real.sin x ^ (d - 2)) /
        (∫ t in (0 : ℝ)..π, Real.sin t ^ (d - 2))) (omegaOf (ℝ ∙ dir c f)ᗮ) :=
    (integrable_integral_angleLaw_geodPolar hη hF hM).congr
      (Filter.Eventually.of_forall fun w => integral_angleLaw d _)
  rw [integral_pos_iff_support_of_nonneg (fun w => div_nonneg
    (ray_gain_nonneg hd hΨ0 c Q hQ hf hfc w) hI.le) hint]
  refine lt_of_lt_of_le (omegaOf_rayCut_pos hd c Q hfc hcut) (measure_mono fun w hw => ?_)
  rw [Function.mem_support]
  exact (div_pos (ray_gain_pos hd hΨ c Q hQ hf hfc w hw) hI).ne'

/-- Far-claimant monotonicity applied claimant by claimant: adding any finite set of far
claimants to a base of norms `≥ 2` does not lower `M_cap`. -/
theorem Mcap_mono_far {d : ℕ} (hd : 3 ≤ d) (hΨ : ∀ x ∈ Icc (0 : ℝ) (π / 2), 0 ≤ Psi1 d x)
    (c : E d) {Q Q' : Finset (E d)} (hsub : Q ⊆ Q') (hQ' : ∀ b ∈ Q', 2 ≤ dist b c)
    (hfar : ∀ b ∈ Q', b ∉ Q → 2 * Real.sqrt 2 ≤ dist b c) : Mcap d c Q ≤ Mcap d c Q' := by
  classical
  have key : ∀ S : Finset (E d), (∀ b ∈ S, 2 * Real.sqrt 2 ≤ dist b c ∧ 2 ≤ dist b c) →
      Mcap d c Q ≤ Mcap d c (Q ∪ S) := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simp
    | insert f S hfS ih =>
      intro hS
      have hS' : ∀ b ∈ S, 2 * Real.sqrt 2 ≤ dist b c ∧ 2 ≤ dist b c :=
        fun b hb => hS b (Finset.mem_insert_of_mem hb)
      have hfQ : 2 * Real.sqrt 2 ≤ dist f c := (hS f (Finset.mem_insert_self _ _)).1
      have hnorm : ∀ b ∈ Q ∪ S, 2 ≤ dist b c := by
        intro b hb
        rcases Finset.mem_union.1 hb with h | h
        · exact hQ' b (hsub h)
        · exact (hS' b h).2
      calc Mcap d c Q ≤ Mcap d c (Q ∪ S) := ih hS'
        _ ≤ Mcap d c (insert f (Q ∪ S)) := far_monotone hd hΨ c (Q ∪ S) hnorm hfQ
        _ = Mcap d c (Q ∪ insert f S) := by rw [Finset.union_insert]
  have h := key (Q' \ Q) fun b hb => ⟨hfar b (Finset.mem_sdiff.1 hb).1 (Finset.mem_sdiff.1 hb).2,
    hQ' b (Finset.mem_sdiff.1 hb).1⟩
  rwa [Finset.union_sdiff_of_subset hsub] at h

/-! ### Private helpers: codes, the radial function, integrability -/

private lemma aux_peel_alphaE_singleton {d : ℕ} (η u : E d) : alphaE {η} u = angle u η := by
  simp [alphaE]

private lemma aux_peel_alphaE_le {d : ℕ} {D : Finset (E d)} {η : E d} (hη : η ∈ D) (u : E d) :
    alphaE D u ≤ angle u η := by
  have hne : D.Nonempty := ⟨η, hη⟩
  simp only [alphaE, hne, dite_true]
  exact Finset.inf'_le _ hη

/-- `0 < ω.real s` for a nonempty open `s`. -/
private lemma aux_peel_real_pos {d : ℕ} (hd : 1 ≤ d) {s : Set (sphere (0 : E d) 1)}
    (hs : IsOpen s) (hne : s.Nonempty) : 0 < (omega d).real s :=
  ENNReal.toReal_pos (omega_pos_of_isOpen hd hs hne).ne' (measure_ne_top _ _)

private lemma aux_peel_isOpen_inner_neg {d : ℕ} (η : E d) :
    IsOpen {u : sphere (0 : E d) 1 | ⟪(u : E d), η⟫ < 0} :=
  isOpen_lt (continuous_subtype_val.inner continuous_const) continuous_const

private lemma aux_peel_isOpen_inner_pos {d : ℕ} (η : E d) :
    IsOpen {u : sphere (0 : E d) 1 | 0 < ⟪(u : E d), η⟫} :=
  isOpen_lt continuous_const (continuous_subtype_val.inner continuous_const)

/-- `b − c = |b − c| ŷ` (private copy of `Claimants.lean`'s helper). -/
private lemma aux_peel_sub_eq_smul_dir {d : ℕ} {c b : E d} (hbc : b ≠ c) :
    b - c = ‖b - c‖ • dir c b := by
  rw [dir, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 (sub_ne_zero.2 hbc)), one_smul]

/-- `dist x c = dist x b` in hyperplane form (private copy of `Claimants.lean`'s helper). -/
private lemma aux_peel_dist_eq_iff {d : ℕ} (c b x : E d) :
    dist x c = dist x b ↔ ⟪x - c, b - c⟫ = ‖b - c‖ ^ 2 / 2 := by
  have key : ‖x - b‖ ^ 2 = ‖x - c‖ ^ 2 - 2 * ⟪x - c, b - c⟫ + ‖b - c‖ ^ 2 := by
    rw [show x - b = (x - c) - (b - c) by abel, norm_sub_sq_real]
  rw [dist_eq_norm, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), key]
  constructor <;> intro h <;> linarith

/-- A centre farther than another centre in the same direction is not a facet claimant: its
bisector face misses `H_c`. -/
private lemma aux_peel_not_claimant_of_farther {d : ℕ} {C : Finset (E d)} {c b1 b2 : E d}
    (hb1 : b1 ∈ C) (hb1c : b1 ≠ c) (hb2c : b2 ≠ c) (hdir : dir c b1 = dir c b2)
    (hlt : ‖b1 - c‖ < ‖b2 - c‖) : ¬ IsFacetClaimant C c b2 := by
  rintro ⟨_, _, hface, _⟩
  have hempty : voronoiCell C c ∩ bisector c b2 = ∅ := by
    refine eq_empty_of_forall_notMem fun x ⟨hxH, hxB⟩ => ?_
    have h1 := (mem_voronoiCell_iff C c x).1 hxH b1 hb1
    have h2 := (aux_peel_dist_eq_iff c b2 x).1 hxB
    rw [aux_peel_sub_eq_smul_dir hb1c, inner_smul_right, norm_smul, norm_dir hb1c, hdir] at h1
    rw [aux_peel_sub_eq_smul_dir hb2c, inner_smul_right, norm_smul, norm_dir hb2c] at h2
    simp only [norm_norm, mul_one] at h1 h2
    have hp1 : 0 < ‖b1 - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hb1c)
    have hp2 : 0 < ‖b2 - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hb2c)
    have e2 : ⟪x - c, dir c b2⟫ = ‖b2 - c‖ / 2 := by
      field_simp at h2 ⊢; nlinarith
    rw [e2] at h1
    nlinarith
  rw [hempty] at hface
  exact not_nonempty_empty hface

private lemma aux_peel_nonempty_of_maxCos_pos {d : ℕ} {D : Finset (E d)} {u : E d}
    (h : 0 < maxCos D u) : D.Nonempty := by
  by_contra hne
  simp only [maxCos, hne, dite_false] at h
  norm_num at h

/-- `A_E(u) ≤ 0 ⟺ α_E(u) ≥ 90°`, exactly (the empty code included: `−1 ≤ 0`, `π ≥ π/2`). -/
private lemma aux_peel_maxCos_nonpos_iff {d : ℕ} (D : Finset (E d)) (u : E d) :
    maxCos D u ≤ 0 ↔ π / 2 ≤ alphaE D u := by
  unfold maxCos alphaE
  split_ifs with hne
  · rw [Finset.sup'_le_iff, Finset.le_inf'_iff]
    exact forall₂_congr fun η _ => inner_nonpos_iff_pi_div_two_le_angle
  · constructor
    · intro _; linarith [Real.pi_pos]
    · intro _; norm_num

private lemma aux_peel_alphaE_lt_half_pi {d : ℕ} {D : Finset (E d)} {u : E d}
    (h : 0 < maxCos D u) : alphaE D u < π / 2 :=
  lt_of_not_ge fun h' => absurd ((aux_peel_maxCos_nonpos_iff D u).2 h') (not_le.2 h)

private lemma aux_peel_wRad_nonneg {L x : ℝ} (hL : 0 ≤ L) (hx0 : 0 ≤ x) : 0 ≤ wRad L x := by
  unfold wRad
  split_ifs with hx
  · have hcos : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hx⟩
    exact le_min (le_min (by positivity) (Real.sqrt_nonneg _))
      (zero_le_one.trans (one_le_cscCap hx0 (by linarith [Real.pi_pos])))
  · exact zero_le_one

/-- A point of the cell on the ray bounds the radial function from below. -/
private lemma aux_peel_le_rho {d : ℕ} {C : Finset (E d)} {c u : E d} (hu : ‖u‖ = 1) {t : ℝ}
    (ht : 0 ≤ t) (hD : c + t • u ∈ cellPiece C c) : t ≤ rho C c u := by
  obtain ⟨R, hR⟩ := (isCompact_cellPiece C c).isBounded.subset_closedBall c
  refine le_csSup ⟨R, ?_⟩ ⟨ht, hD⟩
  rintro s ⟨hs0, hsD⟩
  have := hR hsD
  rwa [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hu, mul_one,
    Real.norm_of_nonneg hs0] at this

/-- `ρ_i^d` is `ω`-integrable (private copy of `Polar.lean`'s helper). -/
private lemma aux_peel_integrable_rho_pow {d : ℕ} (C : Finset (E d)) {c : E d} (hc : c ∈ C) :
    Integrable (fun u : sphere (0 : E d) 1 => rho C c (u : E d) ^ d) (omega d) := by
  obtain ⟨R, hR⟩ := (isCompact_cellPiece C c).isBounded.subset_closedBall c
  have hmeas := (measurable_radial_of_isCompact (isCompact_cellPiece C c) c).pow_const d
  refine Integrable.of_bound hmeas.aestronglyMeasurable (max R 0 ^ d)
    (Filter.Eventually.of_forall fun u => ?_)
  have hu1 : ‖(u : E d)‖ = 1 := norm_eq_of_mem_sphere u
  have hcD : c + (0 : ℝ) • (u : E d) ∈ cellPiece C c := by
    simpa using mem_cellPiece_self C c hc
  have h0 : 0 ≤ rho C c u := aux_peel_le_rho hu1 le_rfl hcD
  have hle : rho C c u ≤ max R 0 := by
    refine csSup_le ⟨0, le_rfl, hcD⟩ fun t ht => ?_
    have := hR ht.2
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hu1, mul_one,
      Real.norm_of_nonneg ht.1] at this
    exact this.trans (le_max_left _ _)
  rw [Real.norm_of_nonneg (pow_nonneg h0 d)]
  exact pow_le_pow_left₀ h0 hle d

private lemma aux_peel_integrable_route_pow {d : ℕ} (c : E d) (Q : Finset (E d)) :
    Integrable (fun u : sphere (0 : E d) 1 => routeRad c Q (u : E d) ^ d) (omega d) :=
  Integrable.of_bound ((measurable_routeRad c Q).pow_const d).aestronglyMeasurable
    (Real.sqrt 2 ^ d) (Filter.Eventually.of_forall fun u => by
      rw [Real.norm_of_nonneg (pow_nonneg (routeRad_nonneg c Q u) d)]
      exact pow_le_pow_left₀ (routeRad_nonneg c Q u) (routeRad_le_sqrt_two c Q u) d)

private lemma aux_peel_angle_dir {d : ℕ} (u : E d) {c b : E d} (hbc : b ≠ c) :
    angle u (dir c b) = angle u (b - c) :=
  angle_smul_right_of_pos u (b - c) (inv_pos.2 (norm_pos_iff.2 (sub_ne_zero.2 hbc)))

private lemma aux_peel_inner_eq_norm_mul_dir {d : ℕ} (u : E d) {c b : E d} (hbc : b ≠ c) :
    ⟪u, b - c⟫ = ‖b - c‖ * ⟪u, dir c b⟫ := by
  have hL : ‖b - c‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hbc)
  rw [dir, real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hL, one_mul]

/-- `⟨u, ŷ⟩ ≤ 0 ⟺ ⟨u, y⟩ ≤ 0`. -/
private lemma aux_peel_inner_dir_nonpos {d : ℕ} {c b : E d} (hbc : b ≠ c) (u : E d) :
    ⟪u, dir c b⟫ ≤ 0 ↔ ⟪u, b - c⟫ ≤ 0 := by
  have hpos : 0 < ‖b - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hbc)
  rw [aux_peel_inner_eq_norm_mul_dir u hbc]
  constructor
  · intro h; exact mul_nonpos_of_nonneg_of_nonpos hpos.le h
  · intro h; by_contra h'; push Not at h'; nlinarith

/-! ### Proposition floor and the corrected last rung -/

/-- **Proposition floor**, the reduction's
first link: `μ_i ≥ M_cap(𝒴_i)`. On the served set `{A > 0} = S^{d−1} ∖ N_i` the cell's radial
function dominates the capped route radius (the walls: `H_i` is the intersection of the
claimants' half-spaces, `voronoiCell_eq_claimants`; the capsule of the nearest claimant,
`capsule_floor`; the cap trivially), and `μ_i = ∫_{∖N_i} (K_d ρ_i^d − 2) dω`
(`mu_eq_integral_off_normalCone`). -/
theorem mu_ge_Mcap {d : ℕ} (hd : 1 ≤ d) {C : Finset (E d)} (hC : IsPacking C) {c : E d}
    (hc : c ∈ C) : Mcap d c (claimants C c) ≤ mu C c := by
  classical
  rw [mu_eq_integral_off_normalCone hd hC hc]
  set S := {u : sphere (0 : E d) 1 | 0 < maxCos (claimantDirs C c) (u : E d)} with hSdef
  have hSeq : {u : sphere (0 : E d) 1 | (u : E d) ∉ normalCone C c} = S := by
    ext u
    simp only [S, mem_ofPred_eq]
    rw [normalCone_eq_claimants C hc, mem_ofPred_eq, ← not_le, not_iff_not]
    unfold maxCos
    split_ifs with hne
    · rw [Finset.sup'_le_iff]
      constructor
      · intro h η hη
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hη
        exact (aux_peel_inner_dir_nonpos (Finset.mem_filter.1 hb).2.2.1 _).2 (h b hb)
      · intro h b hb
        exact (aux_peel_inner_dir_nonpos (Finset.mem_filter.1 hb).2.2.1 _).1
          (h _ (Finset.mem_image_of_mem _ hb))
    · have he : claimants C c = ∅ := by
        rw [← Finset.not_nonempty_iff_eq_empty]
        exact fun h => hne (h.image _)
      simp only [he, Finset.notMem_empty, IsEmpty.forall_iff, implies_true, true_iff]
      norm_num
  rw [hSeq]
  have hMcap : Mcap d c (claimants C c) =
      ∫ u in S, (K d * routeRad c (claimants C c) (u : E d) ^ d - 2) ∂(omega d) := rfl
  rw [hMcap]
  refine setIntegral_mono_on
    ((aux_peel_integrable_route_pow c _).integrableOn.const_mul (K d) |>.sub (integrable_const _))
    ((aux_peel_integrable_rho_pow C hc).integrableOn.const_mul (K d) |>.sub (integrable_const _))
    (measurableSet_served _) fun u hu => ?_
  have hu1 : ‖(u : E d)‖ = 1 := norm_eq_of_mem_sphere u
  have hA : 0 < maxCos (claimantDirs C c) (u : E d) := hu
  set t := routeRad c (claimants C c) (u : E d) with htdef
  have ht0 : 0 ≤ t := routeRad_nonneg _ _ _
  have hne : (claimants C c).Nonempty := by
    obtain ⟨η, hη⟩ := aux_peel_nonempty_of_maxCos_pos hA
    obtain ⟨b, hb, -⟩ := Finset.mem_image.1 hη
    exact ⟨b, hb⟩
  -- (a) the walls: `c + t u ∈ H_i`
  have hH : c + t • (u : E d) ∈ voronoiCell C c := by
    rw [voronoiCell_eq_claimants C hc]
    intro b hb
    have hbc : b ≠ c := (Finset.mem_filter.1 hb).2.2.1
    have hpos : 0 < ‖b - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hbc)
    have hcosd : Real.cos (angle (u : E d) (b - c)) = ⟪(u : E d), b - c⟫ / ‖b - c‖ := by
      rw [cos_angle, hu1, one_mul]
    have hin : ⟪(u : E d), b - c⟫ = ‖b - c‖ * Real.cos (angle (u : E d) (b - c)) := by
      rw [hcosd]; field_simp
    have key : t * ⟪(u : E d), b - c⟫ ≤ ‖b - c‖ ^ 2 / 2 := by
      rw [hin]
      by_cases hcb : 0 < Real.cos (angle (u : E d) (b - c))
      · have htw : t ≤ dist b c / 2 / Real.cos (angle (u : E d) (b - c)) := by
          have h1 : t ≤ wallRad c (claimants C c) (u : E d) :=
            (min_le_left _ _).trans (min_le_left _ _)
          have h2 : wallRad c (claimants C c) (u : E d) ≤
              dist b c / 2 / Real.cos (angle (u : E d) (b - c)) := by
            simp only [wallRad, hne, dite_true]
            refine (Finset.inf'_le _ hb).trans ?_
            simp only [hcb, ite_true, le_refl]
          exact h1.trans h2
        rw [le_div_iff₀ hcb, dist_eq_norm] at htw
        nlinarith
      · push Not at hcb
        have : t * (‖b - c‖ * Real.cos (angle (u : E d) (b - c))) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos ht0 (mul_nonpos_of_nonneg_of_nonpos hpos.le hcb)
        nlinarith
    have hx : ⟪c + t • (u : E d) - c, b - c⟫ ≤ ‖b - c‖ ^ 2 / 2 := by
      rwa [add_sub_cancel_left, real_inner_smul_left]
    have := (mem_voronoiCell_iff ({b} : Finset (E d)) c (c + t • (u : E d))).2 (by simpa using hx)
    exact this b (Finset.mem_singleton_self b)
  -- (b) the capsule of the nearest claimant
  have hsin : t * Real.sin (alphaE (claimantDirs C c) (u : E d)) ≤ 1 := by
    have hs0 : 0 ≤ Real.sin (alphaE (claimantDirs C c) (u : E d)) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (alphaE_nonneg _ _) (alphaE_le_pi _ _)
    have htc : t ≤ cscCap (alphaE (claimantDirs C c) (u : E d)) := min_le_right _ _
    exact (mul_le_mul_of_nonneg_right htc hs0).trans (cscCap_mul_sin_le _)
  have hD := union_route_floor C hc hu1 hA ht0 hH hsin
  -- (c) `ρ_i ≥ t`
  have hρ := aux_peel_le_rho hu1 ht0 hD
  have := pow_le_pow_left₀ ht0 hρ d
  linarith [mul_le_mul_of_nonneg_left this (K_pos d).le]

/-- **The corrected last rung**: `M_cap(𝒴_i^<) ≥ 𝔐(E_i, L_min)`. On
`{A_near > 0}` every near wall satisfies `(L_b/2) sec x_b ≥ (L_min/2) sec α_{E_i}` (`sec` increases
on `[0, 90°)`, `L_b ≥ L_min`), so `routeRad ≥ wRad(L_min, α_{E_i})`; off it `wRad = 1` and the
set is exactly `{α_{E_i} ≥ 90°}`, whose measure is `θ(E_i)`, which turns `∫_{A > 0}(K w^d − 2)`
into `K ∫ w^d dω − 2 + (2 − K) θ(E_i)` exactly. No packing hypothesis. -/
theorem Mcap_near_ge_Mnear {d : ℕ} (hd : 1 ≤ d) (C : Finset (E d)) (c : E d) :
    Mnear d (nearCode C c) (Lmin C c) ≤ Mcap d c (nearClaimants C c) := by
  classical
  set Ecode := nearCode C c with hE
  set L := Lmin C c with hLdef
  set S := {u : sphere (0 : E d) 1 | 0 < maxCos Ecode (u : E d)} with hSdef
  have hS : MeasurableSet S := measurableSet_served Ecode
  set f := fun u : sphere (0 : E d) 1 => wKernel d L (alphaE Ecode (u : E d)) with hf
  have hfi : Integrable f (omega d) := integrable_wKernel Ecode (Lmin_nonneg C c)
  -- off the served set the kernel is `1`, and that set is exactly `{α_E ≥ 90°}`
  have hScompl : Sᶜ = {u : sphere (0 : E d) 1 | π / 2 ≤ alphaE Ecode (u : E d)} := by
    ext u
    simp only [S, mem_compl_iff, mem_ofPred_eq, not_lt]
    exact aux_peel_maxCos_nonpos_iff _ _
  have hθ : (omega d).real Sᶜ = thetaCode Ecode := by rw [hScompl]; rfl
  have hoff : ∫ u in Sᶜ, f u ∂(omega d) = thetaCode Ecode := by
    rw [setIntegral_congr_fun hS.compl (g := fun _ => (1 : ℝ)) fun u hu => ?_]
    · rw [setIntegral_const, smul_eq_mul, mul_one, hθ]
    · rw [hScompl] at hu
      simp only [f, wKernel, wRad_of_half_pi_le hu, one_pow]
  have hu1 : (omega d).real univ = 1 := by rw [Measure.real, omega_univ hd, ENNReal.toReal_one]
  have hcompl := measureReal_compl (μ := omega d) hS
  have hMnear : Mnear d Ecode L = ∫ u in S, (K d * f u - 2) ∂(omega d) := by
    rw [integral_sub (hfi.integrableOn.const_mul (K d)) (integrable_const _), integral_const_mul,
      setIntegral_const, smul_eq_mul]
    unfold Mnear
    rw [← integral_add_compl hS hfi, hoff]
    have : (omega d).real S = 1 - thetaCode Ecode := by linarith
    rw [this]
    ring
  have hMcap : Mcap d c (nearClaimants C c) =
      ∫ u in S, (K d * routeRad c (nearClaimants C c) (u : E d) ^ d - 2) ∂(omega d) := rfl
  rw [hMnear, hMcap]
  refine setIntegral_mono_on (hfi.integrableOn.const_mul (K d) |>.sub (integrable_const _))
    ((aux_peel_integrable_route_pow c _).integrableOn.const_mul (K d) |>.sub
      (integrable_const _)) hS fun u hu => ?_
  have hA : 0 < maxCos Ecode (u : E d) := hu
  have hx0 := alphaE_nonneg Ecode (u : E d)
  have hlt := aux_peel_alphaE_lt_half_pi hA
  have hL0 : 0 ≤ L := Lmin_nonneg C c
  have hw0 := aux_peel_wRad_nonneg hL0 hx0
  have hcos : 0 < Real.cos (alphaE Ecode (u : E d)) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hlt⟩
  have hne : (nearClaimants C c).Nonempty := by
    obtain ⟨η, hη⟩ := aux_peel_nonempty_of_maxCos_pos hA
    obtain ⟨b, hb, -⟩ := Finset.mem_image.1 hη
    exact ⟨b, hb⟩
  have hwall : min (L / 2 / Real.cos (alphaE Ecode (u : E d))) (Real.sqrt 2) ≤
      wallRad c (nearClaimants C c) (u : E d) := by
    simp only [wallRad, hne, dite_true]
    rw [Finset.le_inf'_iff]
    intro b hb
    split_ifs with hcb
    · apply min_le_of_left_le
      have hbcl := (Finset.mem_filter.1 hb).1
      have hbc : b ≠ c := (Finset.mem_filter.1 hbcl).2.2.1
      have hLb : L ≤ dist b c :=
        csInf_le (Finset.bddBelow _) (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hbcl))
      have hang : alphaE Ecode (u : E d) ≤ angle (u : E d) (b - c) := by
        have := aux_peel_alphaE_le (Finset.mem_image_of_mem (dir c) hb) (u : E d)
        rwa [aux_peel_angle_dir _ hbc] at this
      have hcc : Real.cos (angle (u : E d) (b - c)) ≤ Real.cos (alphaE Ecode (u : E d)) :=
        Real.cos_le_cos_of_nonneg_of_le_pi hx0 (angle_le_pi _ _) hang
      calc L / 2 / Real.cos (alphaE Ecode (u : E d))
          ≤ L / 2 / Real.cos (angle (u : E d) (b - c)) :=
            div_le_div_of_nonneg_left (by linarith) hcb hcc
        _ ≤ dist b c / 2 / Real.cos (angle (u : E d) (b - c)) := by gcongr
    · exact min_le_right _ _
  have hle : wRad L (alphaE Ecode (u : E d)) ≤ routeRad c (nearClaimants C c) (u : E d) := by
    simp only [wRad, hlt, ite_true, routeRad]
    exact min_le_min (le_min hwall (min_le_right _ _)) le_rfl
  have := pow_le_pow_left₀ hw0 hle d
  simp only [f, wKernel]
  linarith [mul_le_mul_of_nonneg_left this (K_pos d).le]

/-- **The pointwise near-kernel floor** — the pointwise floor `ρ_i(u) ≥ wRad(L_min,
α_{E_i}(u))` (wall floor (ii) `wall_floor_near` off `N_{E_i}`, `ρ_i ≥ 1` on it) gives
`μ_i ≥ K_d ∫ w_{L_min}(α_{E_i}) dω − 2 + (2 − K_d) θ_i`. See the module docstring for why
`𝔐(E_i, L_min)` (with `θ(E_i)`) is not what this yields. -/
theorem mu_ge_near_kernel {d : ℕ} (hd : 1 ≤ d) {C : Finset (E d)} (hC : IsPacking C) {c : E d}
    (hc : c ∈ C) :
    K d * (∫ u, wKernel d (Lmin C c) (alphaE (nearCode C c) (u : E d)) ∂(omega d)) - 2 +
      (2 - K d) * theta C c ≤ mu C c := by
  rw [mu_eq_radial hd C hc]
  have hint : ∫ u, wKernel d (Lmin C c) (alphaE (nearCode C c) (u : E d)) ∂(omega d) ≤
      ∫ u, rho C c (u : E d) ^ d ∂(omega d) := by
    refine integral_mono (integrable_wKernel _ (Lmin_nonneg C c)) (aux_peel_integrable_rho_pow C hc)
      fun u => ?_
    have hu1 : ‖(u : E d)‖ = 1 := norm_eq_of_mem_sphere u
    have hx0 := alphaE_nonneg (nearCode C c) (u : E d)
    have hw0 := aux_peel_wRad_nonneg (Lmin_nonneg C c) hx0
    refine pow_le_pow_left₀ hw0 ?_ d
    by_cases hA : 0 < maxCos (nearCode C c) (u : E d)
    · have hlt := aux_peel_alphaE_lt_half_pi hA
      obtain ⟨η, hη⟩ := aux_peel_nonempty_of_maxCos_pos hA
      obtain ⟨b, hb, -⟩ := Finset.mem_image.1 hη
      have hne : (claimants C c).Nonempty := ⟨b, (Finset.mem_filter.1 hb).1⟩
      have hL : 0 < Lmin C c := by linarith [two_le_Lmin hC hc hne]
      obtain ⟨h1, h2, h3⟩ := wRad_conditions hL hx0 hlt
      exact aux_peel_le_rho hu1 hw0 (wall_floor_near C hc hu1 hA hw0 h1 h2 h3)
    · have hx : π / 2 ≤ alphaE (nearCode C c) (u : E d) :=
        (aux_peel_maxCos_nonpos_iff _ _).1 (le_of_not_gt hA)
      rw [wRad_of_half_pi_le hx]
      exact one_le_rho hC hc hu1
  linarith [mul_le_mul_of_nonneg_left hint (K_pos d).le]

/-! ### Bookkeeping on claimants and codes -/

/-- Two facet claimants in the same direction coincide: the farther one's face would be empty
(its bisector `{⟨x − c, η⟩ = L′/2}` misses `H_i ⊆ {⟨x − c, η⟩ ≤ L/2}` when `L′ > L`). -/
theorem dir_injOn_claimants {d : ℕ} (C : Finset (E d)) (c : E d) :
    Set.InjOn (dir c) ((claimants C c : Finset (E d)) : Set (E d)) := by
  classical
  intro b1 hb1 b2 hb2 hdir
  have h1 := (Finset.mem_filter.1 (Finset.mem_coe.1 hb1)).2
  have h2 := (Finset.mem_filter.1 (Finset.mem_coe.1 hb2)).2
  rcases lt_trichotomy ‖b1 - c‖ ‖b2 - c‖ with hlt | heq | hgt
  · exact absurd h2 (aux_peel_not_claimant_of_farther h1.1 h1.2.1 h2.2.1 hdir hlt)
  · have e1 := aux_peel_sub_eq_smul_dir h1.2.1
    have e2 := aux_peel_sub_eq_smul_dir h2.2.1
    rw [heq, hdir, ← e2] at e1
    exact sub_left_injective e1
  · exact absurd h1 (aux_peel_not_claimant_of_farther h2.1 h2.2.1 h1.2.1 hdir.symm hgt)

/-- `|E_i| = k`: the near code has exactly `nearArity` points (exact arity). -/
theorem card_nearCode {d : ℕ} (C : Finset (E d)) (c : E d) :
    (nearCode C c).card = nearArity C c :=
  Finset.card_image_of_injOn
    ((dir_injOn_claimants C c).mono (Finset.coe_subset.2 (nearClaimants_subset C c)))

theorem norm_nearCode_eq_one {d : ℕ} (C : Finset (E d)) (c : E d) :
    ∀ η ∈ nearCode C c, ‖η‖ = 1 := fun η hη =>
  norm_claimantDirs_eq_one C c η (nearCode_subset_claimantDirs C c hη)

/-- **Near separation on the near code**: `E_i` is `γ₀`-separated (`near_separation`; the angle
between unit directions equals the angle between the difference vectors). -/
theorem separated_nearCode {d : ℕ} {C : Finset (E d)} (hC : IsPacking C) {c : E d}
    (hc : c ∈ C) : Separated (nearCode C c) gamma0 := by
  classical
  intro η hη η' hη' hne
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hη
  obtain ⟨b', hb', rfl⟩ := Finset.mem_image.1 hη'
  have hbn := Finset.mem_filter.1 hb
  have hbn' := Finset.mem_filter.1 hb'
  have hbcl := Finset.mem_filter.1 hbn.1
  have hbcl' := Finset.mem_filter.1 hbn'.1
  have hbc : b ≠ c := hbcl.2.2.1
  have hb'c : b' ≠ c := hbcl'.2.2.1
  have hbb' : b ≠ b' := fun h => hne (h ▸ rfl)
  have hsep := near_separation hC hc hbcl.1 hbcl'.1 hbc hb'c hbb' hbn.2.le hbn'.2.le
  have hang : angle (dir c b) (dir c b') = angle (b - c) (b' - c) := by
    rw [dir, dir, angle_smul_left_of_pos _ _ (inv_pos.2 (norm_pos_iff.2 (sub_ne_zero.2 hbc))),
      angle_smul_right_of_pos _ _ (inv_pos.2 (norm_pos_iff.2 (sub_ne_zero.2 hb'c)))]
  rw [hang]
  exact hsep

/-- A near claimant exists iff `k ≥ 1`; then `L_min < 2√2`. -/
theorem Lmin_lt_of_nearArity_pos {d : ℕ} (C : Finset (E d)) (c : E d)
    (hk : 0 < nearArity C c) : Lmin C c < 2 * Real.sqrt 2 := by
  classical
  obtain ⟨b, hb⟩ := Finset.card_pos.1 hk
  have hbn := Finset.mem_filter.1 hb
  have hle : Lmin C c ≤ dist b c :=
    csInf_le (Finset.bddBelow _) (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hbn.1))
  exact hle.trans_lt hbn.2

theorem thetaCode_empty {d : ℕ} (hd : 1 ≤ d) : thetaCode (∅ : Finset (E d)) = 1 := by
  have h : {u : sphere (0 : E d) 1 | π / 2 ≤ alphaE (∅ : Finset (E d)) (u : E d)} = univ := by
    ext u
    simp only [alphaE, Finset.not_nonempty_empty, dite_false, mem_ofPred_eq, mem_univ, iff_true]
    linarith [Real.pi_pos]
  rw [thetaCode, h, Measure.real, omega_univ hd, ENNReal.toReal_one]

/-- `θ({η}) > 0`: the closed hemisphere `{⟨u, η⟩ ≤ 0}` contains the open one. -/
theorem thetaCode_singleton_pos {d : ℕ} (hd : 1 ≤ d) {η : E d} (hη : ‖η‖ = 1) :
    0 < thetaCode {η} := by
  have hsub : {u : sphere (0 : E d) 1 | ⟪(u : E d), η⟫ < 0} ⊆
      {u : sphere (0 : E d) 1 | π / 2 ≤ alphaE {η} (u : E d)} := by
    intro u hu
    simp only [mem_ofPred_eq, aux_peel_alphaE_singleton] at hu ⊢
    exact inner_nonpos_iff_pi_div_two_le_angle.1 hu.le
  have hne : ({u : sphere (0 : E d) 1 | ⟪(u : E d), η⟫ < 0}).Nonempty := by
    refine ⟨⟨-η, by simp [hη]⟩, ?_⟩
    simp only [mem_ofPred_eq, inner_neg_left, real_inner_self_eq_norm_sq, hη]
    norm_num
  exact (aux_peel_real_pos hd (aux_peel_isOpen_inner_neg η) hne).trans_le (measureReal_mono hsub)

theorem thetaCode_singleton_lt_one {d : ℕ} (hd : 1 ≤ d) {η : E d} (hη : ‖η‖ = 1) :
    thetaCode {η} < 1 := by
  set O := {u : sphere (0 : E d) 1 | 0 < ⟪(u : E d), η⟫}
  have hsub : {u : sphere (0 : E d) 1 | π / 2 ≤ alphaE {η} (u : E d)} ⊆ Oᶜ := by
    intro u hu hO
    simp only [mem_ofPred_eq, aux_peel_alphaE_singleton, O] at hu hO
    exact absurd (inner_nonpos_iff_pi_div_two_le_angle.2 hu) (not_le.2 hO)
  have hne : O.Nonempty := by
    refine ⟨⟨η, by simp [hη]⟩, ?_⟩
    simp only [O, mem_ofPred_eq, real_inner_self_eq_norm_sq, hη]
    norm_num
  have hpos := aux_peel_real_pos hd (aux_peel_isOpen_inner_pos η) hne
  have hc := measureReal_compl (μ := omega d) (aux_peel_isOpen_inner_pos η).measurableSet
  have hu1 : (omega d).real univ = 1 := by rw [Measure.real, omega_univ hd, ENNReal.toReal_one]
  have := measureReal_mono (μ := omega d) hsub
  unfold thetaCode
  linarith

/-- The cut `{⟨u, η⟩ ≤ 0 < ⟨u, η′⟩}` of a second direction `η′ ≠ η` has positive measure (it
contains a nonempty open set), so `θ({η, η′}) < θ({η})` — F-STRICT's hypothesis at `k = 1`,
where "`η_f ∉ cone{η₁} = ℝ₊η₁`" is "`η_f ≠ η₁`". -/
theorem thetaCode_insert_lt {d : ℕ} (hd : 1 ≤ d) {η η' : E d} (hη : ‖η‖ = 1) (hη' : ‖η'‖ = 1)
    (hne : η' ≠ η) : thetaCode (insert η' {η}) < thetaCode {η} := by
  set O := {u : sphere (0 : E d) 1 | ⟪(u : E d), η⟫ < 0} ∩ {u | 0 < ⟪(u : E d), η'⟫}
  set B := {u : sphere (0 : E d) 1 | π / 2 ≤ alphaE {η} (u : E d)}
  have hO : IsOpen O := (aux_peel_isOpen_inner_neg η).inter (aux_peel_isOpen_inner_pos η')
  have hOB : O ⊆ B := by
    intro u hu
    simp only [B, O, mem_inter_iff, mem_ofPred_eq, aux_peel_alphaE_singleton] at hu ⊢
    exact inner_nonpos_iff_pi_div_two_le_angle.1 hu.1.le
  have hAB : {u : sphere (0 : E d) 1 | π / 2 ≤ alphaE (insert η' {η}) (u : E d)} ⊆ B \ O := by
    intro u hu
    simp only [mem_ofPred_eq] at hu
    refine ⟨?_, fun hO' => ?_⟩
    · simp only [B, mem_ofPred_eq, aux_peel_alphaE_singleton]
      exact hu.trans (aux_peel_alphaE_le (by simp) _)
    · have h1 := hu.trans (aux_peel_alphaE_le (Finset.mem_insert_self η' {η}) (u : E d))
      exact absurd (inner_nonpos_iff_pi_div_two_le_angle.2 h1) (not_le.2 hO'.2)
  -- the cut is nonempty: `u ∝ η' − η`
  have hlt : ⟪η, η'⟫ < 1 := by
    have h0 : 0 < ‖η' - η‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    have h2 := norm_sub_sq_real η' η
    rw [hη, hη', real_inner_comm] at h2
    nlinarith
  have hv : η' - η ≠ 0 := sub_ne_zero.2 hne
  set v := ‖η' - η‖⁻¹ • (η' - η) with hvdef
  have hvn : ‖v‖ = 1 := by
    rw [hvdef, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
  have hr : 0 < ‖η' - η‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hv)
  have hOne : O.Nonempty := by
    refine ⟨⟨v, by simp [hvn]⟩, ?_, ?_⟩
    · simp only [mem_ofPred_eq, hvdef, real_inner_smul_left, inner_sub_left,
        real_inner_self_eq_norm_sq, hη, real_inner_comm η η']
      nlinarith
    · simp only [mem_ofPred_eq, hvdef, real_inner_smul_left, inner_sub_left,
        real_inner_self_eq_norm_sq, hη']
      nlinarith
  have hpos := aux_peel_real_pos hd hO hOne
  have hdiff := measureReal_sdiff (μ := omega d) hOB hO.measurableSet
  have := measureReal_mono (μ := omega d) hAB
  unfold thetaCode
  linarith

/-! ### Reduction to the near code, and low near arity -/

/-- **Reduction to the near code**: for every cell,
`μ_i ≥ M_cap(𝒴_i) ≥ M_cap(𝒴_i^<) ≥ 𝔐(E_i, L_min)`. The middle link needs far-claimant monotonicity, hence the
`Ψ₁ ≥ 0` hypothesis (`AllD.Psi1_nonneg`, every `d ≥ 4`). -/
theorem reduction_to_near {d : ℕ} (hd : 3 ≤ d) (hΨ : ∀ x ∈ Icc (0 : ℝ) (π / 2), 0 ≤ Psi1 d x)
    {C : Finset (E d)} (hC : IsPacking C) {c : E d} (hc : c ∈ C) :
    Mnear d (nearCode C c) (Lmin C c) ≤ Mcap d c (nearClaimants C c) ∧
      Mcap d c (nearClaimants C c) ≤ Mcap d c (claimants C c) ∧
      Mcap d c (claimants C c) ≤ mu C c := by
  classical
  refine ⟨Mcap_near_ge_Mnear (by omega) C c, ?_, mu_ge_Mcap (by omega) hC hc⟩
  refine Mcap_mono_far hd hΨ c (nearClaimants_subset C c) (fun b hb => ?_) (fun b hb hbn => ?_)
  · have hbC := claimants_subset C c hb
    have hbc : b ≠ c := (Finset.mem_filter.1 hb).2.2.1
    exact hC b hbC c hc hbc
  · by_contra h
    exact hbn (Finset.mem_filter.2 ⟨hb, lt_of_not_ge h⟩)

/-- The reduction in the form the assembly uses: `μ_i ≥ 𝔐(E_i, L_min)`. -/
theorem mu_ge_Mnear {d : ℕ} (hd : 3 ≤ d) (hΨ : ∀ x ∈ Icc (0 : ℝ) (π / 2), 0 ≤ Psi1 d x)
    {C : Finset (E d)} (hC : IsPacking C) {c : E d} (hc : c ∈ C) :
    Mnear d (nearCode C c) (Lmin C c) ≤ mu C c :=
  let h := reduction_to_near hd hΨ hC hc
  h.1.trans (h.2.1.trans h.2.2)

/-- `k = 0` with a claimant means every claimant is far. -/
private lemma aux_far_of_nearArity_zero {d : ℕ} (C : Finset (E d)) (c : E d)
    (hk : nearArity C c = 0) {b : E d} (hb : b ∈ claimants C c) : 2 * Real.sqrt 2 ≤ dist b c := by
  by_contra h
  have : b ∈ nearClaimants C c := Finset.mem_filter.2 ⟨hb, lt_of_not_ge h⟩
  have := Finset.card_pos.2 ⟨b, this⟩
  unfold nearArity at hk; omega

/-- **Low near arity, `k = 0`**: a cell all of whose facet claimants are far (and which has one)
has `μ_i > 0`: peel to a single far claimant `f` (far-claimant monotonicity), then F-STRICT at the empty base
(`θ(∅) = 1 > 0`, `θ({η_f}) < 1`) gives `M_cap({f}) > M_cap(∅) = 0`. The quantitative
form `μ_i ≥ a_d Ψ₁(0)` is `Mcap_single_far_eq` below. -/
theorem mu_pos_of_nearArity_zero {d : ℕ} (hd : 3 ≤ d)
    (hΨ : ∀ x ∈ Icc (0 : ℝ) (π / 2), 0 ≤ Psi1 d x) (hΨ' : ∀ x ∈ Ico (0 : ℝ) (π / 2), 0 < Psi1 d x)
    {C : Finset (E d)} (hC : IsPacking C) {c : E d} (hc : c ∈ C) (hk : nearArity C c = 0)
    (hne : (claimants C c).Nonempty) : 0 < mu C c := by
  classical
  obtain ⟨f, hf⟩ := hne
  have hnorm : ∀ b ∈ claimants C c, 2 ≤ dist b c := fun b hb =>
    hC b (claimants_subset C c hb) c hc (Finset.mem_filter.1 hb).2.2.1
  have hfar := aux_far_of_nearArity_zero C c hk hf
  have hfc : f ≠ c := (Finset.mem_filter.1 hf).2.2.1
  have h1 : Mcap d c {f} ≤ Mcap d c (claimants C c) :=
    Mcap_mono_far hd hΨ c (Finset.singleton_subset_iff.2 hf) hnorm
      (fun b hb _ => aux_far_of_nearArity_zero C c hk hb)
  have h0 : Mcap d c ∅ < Mcap d c (insert f ∅) := by
    refine far_strict hd hΨ' c ∅ (by simp) hfar ?_ ?_
    · simp only [dirs, Finset.image_empty]
      rw [thetaCode_empty (by omega)]; exact one_pos
    · simp only [dirs, Finset.image_empty, Finset.image_insert]
      rw [thetaCode_empty (by omega)]
      exact thetaCode_singleton_lt_one (by omega) (norm_dir hfc)
  rw [Mcap_empty] at h0
  simp only [insert_empty_eq] at h0
  linarith [mu_ge_Mcap (by omega) hC hc]

/-- **Low near arity, `k = 1` with a far claimant** (the cases `L₁ = 2` and
`L₁ ∈ (2, 2√2]` together, since F-STRICT covers both): with near claimant `y₁` and some far
facet claimant, `μ_i > 0`. Peel to `{y₁, f}`; F-STRICT at the base `{y₁}` (`θ = ½ > 0`;
`η_f ≠ η₁` because a far facet claimant in the direction of `y₁` would have an empty face,
`dir_injOn_claimants`); then `M_cap({y₁}) ≥ 𝔐({η₁}, L_min) ≥ 0`. -/
theorem mu_pos_of_nearArity_one_far {d : ℕ} (hd : 5 ≤ d)
    (hΨ : ∀ x ∈ Icc (0 : ℝ) (π / 2), 0 ≤ Psi1 d x) (hΨ' : ∀ x ∈ Ico (0 : ℝ) (π / 2), 0 < Psi1 d x)
    {C : Finset (E d)} (hC : IsPacking C) {c : E d} (hc : c ∈ C) (hk : nearArity C c = 1)
    (hfar : (farClaimants C c).Nonempty) : 0 < mu C c := by
  classical
  obtain ⟨y, hy⟩ := Finset.card_eq_one.1 hk
  obtain ⟨f, hf⟩ := hfar
  have hfcl : f ∈ claimants C c := (Finset.mem_filter.1 hf).1
  have hffar : 2 * Real.sqrt 2 ≤ dist f c := (Finset.mem_filter.1 hf).2
  have hycl : y ∈ claimants C c := by
    have : y ∈ nearClaimants C c := by rw [hy]; exact Finset.mem_singleton_self _
    exact (Finset.mem_filter.1 this).1
  have hyc : y ≠ c := (Finset.mem_filter.1 hycl).2.2.1
  have hfc : f ≠ c := (Finset.mem_filter.1 hfcl).2.2.1
  have hfy : f ≠ y := by
    rintro rfl
    have : f ∈ nearClaimants C c := by rw [hy]; exact Finset.mem_singleton_self _
    have := (Finset.mem_filter.1 this).2
    linarith
  have hnorm : ∀ b ∈ claimants C c, 2 ≤ dist b c := fun b hb =>
    hC b (claimants_subset C c hb) c hc (Finset.mem_filter.1 hb).2.2.1
  -- peel every far claimant except `f`
  have h1 : Mcap d c (insert f {y}) ≤ Mcap d c (claimants C c) := by
    refine Mcap_mono_far (by omega) hΨ c ?_ hnorm (fun b hb hbn => ?_)
    · intro b hb
      rcases Finset.mem_insert.1 hb with rfl | hb
      · exact hfcl
      · rw [Finset.mem_singleton.1 hb]; exact hycl
    · by_contra h
      have hbn' : b ∈ nearClaimants C c := Finset.mem_filter.2 ⟨hb, lt_of_not_ge h⟩
      rw [hy, Finset.mem_singleton] at hbn'
      exact hbn (by rw [hbn']; simp)
  -- F-STRICT at the base `{y}`
  have hdir : dir c f ≠ dir c y := fun h =>
    hfy (dir_injOn_claimants C c (by exact_mod_cast hfcl) (by exact_mod_cast hycl) h)
  have h2 : Mcap d c {y} < Mcap d c (insert f {y}) := by
    refine far_strict (by omega) hΨ' c {y} (by simpa using hnorm y hycl) hffar ?_ ?_
    · simp only [dirs, Finset.image_singleton]
      exact thetaCode_singleton_pos (by omega) (norm_dir hyc)
    · simp only [dirs, Finset.image_insert, Finset.image_singleton]
      exact thetaCode_insert_lt (by omega) (norm_dir hyc) (norm_dir hfc) hdir
  -- the base is the END cell: `M_cap({y}) ≥ 𝔐({η₁}, L_min) ≥ 0`
  have h3 : Mnear d (nearCode C c) (Lmin C c) ≤ Mcap d c (nearClaimants C c) :=
    Mcap_near_ge_Mnear (by omega) C c
  have hcode : nearCode C c = {dir c y} := by
    unfold nearCode; rw [hy, Finset.image_singleton]
  have hne : (claimants C c).Nonempty := ⟨y, hycl⟩
  have h4 : 0 ≤ Mnear d (nearCode C c) (Lmin C c) := by
    rw [hcode]
    exact Mnear_singleton_nonneg (by omega) (norm_dir hyc) (two_le_Lmin hC hc hne)
  rw [hy] at h3
  linarith [mu_ge_Mcap (by omega) hC hc]

/-! ### `M_cap` of a single far claimant -/

/-- **`a_d = 1/∫_0^π sin^{d−2}`** for `d ≥ 3`: the normalising constant of the polar density
`sin^{d−2} x dx` on `S^{d−1}` (the identity the paper's notation table takes for granted). From
Wallis `∫ sin^d = ((d−1)/d) ∫ sin^{d−2}`, `K_d = ∫ sin^d` (`K_eq_integral_sin_pow`) and
`K_d = κ_d/κ_{d−1} = √π Γ((d+1)/2)/Γ(d/2 + 1)` with `Γ(x + 1) = x Γ(x)`. -/
theorem aConst_eq_inv_integral_sin_pow {d : ℕ} (hd : 3 ≤ d) :
    aConst d = 1 / ∫ x in (0 : ℝ)..π, Real.sin x ^ (d - 2) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := ⟨d - 2, by omega⟩
  have hW : (∫ x in (0 : ℝ)..π, Real.sin x ^ (n + 2)) =
      ((n : ℝ) + 1) / ((n : ℝ) + 2) * ∫ x in (0 : ℝ)..π, Real.sin x ^ n := by
    rw [integral_sin_pow]; simp
  have hK := K_eq_integral_sin_pow (d := n + 2) (by omega)
  rw [Nat.add_sub_cancel]
  have hI : (∫ x in (0 : ℝ)..π, Real.sin x ^ n) =
      ((n : ℝ) + 2) / ((n : ℝ) + 1) * K (n + 2) := by
    rw [hK, hW]; field_simp
  rw [hI]
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hpi : 0 < Real.sqrt π := Real.sqrt_pos.2 Real.pi_pos
  have ha : (0 : ℝ) < ((n : ℝ) + 1) / 2 := by positivity
  have hb : (0 : ℝ) < ((n : ℝ) + 2) / 2 := by positivity
  have hGa := Real.Gamma_pos_of_pos ha
  have hGb := Real.Gamma_pos_of_pos hb
  have h1 : Real.Gamma (((n : ℝ) + 1) / 2 + 1) =
      ((n : ℝ) + 1) / 2 * Real.Gamma (((n : ℝ) + 1) / 2) :=
    Real.Gamma_add_one ha.ne'
  have h2 : Real.Gamma (((n : ℝ) + 2) / 2 + 1) =
      ((n : ℝ) + 2) / 2 * Real.Gamma (((n : ℝ) + 2) / 2) :=
    Real.Gamma_add_one hb.ne'
  simp only [aConst, K, kappa, show n + 2 - 1 = n + 1 by omega]
  push_cast
  rw [show ((n : ℝ) + 2 - 1) / 2 = ((n : ℝ) + 1) / 2 by ring, h1, h2]
  field_simp
  ring

/-- For a single far claimant (`|f − c| ≥ 2√2`) the wall never binds under the cap: the route
radius is the capped cosecant of the angle to `η_f`, on the whole sphere. -/
theorem routeRad_singleton_far {d : ℕ} (c : E d) {f : E d} (hf : 2 * Real.sqrt 2 ≤ dist f c)
    (u : E d) : routeRad c {f} u = cscCap (angle u (dir c f)) := by
  have hwall : Real.sqrt 2 ≤ wallRad c {f} u := by
    simp only [wallRad, Finset.singleton_nonempty, dite_true, Finset.inf'_singleton]
    split_ifs with hcos
    · rw [le_div_iff₀ hcos]
      have hc1 : Real.cos (angle u (f - c)) ≤ 1 := Real.cos_le_one _
      have hs : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
      nlinarith
    · exact le_rfl
  simp only [routeRad, dirs, Finset.image_singleton, alphaE_singleton, min_eq_right hwall]
  exact min_eq_right (cscCap_le_sqrt_two _)

/-- `M_cap({f})` of a single far claimant as a polar integral about `η_f`:
`(∫_0^{π/2} f_cap(x) sin^{d−2}x dx) / ∫_0^π sin^{d−2}`, the cut being the open hemisphere
`{∠(u, η_f) < π/2}` (`d ≥ 2`). -/
theorem Mcap_singleton_far_eq_integral {d : ℕ} (hd : 2 ≤ d) (c : E d) {f : E d}
    (hf : 2 * Real.sqrt 2 ≤ dist f c) :
    Mcap d c {f} = (∫ x in (0 : ℝ)..(π / 2), fcap d x * Real.sin x ^ (d - 2)) /
      ∫ x in (0 : ℝ)..π, Real.sin x ^ (d - 2) := by
  have hfc : f ≠ c := by
    rintro rfl
    rw [dist_self] at hf
    have : 0 < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
    linarith
  set η := dir c f with hηdef
  have hη : ‖η‖ = 1 := norm_dir hfc
  set g : ℝ → ℝ := (Iio (π / 2)).indicator (fcap d) with hgdef
  have hgm : Measurable g :=
    (((measurable_cscCap.pow_const d).const_mul (K d)).sub measurable_const).indicator
      measurableSet_Iio
  have hbound : ∀ x ∈ Icc (0 : ℝ) π, |g x| ≤ K d * Real.sqrt 2 ^ d + 2 := by
    intro x hx
    have h1 := one_le_cscCap hx.1 hx.2
    have h2 := cscCap_le_sqrt_two x
    have hK := K_pos d
    have hp1 : 1 ≤ cscCap x ^ d := one_le_pow₀ h1
    have hp2 : cscCap x ^ d ≤ Real.sqrt 2 ^ d := pow_le_pow_left₀ (by linarith) h2 d
    simp only [hgdef, Set.indicator]
    split_ifs
    · rw [fcap, abs_le]
      constructor <;> nlinarith
    · rw [abs_zero]; positivity
  have hS : ∀ u : sphere (0 : E d) 1,
      (0 < maxCos (dirs c {f}) (u : E d)) ↔ angle (u : E d) η < π / 2 := by
    intro u
    simp only [maxCos, dirs, Finset.image_singleton, Finset.singleton_nonempty, dite_true,
      Finset.sup'_singleton]
    rw [← not_le, ← not_le, inner_nonpos_iff_pi_div_two_le_angle]
  have hpolar := integral_angle_eq hd hη hgm hbound
  have hL : Mcap d c {f} = ∫ u, g (angle (u : E d) η) ∂(omega d) := by
    rw [Mcap, ← integral_indicator (measurableSet_served _)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    simp only [hgdef, Set.indicator, mem_ofPred_eq, mem_Iio, hS u]
    split_ifs
    · rw [routeRad_singleton_far c hf, fcap]
    · rfl
  rw [hL, hpolar]
  congr 1
  have hmul : (fun x => g x * Real.sin x ^ (d - 2)) =
      (Iio (π / 2)).indicator (fun x => fcap d x * Real.sin x ^ (d - 2)) := by
    funext x
    simp only [hgdef, Set.indicator]
    split_ifs <;> simp
  rw [hmul, intervalIntegral.integral_of_le Real.pi_pos.le,
    intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    setIntegral_indicator measurableSet_Iio, integral_Ioc_eq_integral_Ioo]
  congr 2
  ext x
  simp only [mem_inter_iff, mem_Ioc, mem_Iio, mem_Ioo]
  constructor
  · rintro ⟨⟨h0, -⟩, h2⟩; exact ⟨h0, h2⟩
  · rintro ⟨h0, h2⟩; exact ⟨⟨h0, by linarith [Real.pi_pos]⟩, h2⟩

/-- The quantitative `k = 0` floor: `M_cap({f}) = a_d Ψ₁(0)` for a single far claimant.
Polar
coordinates about `η_f` (`Mcap_singleton_far_eq_integral`: the cut is the whole hemisphere,
`x₁ = 0` on every ray) and `a_d = 1/∫_0^π sin^{d−2}` (`aConst_eq_inv_integral_sin_pow`). -/
theorem Mcap_single_far_eq {d : ℕ} (hd : 3 ≤ d) (c : E d) {f : E d}
    (hf : 2 * Real.sqrt 2 ≤ dist f c) : Mcap d c {f} = aConst d * Psi1 d 0 := by
  rw [Mcap_singleton_far_eq_integral (by omega) c hf, aConst_eq_inv_integral_sin_pow hd, Psi1,
    intervalIntegral.integral_same, zero_add, one_div_mul_eq_div]

end Sausage
