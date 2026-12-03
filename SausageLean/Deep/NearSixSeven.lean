module

public import SausageLean.Deep.Facet
public import SausageLean.Deep.Bridge
public import SausageLean.Deep.StarPolar
public import SausageLean.Deep.CapIntegral
public import SausageLean.Deep.Tri
public import SausageLean.Deep.Tri6

@[expose] public section

/-!
# The near part is non-negative for `d ∈ {6, 7}`

`I_b ≥ 0` for every facet claimant `b` of every cell of a packing at `d ∈ {6, 7}`. The cases
(a) `ℓ ≥ τ_d` and (b) `ℓ < τ_d`, `f_b ∉ H_i` are pointwise exactly as for the near part
at `d ≥ 8` (`NearPart.lean`), with `τ_d² ≤ 4/3` from `Deep/Consts.lean`. Case (c), `ℓ < τ_d`,
`f_b ∈ H_i`:

* the near base is the base of the facet model with rows indexed by the other claimants
  (`nearBase_eq_base`, `Deep/Bridge.lean`), every row has `rowH > 0`, and a point on one / two
  walls is at distance `≥ ρ₂ / ρ₃` from the foot ((R2), (R3));
* polar coordinates about the foot (`integral_star_near`, `Deep/StarPolar.lean`) with the
  explicit exit radius `exitR` (`Deep/Model.lean`): `I_b = ∫_{S(W)} N_d(R(u); ℓ) dσ(u)`;
* the pieces (`integral_nonneg_of_pieces`): off the caps of `capIdx`, `R(u) ≥ ρ₃` and
  `N_d(R(u)) ≥ N_d(ρ₃) ≥ 0` (`rho3_le_exitR_of_not_mem_cap`, `Nprofile_mono_of_tau_sq_le`,
  `Nprofile_rho3_nonneg`); the caps are pairwise disjoint (`eq_of_mem_cap_of_mem_cap`); on the
  cap of row `i`, `R(u) = q_i / cos` exactly (`exitR_of_mem_cap`), so the cap integral is
  `∫_0^{A} N_d(q_i sec x) sin^{d−3} x dx` up to a positive constant
  (`integral_cap_toSphere_nonneg`, `Deep/CapIntegral.lean`), which is **(TRI-d)**
  (`tri_six`, `tri_seven`) at `q_i ∈ [ρ₂, ρ₃)` (`rho2_le_hq_of_mem_capIdx`, `mem_capIdx_iff`).

Main result: `near_part_nonneg_six_seven_proof`, binder-identical to `DeepHull.lean`'s
`near_part_nonneg_six_seven`, axiom-clean.
-/

open MeasureTheory Metric Set

open scoped RealInnerProductSpace Real

noncomputable section

namespace Sausage.Deep

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [MeasurableSpace W]
  [BorelSpace W] {ι : Type*}

/-- `u ↦ ⟨u, v⟩` is measurable. -/
private lemma aux_ns_measurable_inner (v : W) : Measurable fun u : W => ⟪u, v⟫ :=
  (continuous_id.inner continuous_const).measurable

/-- `u ↦ rowR m h i u` is measurable. -/
theorem measurable_rowR (m : ι → W) (h : ι → ℝ) (i : ι) : Measurable fun u : W => rowR m h i u := by
  unfold rowR
  exact Measurable.ite (measurableSet_lt measurable_const (aux_ns_measurable_inner _))
    (measurable_const.min (measurable_const.div (aux_ns_measurable_inner _))) measurable_const

/-- `u ↦ exitR s m h u` is measurable. -/
theorem measurable_exitR (s : Finset ι) (m : ι → W) (h : ι → ℝ) :
    Measurable fun u : W => exitR s m h u := by
  classical
  unfold exitR
  induction s using Finset.induction_on with
  | empty => simp only [Finset.fold_empty]; exact measurable_const
  | insert a s ha ih =>
    simp only [Finset.fold_insert ha]
    exact (measurable_rowR m h a).min ih

/-- The cap of a row is a measurable set. -/
theorem measurableSet_cap (m : ι → W) (h : ι → ℝ) (ρ : ℝ) (i : ι) :
    MeasurableSet (cap m h ρ i) :=
  measurableSet_lt measurable_const ((aux_ns_measurable_inner _).div_const _)

/-- **The near part is non-negative for `d ∈ {6, 7}`** (binder-identical to `DeepHull.lean`'s
`near_part_nonneg_six_seven`). -/
theorem near_part_nonneg_six_seven_proof {d : ℕ} (hd : 6 ≤ d) (hd' : d ≤ 7) {C : Finset (E d)}
    (hC : IsPacking C) {c : E d} (hc : c ∈ C) {b : E d} (hb : b ∈ claimants C c) :
    0 ≤ nearIntegral d C c b := by
  classical
  have hbc : b ≠ c := (Finset.mem_filter.1 hb).2.2.1
  have hℓ1 := one_le_wallDist hC hc hb
  have hℓ0 : 0 < wallDist c b := by linarith
  have hℓdef : wallDist c b = dist b c / 2 := rfl
  rcases le_or_gt (tau d) (wallDist c b) with hτ | hτ
  · exact nearIntegral_nonneg_of_tau_le (by omega) C c b hτ
  have hτ2 := tau_sq_le_four_thirds_of_six_seven hd hd'
  have hτ3 := tau_sq_le_three_halves_of_six_seven hd hd'
  have hℓ2 : wallDist c b ^ 2 < tau d ^ 2 := pow_lt_pow_left₀ hτ hℓ0.le two_ne_zero
  have hρ : wallDist c b ^ 2 + rho2 (wallDist c b) ^ 2 = 4 / 3 := by
    unfold rho2; rw [Real.sq_sqrt (by linarith)]; ring
  have hoff : ∀ p : (ℝ ∙ dir c b)ᗮ, rho2 (wallDist c b) ≤ ‖p‖ →
      0 ≤ 1 - T d * ((dist b c / 2) ^ 2 + ‖p‖ ^ 2) ^ (-(d : ℝ) / 2) := by
    intro p hp
    have : rho2 (wallDist c b) ^ 2 ≤ ‖p‖ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hp 2
    exact near_integrand_nonneg (ℓ := wallDist c b) (by omega) (by linarith)
  by_cases hf : wallFoot c b ∈ voronoiCell C c
  swap
  · rw [nearIntegral_eq]
    refine setIntegral_nonneg (measurableSet_nearBase C c b) fun p hp => hoff p ?_
    exact rho2_le_norm_of_wallFoot_not_mem hC hc hb hf hp.2
  -- case (c): the facet model
  set ℓ := wallDist c b with hℓ
  set W := (ℝ ∙ dir c b)ᗮ
  set s := rowIdx C c b
  set m := rowM c b
  set h := rowH c b
  set ρ₃ := rho3 ℓ with hρ₃
  have hℓ23 : ℓ < 2 / Real.sqrt 3 := by
    have h43 : 2 / Real.sqrt 3 = Real.sqrt (4 / 3) := by
      rw [show (4 : ℝ) / 3 = 2 ^ 2 / 3 by norm_num, Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 3),
        Real.sqrt_sq (by norm_num)]
    rw [h43]
    exact Real.lt_sqrt hℓ0.le |>.2 (by linarith)
  have hh : ∀ i ∈ s, 0 < h i := fun i hi => rowH_pos hC hc hb hf hℓ23 hi
  have hℓsq : ℓ ^ 2 < 3 / 2 := by linarith
  have hρ0 : 0 < ρ₃ := rho3_pos hℓsq
  have hρ1 : ρ₃ ≤ 1 := (rho3_lt_one hℓ1).le
  have hρ3sq : ℓ ^ 2 + ρ₃ ^ 2 = 3 / 2 := sq_add_rho3_sq hℓsq.le
  have hρ3 : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ p, tight m h i p → tight m h j p → ρ₃ ≤ ‖p‖ :=
    fun i hi j hj hij p hpi hpj => rho3_le_norm_of_tight_of_tight hC hc hb hi hj hij hpi hpj
  have hρ2 : ∀ i ∈ s, ∀ p, tight m h i p → rho2 ℓ ≤ ‖p‖ :=
    fun i hi p hpi => rho2_le_norm_of_tight hC hc hb hi hpi
  have hfr : Module.finrank ℝ W = d - 1 :=
    finrank_orthogonal_singleton (by omega) (ne_zero_of_norm_eq_one (norm_dir hbc))
  have hfr2 : 2 ≤ Module.finrank ℝ W := by omega
  have : Nontrivial W := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  -- the radial function
  set R : sphere (0 : W) 1 → ℝ := fun u => exitR s m h (u : W) with hRdef
  have hRm : Measurable R := (measurable_exitR s m h).comp measurable_subtype_coe
  have hR0 : ∀ u, 0 ≤ R u := fun u => (exitR_pos hh _).le
  have hR1 : ∀ u, R u ≤ 1 := fun u => exitR_le_one s m h _
  have hstar : ∀ u : sphere (0 : W) 1, ∀ t : ℝ, 0 < t → (t • (u : W) ∈ nearBase C c b ↔ t ≤ R u) := by
    intro u t ht
    rw [nearBase_eq_base C hc b]
    exact mem_base_smul_iff hh (norm_eq_of_mem_sphere u) ht.le
  have hpolar := integral_star_near (W := W) (by omega : 2 ≤ d) hfr (measurableSet_nearBase C c b)
    (fun p hp => mem_closedBall_zero_iff.2 hp.1) hRm hR0 hR1 hstar hℓ0
  rw [nearIntegral_eq, ← hℓdef, hpolar]
  -- the pieces
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (continuous_Nprofile d hℓ0).continuousOn
  have hNm : Measurable (Nprofile d ℓ) := (continuous_Nprofile d hℓ0).measurable
  set J := capIdx s m h ρ₃
  set A : E d → Set (sphere (0 : W) 1) := fun i => {u | (u : W) ∈ cap m h ρ₃ i} with hAdef
  refine integral_nonneg_of_pieces (hNm.comp hRm) (M := M) ?_ J (A := A) ?_ ?_ ?_ ?_
  · intro u
    have := hM (R u) ⟨hR0 u, hR1 u⟩
    simpa [Real.norm_eq_abs] using this
  · intro i _
    exact measurable_subtype_coe (measurableSet_cap m h ρ₃ i)
  · intro i hi j hj hij
    refine Set.disjoint_left.2 fun u hui huj => hij ?_
    exact eq_of_mem_cap_of_mem_cap hh hρ0 hρ1 hρ3 (norm_eq_of_mem_sphere u) hi hj hui huj
  · intro u hu
    have hRu : ρ₃ ≤ R u :=
      rho3_le_exitR_of_not_mem_cap hh hρ0 hρ1 hρ3 (norm_eq_of_mem_sphere u) fun i hi => hu i hi
    have h1 : Nprofile d ℓ ρ₃ ≤ Nprofile d ℓ (R u) :=
      Nprofile_mono_of_tau_sq_le (by omega) hℓ0 hρ0.le hRu (by rw [hρ3sq]; exact hτ3)
    have h2 : 0 ≤ Nprofile d ℓ ρ₃ := Nprofile_rho3_nonneg hd hd' hℓ1 hℓsq.le
    exact h2.trans h1
  · intro i hi
    obtain ⟨his, hmi, hqi, _⟩ := mem_capIdx_iff.1 hi
    set q := hq m h i with hqdef
    have hq2 : rho2 ℓ ≤ q := rho2_le_hq_of_mem_capIdx hh hρ2 hi
    have hq0 : 0 < q := lt_of_lt_of_le (Real.sqrt_pos.2 (by linarith)) hq2
    set e : W := ‖m i‖⁻¹ • m i with hedef
    have hmi0 : 0 < ‖m i‖ := norm_pos_iff.2 hmi
    have he : ‖e‖ = 1 := by
      rw [hedef, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hmi0, inv_mul_cancel₀ hmi0.ne']
    have hinner : ∀ u : W, ⟪u, e⟫ = ⟪u, m i⟫ / ‖m i‖ := fun u => by
      rw [hedef, inner_smul_right, div_eq_inv_mul]
    -- the cap integral in the consumer form
    have hset : ∫ u in A i, Nprofile d ℓ (R u) ∂((volume : Measure W).toSphere) =
        ∫ u, (if q / ρ₃ < ⟪(u : W), e⟫ then Nprofile d ℓ (q / ⟪(u : W), e⟫) else 0)
          ∂((volume : Measure W).toSphere) := by
      have hAm : MeasurableSet (A i) := measurable_subtype_coe (measurableSet_cap m h ρ₃ i)
      rw [← integral_indicator hAm]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      rw [Set.indicator_apply]
      beta_reduce
      rw [hinner (u : W)]
      by_cases hu : u ∈ A i
      · have hu' : q / ρ₃ < ⟪(u : W), m i⟫ / ‖m i‖ := mem_cap_iff.1 hu
        simp only [hu, hu', ↓reduceIte]
        congr 1
        exact exitR_of_mem_cap hh hρ0 hρ1 hρ3 (norm_eq_of_mem_sphere u) hi hu
      · have hu' : ¬ (q / ρ₃ < ⟪(u : W), m i⟫ / ‖m i‖) := fun h' => hu (mem_cap_iff.2 h')
        simp only [hu, hu', ↓reduceIte]
    rw [hset]
    refine integral_cap_toSphere_nonneg hfr2 he hq0 hqi hρ1 hNm (M := M) ?_ ?_
    · intro t ht
      have := hM t ⟨hq0.le.trans ht.1, ht.2.trans hρ1⟩
      simpa [Real.norm_eq_abs] using this
    · have hexp : Module.finrank ℝ W - 2 = d - 3 := by omega
      rw [hexp]
      obtain rfl | rfl : d = 6 ∨ d = 7 := by omega
      · exact tri_six hℓ1 hτ hq2 hqi
      · exact tri_seven hℓ1 hτ hq2 hqi

-- `DeepHull.lean` imports this file and proves
-- `Sausage.near_part_nonneg_six_seven` by this theorem (so the statement check is that definition).

/-- info: 'Sausage.Deep.near_part_nonneg_six_seven_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms near_part_nonneg_six_seven_proof

end Sausage.Deep
