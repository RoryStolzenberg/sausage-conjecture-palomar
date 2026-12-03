module

public import SausageLean.EndCell
public import SausageLean.PairClosed

@[expose] public section

/-!
# The low rungs of the Key Proposition: `γ₀`, `Γ₂`'s closed form, the antipodal pair

The Key Proposition on admissible lists, at every `d ≥ 5`, is assembled in the full
formalization (`key_proposition_le_three`, `key_proposition_pos_le_three`, `ladder_rung_list`;
the copies at the fixed dimension of this entry are in `FixedDim/Spine.lean`). This file holds
the pieces of its low rungs that need no certificate:

* `gamma0 = arccos(3/4)`, the near separation;
* `pair_rung_closed`: the closed form of `Γ₂` on `[π/2, π]` (the identity; its
  sign is `gamma2Closed_nonneg` / `gamma2Closed_pos`, `Analytic.lean`);
* `collinear_of_antipodal_pair`: the antipodal pair without far claimants.

The END identity (`k = 1`) and `thetaCode_pair_eq_zero_of_antipodal` are in `EndCell.lean`.
-/

open MeasureTheory Metric Set InnerProductGeometry
open scoped RealInnerProductSpace Real

noncomputable section

namespace Sausage

/-- `γ₀ = arccos(3/4)`, the near separation. -/
abbrev gamma0 : ℝ := Real.arccos (3 / 4)

theorem gamma0_pos : 0 < gamma0 := by
  unfold gamma0; rw [Real.arccos_pos]; norm_num

theorem gamma0_le_half_pi : gamma0 ≤ π / 2 := by
  unfold gamma0
  have := Real.arccos_le_arccos (x := 0) (y := 3 / 4) (by norm_num)
  rwa [Real.arccos_zero] at this

/-! ### `k = 2`: the closed form of `Γ₂` on `[π/2, π]` -/

/-- **The two-claimant closed form, the identity** (every `d ≥ 3`): for a
pair at angle `γ ∈ [90°, 180°]`, `𝔐({η, η'}, 2) = [(π − γ) − K_d cot(γ/2)]/π`. Proved as
`pair_rung_closed_aux` (`PairClosed.lean`: the rank-2 reduction — the law of the
projection onto the pair's plane, the `csc²` collapse, the anchor `J(90°) = π/K_d`). Its sign is `gamma2Closed_nonneg` /
`gamma2Closed_pos` (`Analytic.lean`). -/
theorem pair_rung_closed {d : ℕ} (hd : 3 ≤ d) {η η' : E d} (hη : ‖η‖ = 1) (hη' : ‖η'‖ = 1)
    (h1 : π / 2 ≤ angle η η') :
    Mnear d {η, η'} 2 = gamma2Closed d (angle η η') :=
  pair_rung_closed_aux hd hη hη' h1

/-! ### The antipodal pair without far claimants -/

/-- A pair of unit vectors that is not antipodal has `θ > 0`: the open set
`{⟨u, η⟩ < 0, ⟨u, η'⟩ < 0}` contains the direction of `−(η + η')`. -/
private lemma aux_kp_thetaCode_pair_pos {d : ℕ} (hd : 1 ≤ d) {η η' : E d} (hη : ‖η‖ = 1)
    (hη' : ‖η'‖ = 1) (hne : η' ≠ -η) : 0 < thetaCode {η, η'} := by
  have hgt : -1 < ⟪η, η'⟫ := by
    rcases (neg_le_of_abs_le ((abs_real_inner_le_norm η η').trans (by rw [hη, hη', one_mul]))
      ).lt_or_eq with h | h
    · exact h
    · exfalso
      apply hne
      have h0 : ‖η + η'‖ ^ 2 = 0 := by
        rw [norm_add_sq_real, hη, hη', ← h]; norm_num
      rw [eq_neg_iff_add_eq_zero, add_comm]
      exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h0)
  set w : E d := -(η + η') with hw
  have hwη : ⟪w, η⟫ < 0 := by
    rw [hw, inner_neg_left, inner_add_left, real_inner_self_eq_norm_sq, hη, real_inner_comm]
    linarith
  have hwη' : ⟪w, η'⟫ < 0 := by
    rw [hw, inner_neg_left, inner_add_left, real_inner_self_eq_norm_sq, hη']
    linarith
  have hw0 : w ≠ 0 := by
    intro h0; rw [h0, inner_zero_left] at hwη; exact lt_irrefl _ hwη
  have hwpos : 0 < ‖w‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hw0)
  have hu0 : ‖w‖⁻¹ • w ∈ sphere (0 : E d) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hw0)]
  set O : Set (sphere (0 : E d) 1) :=
    {u | ⟪(u : E d), η⟫ < 0} ∩ {u | ⟪(u : E d), η'⟫ < 0}
  have hO : IsOpen O :=
    (isOpen_lt (continuous_subtype_val.inner continuous_const) continuous_const).inter
      (isOpen_lt (continuous_subtype_val.inner continuous_const) continuous_const)
  have hOne : O.Nonempty := by
    refine ⟨⟨_, hu0⟩, ?_, ?_⟩
    · show ⟪‖w‖⁻¹ • w, η⟫ < 0
      rw [real_inner_smul_left]; exact mul_neg_of_pos_of_neg hwpos hwη
    · show ⟪‖w‖⁻¹ • w, η'⟫ < 0
      rw [real_inner_smul_left]; exact mul_neg_of_pos_of_neg hwpos hwη'
  have hsub : O ⊆ {u : sphere (0 : E d) 1 | π / 2 ≤ alphaE {η, η'} (u : E d)} := by
    intro u hu
    refine (half_pi_le_alphaE_iff_forall (Finset.insert_nonempty _ _) _).2 fun ζ hζ => ?_
    rcases Finset.mem_insert.1 hζ with rfl | hζ
    · exact hu.1.le
    · rw [Finset.mem_singleton.1 hζ]; exact hu.2.le
  have hpos := (omega_pos_of_isOpen hd hO hOne).trans_le (measure_mono hsub)
  unfold thetaCode
  rw [measureReal_def]
  exact ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)

/-- **Antipodal pair, collinearity half**: a cell whose two near claimants are antipodal
(`θ(E_i) = 0` at `k = 2`) and which has no far claimant has all centres on one line
(confinement (i), `Claimants.lean`: every `b − c_i` lies in the span of the claimant directions, here a line). -/
theorem collinear_of_antipodal_pair {d : ℕ} (hd : 1 ≤ d) (C : Finset (E d)) {c : E d}
    (hc : c ∈ C) (hfar : farClaimants C c = ∅) (hk : nearArity C c = 2)
    (hθ : thetaCode (nearCode C c) = 0) : Collinear ℝ (C : Set (E d)) := by
  classical
  obtain ⟨p, q, hpq, hnear⟩ := Finset.card_eq_two.1 hk
  have hcl : claimants C c = {p, q} := by
    rw [← (nearClaimants_disjUnion_farClaimants C c).1, hfar, Finset.union_empty, hnear]
  have hpc : p ≠ c := (Finset.mem_filter.1 (hcl ▸ Finset.mem_insert_self p {q} :
    p ∈ claimants C c)).2.2.1
  have hqc : q ≠ c := (Finset.mem_filter.1 (hcl ▸ (by simp : q ∈ ({p, q} : Finset (E d))) :
    q ∈ claimants C c)).2.2.1
  have hcode : nearCode C c = {dir c p, dir c q} := by
    rw [nearCode, hnear, Finset.image_insert, Finset.image_singleton]
  have hanti : dir c q = -dir c p := by
    by_contra hne
    have := aux_kp_thetaCode_pair_pos hd (norm_dir hpc) (norm_dir hqc) hne
    rw [← hcode, hθ] at this
    exact lt_irrefl _ this
  have hspan : claimantSpan C c ≤ Submodule.span ℝ {dir c p} := by
    rw [claimantSpan, claimantDirs, hcl, Finset.image_insert, Finset.image_singleton, hanti,
      Submodule.span_le]
    intro x hx
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact Submodule.mem_span_singleton_self _
    · exact Submodule.neg_mem _ (Submodule.mem_span_singleton_self _)
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨c, dir c p, fun b hb => ?_⟩
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (hspan (sub_mem_claimantSpan C hc hb))
  exact ⟨r, by rw [hr, vadd_eq_add, sub_add_cancel]⟩

/-! **Antipodal pair, the identity** (`mu_antipodal_pair`) lives in the full formalization. -/

end Sausage
