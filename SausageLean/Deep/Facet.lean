module

public import SausageLean.Deep.Model

@[expose] public section

/-!
# The facet model's geometry (the near-part bound at `d ∈ {6, 7}`)

Everything here is linear algebra and convexity in a finite-dimensional inner product space
`W`; no measure theory. Hypotheses on the model (`s`, `m`, `h`):

* `hh : ∀ i ∈ s, 0 < h i` — the origin (the foot) is strictly inside every row;
* `hρ3 : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ p, tight m h i p → tight m h j p → ρ₃ ≤ ‖p‖` — a point
  on two walls is at distance `≥ ρ₃` from the foot ((R3) in wall coordinates, `Deep/Bridge.lean`);
* `hρ : 0 < ρ₃`, `ρ₃ ≤ 1`.

The chain: the star property `mem_base_smul_iff`; a direction with
`exitR u < 1` exits on a tight row (`exitR_eq_of_lt_one`); a direction with `exitR u < ρ₃`
lies in the cap of a row of `capIdx` (`mem_cap_of_exitR_lt`): the hyperplane foot is inside
the facet, else the segment from the exit point to the foot crosses a third wall at a point of
norm `< ρ₃` (the norm along a segment in the hyperplane is monotone from the foot,
`norm_sq_of_tight`); on such a cap the exit radius is exactly `hq i / cos` (`exitR_of_mem_cap`);
two such caps are disjoint (`eq_of_mem_cap_of_mem_cap`: the common exit point would be on two
walls); off every cap the exit radius is `≥ ρ₃` (`rho3_le_exitR_of_not_mem_cap`).
-/

open Set

open scoped RealInnerProductSpace

noncomputable section

namespace Sausage.Deep

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
variable {ι : Type*} {s : Finset ι} {m : ι → W} {h : ι → ℝ}

/-! ### The star property -/

theorem rowR_pos {i : ι} (hh : 0 < h i) (u : W) : 0 < rowR m h i u := by
  unfold rowR
  split_ifs with ha
  · exact lt_min one_pos (div_pos hh ha)
  · exact one_pos

theorem exitR_pos (hh : ∀ i ∈ s, 0 < h i) (u : W) : 0 < exitR s m h u := by
  unfold exitR
  exact (Finset.lt_fold_min _).2 ⟨one_pos, fun i hi => rowR_pos (hh i hi) u⟩

/-- The near base is star-shaped about the origin with radial function `exitR`. -/
theorem mem_base_smul_iff (hh : ∀ i ∈ s, 0 < h i) {u : W} (hu : ‖u‖ = 1) {t : ℝ}
    (ht : 0 ≤ t) : t • u ∈ base s m h ↔ t ≤ exitR s m h u := by
  rw [mem_base_iff, mem_rows_iff, norm_smul, Real.norm_of_nonneg ht, hu, mul_one, le_exitR_iff]
  apply and_congr_right
  intro ht1
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  rw [real_inner_smul_left]
  unfold rowR
  split_ifs with ha
  · rw [le_min_iff, le_div_iff₀ ha]
    exact ⟨fun h' => ⟨ht1, h'⟩, fun h' => h'.2⟩
  · refine ⟨fun _ => ht1, fun _ => ?_⟩
    push Not at ha
    have := hh i hi
    have := mul_nonpos_of_nonneg_of_nonpos ht ha
    linarith

/-- A direction with exit radius `< 1` exits on a row: the minimum is attained at some active
row `i`, and the exit point `exitR u • u` is tight for it. -/
theorem exitR_eq_of_lt_one {u : W} (hR : exitR s m h u < 1) :
    ∃ i ∈ s, 0 < ⟪u, m i⟫ ∧ exitR s m h u = h i / ⟪u, m i⟫ := by
  have key : 1 ≤ exitR s m h u ∨ ∃ i ∈ s, rowR m h i u ≤ exitR s m h u := by
    have := le_refl (exitR s m h u)
    unfold exitR at this ⊢
    exact (Finset.fold_min_le _).1 this
  rcases key with h1 | ⟨i, hi, hiR⟩
  · linarith
  have heq : exitR s m h u = rowR m h i u := le_antisymm (exitR_le_rowR s m h u hi) hiR
  have hlt : rowR m h i u < 1 := heq ▸ hR
  unfold rowR at hlt heq
  split_ifs at hlt heq with ha
  · have hb : h i / ⟪u, m i⟫ < 1 := (min_lt_iff.1 hlt).resolve_left (lt_irrefl 1)
    exact ⟨i, hi, ha, heq.trans (min_eq_right hb.le)⟩
  · exact absurd hlt (lt_irrefl 1)

theorem tight_smul_of_exitR_eq {u : W} {i : ι} (hi : 0 < ⟪u, m i⟫)
    (hR : exitR s m h u = h i / ⟪u, m i⟫) : tight m h i (exitR s m h u • u) := by
  unfold tight
  rw [real_inner_smul_left, hR, div_mul_cancel₀ _ hi.ne']

/-! ### The hyperplane foot -/

theorem tight_hfoot {i : ι} (hm : m i ≠ 0) : tight m h i (hfoot m h i) := by
  unfold tight hfoot
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
  have : ‖m i‖ ≠ 0 := norm_ne_zero_iff.2 hm
  field_simp

theorem norm_hfoot {i : ι} (hm : m i ≠ 0) (hh : 0 ≤ h i) : ‖hfoot m h i‖ = hq m h i := by
  unfold hfoot hq
  rw [norm_smul, Real.norm_of_nonneg (div_nonneg hh (sq_nonneg _))]
  have : ‖m i‖ ≠ 0 := norm_ne_zero_iff.2 hm
  field_simp

omit [InnerProductSpace ℝ W] in
theorem hq_nonneg {i : ι} (hh : 0 ≤ h i) : 0 ≤ hq m h i := by
  exact div_nonneg hh (norm_nonneg _)

/-- Pythagoras on the hyperplane: for `p` on the `i`-th wall,
`‖p‖² = hq i² + ‖p − hfoot i‖²`. -/
theorem norm_sq_of_tight {i : ι} (hm : m i ≠ 0) {p : W} (hp : tight m h i p) :
    ‖p‖ ^ 2 = hq m h i ^ 2 + ‖p - hfoot m h i‖ ^ 2 := by
  have hmn : ‖m i‖ ≠ 0 := norm_ne_zero_iff.2 hm
  have hf : ⟪hfoot m h i, m i⟫ = h i := tight_hfoot hm
  have hpm : ⟪p, m i⟫ = h i := hp
  have hperp : ⟪hfoot m h i, p - hfoot m h i⟫ = 0 := by
    have e1 : ⟪hfoot m h i, p⟫ = h i / ‖m i‖ ^ 2 * h i := by
      unfold hfoot; rw [real_inner_smul_left, real_inner_comm, hpm]
    have e2 : ⟪hfoot m h i, hfoot m h i⟫ = h i / ‖m i‖ ^ 2 * h i := by
      nth_rewrite 1 [hfoot]
      rw [real_inner_smul_left, real_inner_comm (hfoot m h i) (m i), hf]
    rw [inner_sub_right, e1, e2, sub_self]
  have hn : ‖hfoot m h i‖ ^ 2 = hq m h i ^ 2 := by
    unfold hfoot hq
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    field_simp
  calc ‖p‖ ^ 2 = ‖hfoot m h i + (p - hfoot m h i)‖ ^ 2 := by rw [add_sub_cancel]
    _ = ‖hfoot m h i‖ ^ 2 + 2 * ⟪hfoot m h i, p - hfoot m h i⟫ + ‖p - hfoot m h i‖ ^ 2 :=
        norm_add_sq_real _ _
    _ = hq m h i ^ 2 + ‖p - hfoot m h i‖ ^ 2 := by rw [hperp, hn]; ring

/-- The hyperplane's distance is at least any lower bound valid on the whole wall. -/
theorem le_hq_of_forall_tight {i : ι} (hm : m i ≠ 0) (hh : 0 ≤ h i) {ρ : ℝ}
    (hρ : ∀ p, tight m h i p → ρ ≤ ‖p‖) : ρ ≤ hq m h i := by
  have := hρ _ (tight_hfoot hm)
  rwa [norm_hfoot hm hh] at this

/-- The crossing step: if `y` is on the `i`-th wall and row `j` separates `y` from the
hyperplane foot `hfoot i` (one satisfies it, the other violates it strictly), the segment between
them meets the `j`-th wall at a point of the `i`-th wall no farther from the origin than `y`
(the norm on the `i`-th wall grows with the distance from its foot, `norm_sq_of_tight`). -/
private lemma aux_fc_cross {i j : ι} (hm : m i ≠ 0) {y : W} (hy : tight m h i y)
    (hAB : (⟪hfoot m h i, m j⟫ ≤ h j ∧ h j < ⟪y, m j⟫) ∨
      (⟪y, m j⟫ ≤ h j ∧ h j < ⟪hfoot m h i, m j⟫)) :
    ∃ z, tight m h i z ∧ tight m h j z ∧ ‖z‖ ≤ ‖y‖ := by
  set A := ⟪hfoot m h i, m j⟫ with hA
  set B := ⟪y, m j⟫ with hB
  obtain ⟨σ, hσ0, hσ1, hσ⟩ : ∃ σ : ℝ, 0 ≤ σ ∧ σ ≤ 1 ∧ A + σ * (B - A) = h j := by
    rcases hAB with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hBA : 0 < B - A := by linarith
      refine ⟨(h j - A) / (B - A), div_nonneg (by linarith) hBA.le,
        (div_le_one hBA).2 (by linarith), ?_⟩
      rw [div_mul_cancel₀ _ hBA.ne']
      ring
    · have hAB' : 0 < A - B := by linarith
      refine ⟨(A - h j) / (A - B), div_nonneg (by linarith) hAB'.le,
        (div_le_one hAB').2 (by linarith), ?_⟩
      rw [show B - A = -(A - B) by ring, mul_neg, div_mul_cancel₀ _ hAB'.ne']
      ring
  have hf : ⟪hfoot m h i, m i⟫ = h i := tight_hfoot hm
  have hyi : ⟪y, m i⟫ = h i := hy
  have hzi : tight m h i (hfoot m h i + σ • (y - hfoot m h i)) := by
    unfold tight
    rw [inner_add_left, real_inner_smul_left, inner_sub_left, hyi, hf]
    ring
  refine ⟨hfoot m h i + σ • (y - hfoot m h i), hzi, ?_, ?_⟩
  · unfold tight
    rw [inner_add_left, real_inner_smul_left, inner_sub_left, ← hA, ← hB]
    exact hσ
  · have hz := norm_sq_of_tight hm hzi
    have hy2 := norm_sq_of_tight hm hy
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hσ0, mul_pow] at hz
    have hs2 : σ ^ 2 ≤ 1 := by nlinarith
    have : σ ^ 2 * ‖y - hfoot m h i‖ ^ 2 ≤ ‖y - hfoot m h i‖ ^ 2 := by
      nlinarith [sq_nonneg ‖y - hfoot m h i‖]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by linarith)

/-- Membership in `capIdx`, unfolded (used before the public `mem_capIdx_iff`). -/
private lemma aux_fc_mem_capIdx_iff {ρ : ℝ} {i : ι} :
    i ∈ capIdx s m h ρ ↔ i ∈ s ∧ m i ≠ 0 ∧ hq m h i < ρ ∧ hfoot m h i ∈ rows s m h := by
  classical
  unfold capIdx
  rw [Finset.mem_filter]

/-- The cap facts: on the cap of a row of `capIdx`, the hyperplane distance and the cosine are
positive, the row is active along `u`, `hq i / cos = h i / ⟨u, m i⟩`, and `hq i / cos < ρ₃`. -/
private lemma aux_fc_cap (hh : ∀ i ∈ s, 0 < h i) {ρ₃ : ℝ} (hρ0 : 0 < ρ₃) {u : W} {i : ι}
    (hi : i ∈ capIdx s m h ρ₃) (hui : u ∈ cap m h ρ₃ i) :
    0 < ⟪u, m i⟫ ∧ hq m h i / (⟪u, m i⟫ / ‖m i‖) = h i / ⟪u, m i⟫ ∧
      hq m h i / (⟪u, m i⟫ / ‖m i‖) < ρ₃ := by
  obtain ⟨his, hm, -, -⟩ := aux_fc_mem_capIdx_iff.1 hi
  have hmpos : 0 < ‖m i‖ := norm_pos_iff.2 hm
  have hqpos : 0 < hq m h i := div_pos (hh i his) hmpos
  rw [mem_cap_iff] at hui
  have hcpos : 0 < ⟪u, m i⟫ / ‖m i‖ := lt_trans (div_pos hqpos hρ0) hui
  have ha : 0 < ⟪u, m i⟫ := by
    have := mul_pos hcpos hmpos
    rwa [div_mul_cancel₀ _ hmpos.ne'] at this
  refine ⟨ha, ?_, ?_⟩
  · unfold hq
    field_simp
  · rw [div_lt_iff₀ hcpos]
    rw [div_lt_iff₀ hρ0] at hui
    linarith [mul_comm (⟪u, m i⟫ / ‖m i‖) ρ₃]

/-! ### Bad directions lie in caps -/

/-- Every direction with exit radius `< ρ₃` lies in the cap of a row of `capIdx`. -/
theorem mem_cap_of_exitR_lt (hh : ∀ i ∈ s, 0 < h i) {ρ₃ : ℝ} (hρ0 : 0 < ρ₃) (hρ1 : ρ₃ ≤ 1)
    (hρ3 : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ p, tight m h i p → tight m h j p → ρ₃ ≤ ‖p‖)
    {u : W} (hu : ‖u‖ = 1) (hR : exitR s m h u < ρ₃) :
    ∃ i ∈ capIdx s m h ρ₃, u ∈ cap m h ρ₃ i := by
  obtain ⟨i, hi, ha, hRi⟩ := exitR_eq_of_lt_one (hR.trans_le hρ1)
  have hm : m i ≠ 0 := by
    intro hm0
    rw [hm0, inner_zero_right] at ha
    exact lt_irrefl _ ha
  have hR0 := exitR_pos (m := m) hh u
  have hyt : tight m h i (exitR s m h u • u) := tight_smul_of_exitR_eq ha hRi
  have hyrows : exitR s m h u • u ∈ rows s m h :=
    ((mem_base_smul_iff hh hu hR0.le).2 le_rfl).2
  set R := exitR s m h u with hRdef
  have hyn : ‖R • u‖ = R := by rw [norm_smul, Real.norm_of_nonneg hR0.le, hu, mul_one]
  have hmpos : 0 < ‖m i‖ := norm_pos_iff.2 hm
  have hqpos : 0 < hq m h i := div_pos (hh i hi) hmpos
  have hq_le : hq m h i ≤ R := by
    have := norm_sq_of_tight hm hyt
    rw [hyn] at this
    exact (sq_le_sq₀ hqpos.le hR0.le).1 (by nlinarith [sq_nonneg ‖R • u - hfoot m h i‖])
  refine ⟨i, aux_fc_mem_capIdx_iff.2 ⟨hi, hm, hq_le.trans_lt hR, ?_⟩, ?_⟩
  · by_contra hcon
    rw [mem_rows_iff] at hcon
    push Not at hcon
    obtain ⟨j, hj, hjlt⟩ := hcon
    have hij : i ≠ j := by
      rintro rfl
      have hf : ⟪hfoot m h i, m i⟫ = h i := tight_hfoot hm
      linarith
    obtain ⟨z, hzi, hzj, hzn⟩ := aux_fc_cross hm hyt (Or.inr ⟨hyrows j hj, hjlt⟩)
    have := hρ3 i hi j hj hij z hzi hzj
    linarith
  · rw [mem_cap_iff]
    have hum : ⟪u, m i⟫ = h i / R := by
      rw [hRi]
      have := (hh i hi).ne'
      field_simp
    rw [hum, show h i / R / ‖m i‖ = hq m h i / R by unfold hq; ring]
    exact div_lt_div_of_pos_left hqpos hR0 hR

/-- On the cap of a row of `capIdx`, the exit radius is exactly `hq i / cos`, where
`cos = ⟨u, m i⟩ / ‖m i‖`. -/
theorem exitR_of_mem_cap (hh : ∀ i ∈ s, 0 < h i) {ρ₃ : ℝ} (hρ0 : 0 < ρ₃) (hρ1 : ρ₃ ≤ 1)
    (hρ3 : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ p, tight m h i p → tight m h j p → ρ₃ ≤ ‖p‖)
    {u : W} (hu : ‖u‖ = 1) {i : ι} (hi : i ∈ capIdx s m h ρ₃) (hui : u ∈ cap m h ρ₃ i) :
    exitR s m h u = hq m h i / (⟪u, m i⟫ / ‖m i‖) := by
  obtain ⟨ha, heq, htρ⟩ := aux_fc_cap hh hρ0 hi hui
  obtain ⟨his, hm, -, hfrows⟩ := aux_fc_mem_capIdx_iff.1 hi
  set t := hq m h i / (⟪u, m i⟫ / ‖m i‖) with ht
  have hqpos : 0 < hq m h i := div_pos (hh i his) (norm_pos_iff.2 hm)
  have ht0 : 0 < t := by rw [heq]; exact div_pos (hh i his) ha
  have hyt : tight m h i (t • u) := by
    unfold tight
    rw [real_inner_smul_left, heq, div_mul_cancel₀ _ ha.ne']
  have hyn : ‖t • u‖ = t := by rw [norm_smul, Real.norm_of_nonneg ht0.le, hu, mul_one]
  have hyrows : t • u ∈ rows s m h := by
    by_contra hcon
    rw [mem_rows_iff] at hcon
    push Not at hcon
    obtain ⟨j, hj, hjlt⟩ := hcon
    have hij : i ≠ j := by
      rintro rfl
      have hyi : ⟪t • u, m i⟫ = h i := hyt
      linarith
    obtain ⟨z, hzi, hzj, hzn⟩ := aux_fc_cross hm hyt (Or.inl ⟨hfrows j hj, hjlt⟩)
    have := hρ3 i his j hj hij z hzi hzj
    linarith
  have hle : t ≤ exitR s m h u :=
    (mem_base_smul_iff hh hu ht0.le).1 ⟨by linarith, hyrows⟩
  have hge : exitR s m h u ≤ t := by
    refine (exitR_le_rowR s m h u his).trans ?_
    unfold rowR
    simp only [ha, ↓reduceIte]
    rw [heq]
    exact min_le_right _ _
  exact le_antisymm hge hle

/-- On the cap, the exit radius is `< ρ₃` (so the exit point is strictly inside the unit ball). -/
theorem exitR_lt_of_mem_cap (hh : ∀ i ∈ s, 0 < h i) {ρ₃ : ℝ} (hρ0 : 0 < ρ₃) (hρ1 : ρ₃ ≤ 1)
    (hρ3 : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ p, tight m h i p → tight m h j p → ρ₃ ≤ ‖p‖)
    {u : W} (hu : ‖u‖ = 1) {i : ι} (hi : i ∈ capIdx s m h ρ₃) (hui : u ∈ cap m h ρ₃ i) :
    exitR s m h u < ρ₃ := by
  rw [exitR_of_mem_cap hh hρ0 hρ1 hρ3 hu hi hui]
  exact (aux_fc_cap hh hρ0 hi hui).2.2

/-- The caps of two rows of `capIdx` are disjoint (on unit directions). -/
theorem eq_of_mem_cap_of_mem_cap (hh : ∀ i ∈ s, 0 < h i) {ρ₃ : ℝ} (hρ0 : 0 < ρ₃) (hρ1 : ρ₃ ≤ 1)
    (hρ3 : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ p, tight m h i p → tight m h j p → ρ₃ ≤ ‖p‖)
    {u : W} (hu : ‖u‖ = 1) {i j : ι} (hi : i ∈ capIdx s m h ρ₃) (hj : j ∈ capIdx s m h ρ₃)
    (hui : u ∈ cap m h ρ₃ i) (huj : u ∈ cap m h ρ₃ j) : i = j := by
  by_contra hij
  have hRi := exitR_of_mem_cap hh hρ0 hρ1 hρ3 hu hi hui
  have hRj := exitR_of_mem_cap hh hρ0 hρ1 hρ3 hu hj huj
  have hlt := exitR_lt_of_mem_cap hh hρ0 hρ1 hρ3 hu hi hui
  obtain ⟨hai, heqi, -⟩ := aux_fc_cap hh hρ0 hi hui
  obtain ⟨haj, heqj, -⟩ := aux_fc_cap hh hρ0 hj huj
  have hR0 := exitR_pos (m := m) hh u
  have ti := tight_smul_of_exitR_eq hai (hRi.trans heqi)
  have tj := tight_smul_of_exitR_eq haj (hRj.trans heqj)
  have := hρ3 i (aux_fc_mem_capIdx_iff.1 hi).1 j (aux_fc_mem_capIdx_iff.1 hj).1 hij _ ti tj
  rw [norm_smul, Real.norm_of_nonneg hR0.le, hu, mul_one] at this
  linarith

/-- Off every cap the exit radius is `≥ ρ₃`. -/
theorem rho3_le_exitR_of_not_mem_cap (hh : ∀ i ∈ s, 0 < h i) {ρ₃ : ℝ} (hρ0 : 0 < ρ₃)
    (hρ1 : ρ₃ ≤ 1)
    (hρ3 : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ p, tight m h i p → tight m h j p → ρ₃ ≤ ‖p‖)
    {u : W} (hu : ‖u‖ = 1) (hu' : ∀ i ∈ capIdx s m h ρ₃, u ∉ cap m h ρ₃ i) :
    ρ₃ ≤ exitR s m h u := by
  by_contra hlt
  push Not at hlt
  obtain ⟨i, hi, hui⟩ := mem_cap_of_exitR_lt hh hρ0 hρ1 hρ3 hu hlt
  exact hu' i hi hui

/-- The hyperplane of a row of `capIdx` is at distance `≥ ρ₂` when every point of the wall is. -/
theorem rho2_le_hq_of_mem_capIdx (hh : ∀ i ∈ s, 0 < h i) {ρ₂ ρ₃ : ℝ}
    (hρ2 : ∀ i ∈ s, ∀ p, tight m h i p → ρ₂ ≤ ‖p‖) {i : ι} (hi : i ∈ capIdx s m h ρ₃) :
    ρ₂ ≤ hq m h i := by
  obtain ⟨his, hm, -, -⟩ := aux_fc_mem_capIdx_iff.1 hi
  exact le_hq_of_forall_tight hm (hh i his).le (hρ2 i his)

/-- Membership in `capIdx`, unfolded. -/
theorem mem_capIdx_iff {ρ : ℝ} {i : ι} :
    i ∈ capIdx s m h ρ ↔ i ∈ s ∧ m i ≠ 0 ∧ hq m h i < ρ ∧ hfoot m h i ∈ rows s m h :=
  aux_fc_mem_capIdx_iff

end Sausage.Deep
