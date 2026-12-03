module

public import SausageLean.Claimants

@[expose] public section

/-!
# The floors and the split (the floor lemmas, the near/far facts, the split)

The floors are stated as membership statements ("the point `c + t u` lies in
`D_i`"), not as inequalities between radial functions: `radial` of the unbounded cell `H_i`
takes a junk value in unbounded directions (`Polar.lean`), and the membership form is exactly
what each source proves ("the unit cylinder about `[c_i, c_b]` lies in `D_i`"). The radial
inequalities follow by taking suprema.

Conventions (one canonical form): the capsule's `csc α` is `1/sin α` for `α < 90°`
and `1` for `α ≥ 90°`; written below as the pair of conditions `t sin α ≤ 1` and
`(90° ≤ α → t ≤ 1)`, which avoids `1/sin 0`.
-/

open MeasureTheory Metric Set InnerProductGeometry
open scoped RealInnerProductSpace Real Pointwise

noncomputable section

namespace Sausage

/-! ### Private helpers -/

/-- A point within distance 1 of a point of `conv C` lies in the parallel body. -/
private lemma aux_mem_hullBody_of_norm {d : ℕ} (C : Finset (E d)) {p w : E d}
    (hp : p ∈ convexHull ℝ (C : Set (E d))) (hw : ‖w‖ ≤ 1) : p + w ∈ hullBody C :=
  ⟨p, hp, w, mem_closedBall_zero_iff.2 hw, rfl⟩

private lemma aux_angle_dir {d : ℕ} (u : E d) {c b : E d} (hbc : b ≠ c) :
    angle u (dir c b) = angle u (b - c) :=
  angle_smul_right_of_pos u (b - c) (inv_pos.2 (norm_pos_iff.2 (sub_ne_zero.2 hbc)))

private lemma aux_inner_eq_norm_mul_dir {d : ℕ} (u : E d) {c b : E d} (hbc : b ≠ c) :
    ⟪u, b - c⟫ = ‖b - c‖ * ⟪u, dir c b⟫ := by
  have hL : ‖b - c‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hbc)
  rw [dir, real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hL, one_mul]

private lemma aux_ne_of_mem_claimants {d : ℕ} {C : Finset (E d)} {c b : E d}
    (hb : b ∈ claimants C c) : b ≠ c := by
  classical
  exact (Finset.mem_filter.1 hb).2.2.1

private lemma aux_Lmin_le {d : ℕ} {C : Finset (E d)} {c b : E d} (hb : b ∈ claimants C c) :
    Lmin C c ≤ dist b c :=
  csInf_le (Finset.bddBelow _) (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hb))

private lemma aux_Lmin_nonneg {d : ℕ} (C : Finset (E d)) (c : E d)
    (hne : (claimants C c).Nonempty) : 0 ≤ Lmin C c := by
  apply le_csInf
  · exact ⟨_, Finset.mem_coe.2 (Finset.mem_image_of_mem (fun b => dist b c) hne.choose_spec)⟩
  · intro x hx
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    exact dist_nonneg

private lemma aux_nonempty_of_maxCos_pos {d : ℕ} {D : Finset (E d)} {u : E d}
    (h : 0 < maxCos D u) : D.Nonempty := by
  by_contra hne
  simp only [maxCos, hne, dite_false] at h
  norm_num at h

private lemma aux_alphaE_attained {d : ℕ} (D : Finset (E d)) (u : E d) (hne : D.Nonempty) :
    ∃ η ∈ D, alphaE D u = angle u η := by
  obtain ⟨η, hη, h⟩ := Finset.exists_mem_eq_inf' hne (fun η => angle u η)
  exact ⟨η, hη, by simp only [alphaE, hne, dite_true]; exact h⟩

private lemma aux_alphaE_le {d : ℕ} {D : Finset (E d)} {η : E d} (hη : η ∈ D) (u : E d) :
    alphaE D u ≤ angle u η := by
  have hne : D.Nonempty := ⟨η, hη⟩
  simp only [alphaE, hne, dite_true]
  exact Finset.inf'_le _ hη

private lemma aux_alphaE_lt_half_pi {d : ℕ} {D : Finset (E d)} {u : E d}
    (h : 0 < maxCos D u) : alphaE D u < π / 2 := by
  have hne := aux_nonempty_of_maxCos_pos h
  obtain ⟨η, hη, hηeq⟩ := Finset.exists_mem_eq_sup' hne (fun η => ⟪u, η⟫)
  have hpos : 0 < ⟪u, η⟫ := by
    simp only [maxCos, hne, dite_true] at h
    rwa [hηeq] at h
  have hang : angle u η < π / 2 := lt_of_not_ge fun h' =>
    absurd (inner_nonpos_iff_pi_div_two_le_angle.2 h') (not_le.2 hpos)
  exact (aux_alphaE_le hη u).trans_lt hang

private lemma aux_inner_le_cos_alphaE {d : ℕ} {D : Finset (E d)} {η u : E d} (hη : η ∈ D)
    (hηn : ‖η‖ = 1) (hu : ‖u‖ = 1) : ⟪u, η⟫ ≤ Real.cos (alphaE D u) := by
  have hne : D.Nonempty := ⟨η, hη⟩
  obtain ⟨η', hη', h'⟩ := aux_alphaE_attained D u hne
  have h0 : 0 ≤ alphaE D u := h' ▸ angle_nonneg u η'
  have hc : ⟪u, η⟫ = Real.cos (angle u η) := by rw [cos_angle, hu, hηn]; ring
  rw [hc]
  exact Real.cos_le_cos_of_nonneg_of_le_pi h0 (angle_le_pi u η) (aux_alphaE_le hη u)

/-- Half-space form of membership in `H_c` over the claimants. -/
private lemma aux_mem_voronoiCell_of_claimants {d : ℕ} (C : Finset (E d)) {c : E d} (hc : c ∈ C)
    {x : E d} (h : ∀ b ∈ claimants C c, ⟪x - c, b - c⟫ ≤ ‖b - c‖ ^ 2 / 2) :
    x ∈ voronoiCell C c := by
  rw [voronoiCell_eq_claimants C hc]
  intro b hb
  have := (mem_voronoiCell_iff ({b} : Finset (E d)) c x).2 (by simpa using h b hb)
  exact this b (Finset.mem_singleton_self b)

private lemma aux_maxCos_bddBelow' {d : ℕ} (D : Finset (E d)) :
    BddBelow (range fun v : sphere (0 : E d) 1 => maxCos D (v : E d)) := by
  by_cases hne : D.Nonempty
  · obtain ⟨η, hη⟩ := hne
    refine ⟨-‖η‖, ?_⟩
    rintro _ ⟨v, rfl⟩
    have hne' : D.Nonempty := ⟨η, hη⟩
    have h1 : ⟪(v : E d), η⟫ ≤ maxCos D v := by
      simp only [maxCos, hne', dite_true]
      exact Finset.le_sup' (fun η => ⟪(v : E d), η⟫) hη
    have h2 := abs_real_inner_le_norm (v : E d) η
    rw [norm_eq_of_mem_sphere v, one_mul] at h2
    exact (neg_le_of_abs_le h2).trans h1
  · refine ⟨-1, ?_⟩
    rintro _ ⟨v, rfl⟩
    simp [maxCos, hne]

/-! ### The capsule floor -/

/-- **Capsule floor**: for any other centre `b`, the unit cylinder about `[c, b]` lies in
`D_i`: if `c + t u ∈ H_i`, `t sin α_b(u) ≤ 1` and (`α_b(u) ≥ 90° → t ≤ 1`), then
`c + t u ∈ D_i`. Only `b ∈ C` and `H_i ⊆ {⟨x − c, ŷ_b⟩ ≤ L_b/2}` are used; no packing, no
boundedness. -/
theorem capsule_floor {d : ℕ} (C : Finset (E d)) {c b : E d} (hc : c ∈ C) (hb : b ∈ C)
    (hbc : b ≠ c) {u : E d} (hu : ‖u‖ = 1) {t : ℝ} (ht : 0 ≤ t)
    (hH : c + t • u ∈ voronoiCell C c)
    (hsin : t * Real.sin (angle u (b - c)) ≤ 1)
    (hobtuse : π / 2 ≤ angle u (b - c) → t ≤ 1) :
    c + t • u ∈ cellPiece C c := by
  refine ⟨hH, ?_⟩
  have hcC : c ∈ convexHull ℝ (C : Set (E d)) := subset_convexHull ℝ _ (by exact_mod_cast hc)
  have hbC : b ∈ convexHull ℝ (C : Set (E d)) := subset_convexHull ℝ _ (by exact_mod_cast hb)
  have hhalf : t * ⟪u, b - c⟫ ≤ ‖b - c‖ ^ 2 / 2 := by
    have := (mem_voronoiCell_iff C c _).1 hH b hb
    rwa [add_sub_cancel_left, real_inner_smul_left] at this
  have hL : 0 < ‖b - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hbc)
  rcases le_or_gt ⟪u, b - c⟫ 0 with hneg | hpos
  · have ht1 : t ≤ 1 := hobtuse (inner_nonpos_iff_pi_div_two_le_angle.1 hneg)
    refine aux_mem_hullBody_of_norm C hcC ?_
    rw [norm_smul, hu, mul_one, Real.norm_of_nonneg ht]
    exact ht1
  · set s : ℝ := t * ⟪u, b - c⟫ / ‖b - c‖ ^ 2 with hs
    have hL2 : 0 < ‖b - c‖ ^ 2 := by positivity
    have hs0 : 0 ≤ s := by positivity
    have hs1 : s ≤ 1 := by
      rw [hs, div_le_one hL2]
      linarith
    have hp := (convex_convexHull ℝ (C : Set (E d))).add_smul_sub_mem hcC hbC ⟨hs0, hs1⟩
    have heq : c + t • u = (c + s • (b - c)) + (t • u - s • (b - c)) := by abel
    rw [heq]
    refine aux_mem_hullBody_of_norm C hp ?_
    have hcos : Real.cos (angle u (b - c)) = ⟪u, b - c⟫ / ‖b - c‖ := by
      rw [cos_angle, hu, one_mul]
    have hsc := Real.sin_sq_add_cos_sq (angle u (b - c))
    rw [hcos] at hsc
    have hsn := sin_angle_nonneg u (b - c)
    have key : ‖t • u - s • (b - c)‖ ^ 2 = (t * Real.sin (angle u (b - c))) ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
        hu, Real.norm_of_nonneg ht, Real.norm_of_nonneg hs0, mul_pow, mul_pow]
      have : Real.sin (angle u (b - c)) ^ 2 = 1 - (⟪u, b - c⟫ / ‖b - c‖) ^ 2 := by linarith
      rw [mul_pow t, this, hs]
      field_simp
      ring
    have h0 : 0 ≤ t * Real.sin (angle u (b - c)) := mul_nonneg ht hsn
    nlinarith [norm_nonneg (t • u - s • (b - c))]

/-- The capsule of the nearest member of a sub-family `S` of claimants. -/
private lemma aux_capsule_of_code {d : ℕ} (C : Finset (E d)) {c : E d} (hc : c ∈ C)
    (S : Finset (E d)) (hS : S ⊆ claimants C c) {u : E d} (hu : ‖u‖ = 1)
    (hA : 0 < maxCos (S.image (dir c)) u) {t : ℝ} (ht : 0 ≤ t)
    (hH : c + t • u ∈ voronoiCell C c)
    (hsin : t * Real.sin (alphaE (S.image (dir c)) u) ≤ 1) :
    c + t • u ∈ cellPiece C c := by
  have hne := aux_nonempty_of_maxCos_pos hA
  obtain ⟨η, hη, hηeq⟩ := aux_alphaE_attained _ u hne
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hη
  have hbcl := hS hb
  have hbC := claimants_subset C c hbcl
  have hbc := aux_ne_of_mem_claimants hbcl
  have hang : angle u (b - c) = alphaE (S.image (dir c)) u := by
    rw [hηeq, aux_angle_dir u hbc]
  have hlt := aux_alphaE_lt_half_pi hA
  refine capsule_floor C hc hbC hbc hu ht hH (by rwa [hang]) fun h => ?_
  rw [hang] at h
  exact absurd h (not_le.2 hlt)

/-- The wall estimate for one claimant in the half-space form. -/
private lemma aux_wall_halfspace {d : ℕ} {C : Finset (E d)} {c b : E d} (D : Finset (E d))
    (hb : b ∈ claimants C c) (hbD : dir c b ∈ D) {u : E d} (hu : ‖u‖ = 1) {t : ℝ} (ht : 0 ≤ t)
    (hwall : t * Real.cos (alphaE D u) ≤ Lmin C c / 2) :
    ⟪(c + t • u) - c, b - c⟫ ≤ ‖b - c‖ ^ 2 / 2 := by
  have hbc := aux_ne_of_mem_claimants hb
  have hη := aux_inner_le_cos_alphaE hbD (norm_dir hbc) hu
  have hLb := aux_Lmin_le hb
  rw [dist_eq_norm] at hLb
  rw [add_sub_cancel_left, real_inner_smul_left, aux_inner_eq_norm_mul_dir u hbc]
  have h1 : t * ⟪u, dir c b⟫ ≤ ‖b - c‖ / 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hη ht]
  have hn := norm_nonneg (b - c)
  calc t * (‖b - c‖ * ⟪u, dir c b⟫) = ‖b - c‖ * (t * ⟪u, dir c b⟫) := by ring
    _ ≤ ‖b - c‖ * (‖b - c‖ / 2) := mul_le_mul_of_nonneg_left h1 hn
    _ = ‖b - c‖ ^ 2 / 2 := by ring

/-- The capsule floor in radial form, for a direction in which `H_i` is bounded:
`ρ_i(u) ≥ min(ρ_{H_i}(u), csc α_b(u))`. -/
theorem radial_cellPiece_ge_capsule {d : ℕ} (C : Finset (E d)) {c b : E d} (hc : c ∈ C)
    (hb : b ∈ C) (hbc : b ≠ c) {u : E d} (hu : ‖u‖ = 1)
    (hbdd : BddAbove {t : ℝ | 0 ≤ t ∧ c + t • u ∈ voronoiCell C c})
    (hacute : angle u (b - c) < π / 2) :
    min (radial (voronoiCell C c) c u) (1 / Real.sin (angle u (b - c))) ≤ rho C c u := by
  set m := min (radial (voronoiCell C c) c u) (1 / Real.sin (angle u (b - c))) with hmdef
  have hsn := sin_angle_nonneg u (b - c)
  have hS_ne : ({t : ℝ | 0 ≤ t ∧ c + t • u ∈ voronoiCell C c}).Nonempty :=
    ⟨0, le_rfl, by simpa using mem_voronoiCell_self C c⟩
  have hR0 : 0 ≤ radial (voronoiCell C c) c u :=
    radial_nonneg _ _ _ hbdd (mem_voronoiCell_self C c)
  have hRmem : c + radial (voronoiCell C c) c u • u ∈ voronoiCell C c :=
    ((isClosed_Ici.inter ((isClosed_voronoiCell C c).preimage (by fun_prop))).csSup_mem
      hS_ne hbdd).2
  have hm0 : 0 ≤ m := le_min hR0 (by positivity)
  have hmR : m ≤ radial (voronoiCell C c) c u := min_le_left _ _
  have hmH : c + m • u ∈ voronoiCell C c := by
    rcases hR0.eq_or_lt with h | h
    · have : m = 0 := le_antisymm (h ▸ hmR) hm0
      rw [this, zero_smul, add_zero]
      exact mem_voronoiCell_self C c
    · have := (convex_voronoiCell C c).add_smul_sub_mem (mem_voronoiCell_self C c) hRmem
        ⟨div_nonneg hm0 h.le, (div_le_one h).2 hmR⟩
      rwa [add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ h.ne'] at this
  have hmsin : m * Real.sin (angle u (b - c)) ≤ 1 := by
    rcases hsn.eq_or_lt with h | h
    · rw [← h, mul_zero]; exact zero_le_one
    · calc m * Real.sin (angle u (b - c))
          ≤ (1 / Real.sin (angle u (b - c))) * Real.sin (angle u (b - c)) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hsn
        _ = 1 := by field_simp
  have hD := capsule_floor C hc hb hbc hu hm0 hmH hmsin (fun h => absurd h (not_le.2 hacute))
  obtain ⟨R, hR⟩ := (isCompact_cellPiece C c).isBounded.subset_closedBall c
  refine le_csSup ⟨R, ?_⟩ ⟨hm0, hD⟩
  rintro s ⟨hs0, hsD⟩
  have := hR hsD
  rwa [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hu, mul_one,
    Real.norm_of_nonneg hs0] at this

/-! ### The inscribed ball -/

/-- **Inscribed ball**: `conv C ⊇ B(c_i, L_min ζ_i)` (the support function of
`conv{0, y_j}` is `≥ L_min ζ_i` in every direction). -/
theorem closedBall_subset_convexHull {d : ℕ} (C : Finset (E d)) {c : E d} (hc : c ∈ C)
    (hne : (claimants C c).Nonempty) :
    closedBall c (Lmin C c * zetaCell C c) ⊆ convexHull ℝ (C : Set (E d)) := by
  intro x hx
  by_contra hxn
  obtain ⟨f, r, hf, hfx⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
    (isCompact_convexHull C).isClosed hxn
  set w : E d := (InnerProductSpace.toDual ℝ (E d)).symm f with hwdef
  have hw : ∀ y, ⟪w, y⟫ = f y := fun y => InnerProductSpace.toDual_symm_apply
  have hcC : c ∈ convexHull ℝ (C : Set (E d)) := subset_convexHull ℝ _ (by exact_mod_cast hc)
  have hsep : ∀ y ∈ convexHull ℝ (C : Set (E d)), ⟪w, y - c⟫ < ⟪w, x - c⟫ := by
    intro y hy
    rw [inner_sub_right, inner_sub_right, hw, hw, hw]
    linarith [hf y hy]
  have hxc : 0 < ⟪w, x - c⟫ := by simpa using hsep c hcC
  have hw0 : w ≠ 0 := by rintro h; rw [h, inner_zero_left] at hxc; exact lt_irrefl _ hxc
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  set u : E d := ‖w‖⁻¹ • w with hudef
  have hu : ‖u‖ = 1 := norm_smul_inv_norm hw0
  have hus : ∀ y, ⟪u, y⟫ = ‖w‖⁻¹ * ⟪w, y⟫ := fun y => real_inner_smul_left _ _ _
  -- the separating direction sees `x` strictly beyond every claimant
  have hneD : (claimantDirs C c).Nonempty := hne.image _
  obtain ⟨η, hη, hηeq⟩ := Finset.exists_mem_eq_sup' hneD (fun η => ⟪u, η⟫)
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hη
  have hbc := aux_ne_of_mem_claimants hb
  have hbC : b ∈ convexHull ℝ (C : Set (E d)) :=
    subset_convexHull ℝ _ (by exact_mod_cast claimants_subset C c hb)
  have hz : zetaCell C c ≤ ⟪u, dir c b⟫ := by
    have := ciInf_le (aux_maxCos_bddBelow' (claimantDirs C c)) ⟨u, by simpa using hu⟩
    have hm : maxCos (claimantDirs C c) u = ⟪u, dir c b⟫ := by
      simp only [maxCos, hneD, dite_true]; exact hηeq
    unfold zetaCell zeta
    rw [← hm]
    exact this
  have hux : ⟪u, x - c⟫ ≤ Lmin C c * zetaCell C c := by
    have := real_inner_le_norm u (x - c)
    rw [hu, one_mul, ← dist_eq_norm] at this
    exact this.trans (mem_closedBall.1 hx)
  have hub : ⟪u, b - c⟫ < ⟪u, x - c⟫ := by
    rw [hus, hus]
    exact mul_lt_mul_of_pos_left (hsep b hbC) (inv_pos.2 hwn)
  have hux0 : 0 < ⟪u, x - c⟫ := by rw [hus]; positivity
  have hL0 := aux_Lmin_nonneg C c hne
  have hLb := aux_Lmin_le hb
  rw [dist_eq_norm] at hLb
  have hz0 : 0 < zetaCell C c := by
    by_contra h
    push Not at h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hL0 h]
  rw [aux_inner_eq_norm_mul_dir u hbc] at hub
  have : Lmin C c * zetaCell C c ≤ ‖b - c‖ * ⟪u, dir c b⟫ :=
    mul_le_mul hLb hz hz0.le (norm_nonneg _)
  linarith

/-- The inscribed-ball floor: `c + t u ∈ H_i` and `t ≤ h_i = 1 + L_min ζ_i` give `c + t u ∈ D_i`
(so `ρ_i ≥ min(ρ_{H_i}, h_i)`). -/
theorem inscribed_floor {d : ℕ} (C : Finset (E d)) {c : E d} (hc : c ∈ C)
    (hne : (claimants C c).Nonempty) {u : E d} (hu : ‖u‖ = 1) {t : ℝ} (ht : 0 ≤ t)
    (hH : c + t • u ∈ voronoiCell C c) (hdepth : t ≤ hDepth C c) :
    c + t • u ∈ cellPiece C c := by
  refine ⟨hH, ?_⟩
  have hcC : c ∈ convexHull ℝ (C : Set (E d)) := subset_convexHull ℝ _ (by exact_mod_cast hc)
  rcases le_or_gt t 1 with h1 | h1
  · refine aux_mem_hullBody_of_norm C hcC ?_
    rw [norm_smul, hu, mul_one, Real.norm_of_nonneg ht]
    exact h1
  · have hp : c + (t - 1) • u ∈ convexHull ℝ (C : Set (E d)) := by
      apply closedBall_subset_convexHull C hc hne
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hu, mul_one,
        Real.norm_of_nonneg (by linarith)]
      unfold hDepth at hdepth
      linarith
    have := aux_mem_hullBody_of_norm C hp hu.le
    have e : c + (t - 1) • u + u = c + t • u := by rw [sub_smul, one_smul]; abel
    rwa [e] at this

/-! ### The length-aware wall floor -/

/-- The wall of claimant `b`: on the facet of `b`, `⟨x − c, ŷ_b⟩ = L_b/2`, i.e.
`ρ_{H_i}(u) = (L_b/2) sec α_b(u)` there (a definition unfolding). -/
theorem mem_bisector_iff_wall {d : ℕ} (c b : E d) (hbc : b ≠ c) {u : E d} (hu : ‖u‖ = 1)
    {t : ℝ} (ht : 0 ≤ t) :
    c + t • u ∈ bisector c b ↔ t * Real.cos (angle u (b - c)) = dist b c / 2 := by
  have hL : 0 < ‖b - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hbc)
  have hcos : Real.cos (angle u (b - c)) = ⟪u, b - c⟫ / ‖b - c‖ := by
    rw [cos_angle, hu, one_mul]
  have key : dist (c + t • u) b ^ 2 =
      dist (c + t • u) c ^ 2 - 2 * (t * ⟪u, b - c⟫) + ‖b - c‖ ^ 2 := by
    rw [dist_eq_norm, dist_eq_norm, show c + t • u - b = t • u - (b - c) by abel,
      add_sub_cancel_left, norm_sub_sq_real, real_inner_smul_left]
  show dist (c + t • u) c = dist (c + t • u) b ↔ _
  rw [hcos, dist_eq_norm b c, ← sq_eq_sq₀ dist_nonneg dist_nonneg, key]
  constructor
  · intro h
    field_simp
    linarith
  · intro h
    field_simp at h
    linarith

/-- **Wall floor (i)**: off `N_i`, with `x = α_𝒴(u)` the angle to the nearest
facet claimant, every `t` with `t cos x ≤ L_min/2` and `t sin x ≤ 1` has `c + t u ∈ D_i`:
`ρ_i ≥ min((L_min/2) sec x, csc x)`. -/
theorem wall_floor {d : ℕ} (C : Finset (E d)) {c : E d} (hc : c ∈ C) {u : E d} (hu : ‖u‖ = 1)
    (hA : 0 < maxCos (claimantDirs C c) u) {t : ℝ} (ht : 0 ≤ t)
    (hwall : t * Real.cos (alphaE (claimantDirs C c) u) ≤ Lmin C c / 2)
    (hsin : t * Real.sin (alphaE (claimantDirs C c) u) ≤ 1) :
    c + t • u ∈ cellPiece C c := by
  have hH : c + t • u ∈ voronoiCell C c :=
    aux_mem_voronoiCell_of_claimants C hc fun b hb =>
      aux_wall_halfspace (claimantDirs C c) hb (Finset.mem_image_of_mem _ hb) hu ht hwall
  exact aux_capsule_of_code C hc (claimants C c) subset_rfl hu hA ht hH hsin

/-- **Wall floor (ii)** (the `√2`-cap): with `x = α_{E_i}(u)` the angle to the
nearest NEAR claimant and far claimants (norm `≥ 2√2`) otherwise unconstrained,
`t cos x ≤ L_min/2`, `t ≤ √2`, `t sin x ≤ 1` give `c + t u ∈ D_i`:
`ρ_i ≥ min((L_min/2) sec x, √2, csc x)` — the pointwise floor `ρ_i ≥ w_{L_min}(α_{E_i})^{1/d}`. -/
theorem wall_floor_near {d : ℕ} (C : Finset (E d)) {c : E d} (hc : c ∈ C) {u : E d}
    (hu : ‖u‖ = 1) (hA : 0 < maxCos (nearCode C c) u) {t : ℝ} (ht : 0 ≤ t)
    (hwall : t * Real.cos (alphaE (nearCode C c) u) ≤ Lmin C c / 2)
    (hcap : t ≤ Real.sqrt 2)
    (hsin : t * Real.sin (alphaE (nearCode C c) u) ≤ 1) :
    c + t • u ∈ cellPiece C c := by
  have hH : c + t • u ∈ voronoiCell C c := by
    refine aux_mem_voronoiCell_of_claimants C hc fun b hb => ?_
    by_cases hnear : dist b c < 2 * Real.sqrt 2
    · have hbn : b ∈ nearClaimants C c := Finset.mem_filter.2 ⟨hb, hnear⟩
      exact aux_wall_halfspace (nearCode C c) hb (Finset.mem_image_of_mem _ hbn) hu ht hwall
    · have hfar : 2 * Real.sqrt 2 ≤ ‖b - c‖ := by rw [← dist_eq_norm]; exact le_of_not_gt hnear
      rw [add_sub_cancel_left, real_inner_smul_left]
      have hcs := real_inner_le_norm u (b - c)
      rw [hu, one_mul] at hcs
      have hs2 := Real.sqrt_nonneg 2
      have h1 : t * ⟪u, b - c⟫ ≤ Real.sqrt 2 * ‖b - c‖ := by
        nlinarith [mul_le_mul_of_nonneg_left hcs ht, norm_nonneg (b - c)]
      nlinarith [norm_nonneg (b - c)]
  exact aux_capsule_of_code C hc (nearClaimants C c) (nearClaimants_subset C c) hu hA ht hH hsin

/-- **`ρ_i = 1` on `{α_𝒴 ≥ 90°}`**: on `N_i`, `ρ_i = 1` exactly —
this is the polar decomposition (i) read through claimant lemma (c) (`{α_𝒴 ≥ 90°} = N_i`). Packing needed for
`ρ_i ≥ 1`. -/
theorem rho_eq_one_of_maxCos_nonpos {d : ℕ} {C : Finset (E d)} (hC : IsPacking C) {c : E d}
    (hc : c ∈ C) {u : E d} (hu : ‖u‖ = 1) (hA : maxCos (claimantDirs C c) u ≤ 0) :
    rho C c u = 1 := by
  apply rho_eq_one_of_mem_normalCone hC hc hu
  rw [normalCone_eq_claimants C hc]
  intro b hb
  have hbc := aux_ne_of_mem_claimants hb
  have hmem : dir c b ∈ claimantDirs C c := Finset.mem_image_of_mem _ hb
  have hne : (claimantDirs C c).Nonempty := ⟨_, hmem⟩
  have h1 : ⟪u, dir c b⟫ ≤ maxCos (claimantDirs C c) u := by
    simp only [maxCos, hne, dite_true]
    exact Finset.le_sup' (fun η => ⟪u, η⟫) hmem
  rw [aux_inner_eq_norm_mul_dir u hbc]
  exact mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) (h1.trans hA)

/-! ### The union-route floor -/

/-- **Union-route floor**: off `N_i`, the capsule of the nearest claimant:
`c + t u ∈ H_i` and `t sin α_𝒴(u) ≤ 1` give `c + t u ∈ D_i` (`ρ_i ≥ min(ρ_{H_i}, csc α_𝒴)`).
This is the capsule floor applied to the claimant attaining `α_𝒴(u)`. -/
theorem union_route_floor {d : ℕ} (C : Finset (E d)) {c : E d} (hc : c ∈ C) {u : E d}
    (hu : ‖u‖ = 1) (hA : 0 < maxCos (claimantDirs C c) u) {t : ℝ} (ht : 0 ≤ t)
    (hH : c + t • u ∈ voronoiCell C c)
    (hsin : t * Real.sin (alphaE (claimantDirs C c) u) ≤ 1) :
    c + t • u ∈ cellPiece C c :=
  aux_capsule_of_code C hc (claimants C c) subset_rfl hu hA ht hH hsin

/-! ### Frame monotonicity -/

/-- The **frame** of a cell: `{c_i} ∪ 𝒴_i`, the centre with its facet claimants only. -/
def frame {d : ℕ} (C : Finset (E d)) (c : E d) : Finset (E d) := insert c (claimants C c)

/-- **Frame monotonicity (a)**: the frame's margin is at most the true margin (`H` and `θ` depend only on
the facet claimants, claimant lemma (c); `conv(frame) ⊆ conv C`, so the frame's `D` is
smaller). -/
theorem mu_frame_le {d : ℕ} (C : Finset (E d)) {c : E d} (hc : c ∈ C) :
    mu (frame C c) c ≤ mu C c := by
  have hsub : frame C c ⊆ C := Finset.insert_subset hc (claimants_subset C c)
  have hN : normalCone (frame C c) c = normalCone C c := by
    rw [normalCone_eq_of_generators, normalCone_eq_claimants C hc]
    ext w
    simp only [frame, Finset.mem_insert, Set.mem_ofPred_eq]
    constructor
    · intro h b hb; exact h b (Or.inr hb)
    · rintro h y (rfl | hy)
      · simp
      · exact h y hy
  have hH : voronoiCell (frame C c) c = voronoiCell C c := by
    rw [voronoiCell_eq_claimants C hc]
    ext x
    simp only [voronoiCell, frame, Finset.mem_insert, Set.mem_ofPred_eq]
    constructor
    · intro h b hb; exact h b (Or.inr hb)
    · rintro h y (rfl | hy)
      · exact le_rfl
      · exact h y hy
  have hD : cellPiece (frame C c) c ⊆ cellPiece C c := by
    unfold cellPiece hullBody
    rw [hH]
    exact inter_subset_inter_right _
      (Set.add_subset_add (convexHull_mono (by exact_mod_cast hsub)) subset_rfl)
  unfold mu theta
  rw [hN]
  have hv := measureReal_mono hD ((isCompact_cellPiece C c).measure_lt_top (μ := (volume : Measure (E d)))).ne
  have hk := kappa_pos (d - 1)
  have := div_le_div_of_nonneg_right hv hk.le
  linarith

/-- A frame with prescribed directions and norms: `{c} ∪ {c + L_j η_j}`. -/
def frameOf {d m : ℕ} (c : E d) (η : Fin m → E d) (L : Fin m → ℝ) : Finset (E d) :=
  insert c (Finset.univ.image (fun j => c + L j • η j))

private lemma aux_normalCone_frameOf {d m : ℕ} (c : E d) (η : Fin m → E d) (L : Fin m → ℝ)
    (hL : ∀ j, 0 < L j) : normalCone (frameOf c η L) c = {w | ∀ j, ⟪w, η j⟫ ≤ 0} := by
  rw [normalCone_eq_of_generators]
  ext w
  simp only [frameOf, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and,
    Set.mem_ofPred_eq]
  constructor
  · intro h j
    have := h (c + L j • η j) (Or.inr ⟨j, rfl⟩)
    rw [add_sub_cancel_left, real_inner_smul_right] at this
    exact le_of_mul_le_mul_left (by rw [mul_zero]; exact this) (hL j)
  · rintro h y (rfl | ⟨j, rfl⟩)
    · simp
    · rw [add_sub_cancel_left, real_inner_smul_right]
      exact mul_nonpos_of_nonneg_of_nonpos (hL j).le (h j)

/-- **Frame monotonicity (b)**: for fixed unit directions `η_j`, the frame's
margin is non-decreasing in every norm `L_j` (non-increasing in `t_j = 2/L_j`): lowering a
norm shrinks both `H` and `conv ⊕ B`, and `θ` is norm-free. In particular
`μ(E, L) ≥ μ(E, 2·𝟙)`, the margin of the touching frame. -/
theorem mu_frameOf_mono {d m : ℕ} (c : E d) (η : Fin m → E d) (hη : ∀ j, ‖η j‖ = 1)
    (L L' : Fin m → ℝ) (hL : ∀ j, 0 < L' j) (hLL : ∀ j, L' j ≤ L j) :
    mu (frameOf c η L') c ≤ mu (frameOf c η L) c := by
  have hLpos : ∀ j, 0 < L j := fun j => (hL j).trans_le (hLL j)
  have hN : normalCone (frameOf c η L') c = normalCone (frameOf c η L) c := by
    rw [aux_normalCone_frameOf c η L' hL, aux_normalCone_frameOf c η L hLpos]
  have hH : voronoiCell (frameOf c η L') c ⊆ voronoiCell (frameOf c η L) c := by
    intro x hx
    rw [mem_voronoiCell_iff] at hx ⊢
    intro y hy
    simp only [frameOf, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hy
    rcases hy with rfl | ⟨j, rfl⟩
    · simp
    · have h' := hx (c + L' j • η j) (Finset.mem_insert_of_mem
        (Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩))
      rw [add_sub_cancel_left, real_inner_smul_right, norm_smul, hη j, mul_one,
        Real.norm_of_nonneg (hL j).le] at h'
      rw [add_sub_cancel_left, real_inner_smul_right, norm_smul, hη j, mul_one,
        Real.norm_of_nonneg (hLpos j).le]
      have h1 : ⟪x - c, η j⟫ ≤ L' j / 2 := by
        have := hL j
        nlinarith
      have := hLpos j
      nlinarith [hLL j]
  have hconv : convexHull ℝ (frameOf c η L' : Set (E d)) ⊆
      convexHull ℝ (frameOf c η L : Set (E d)) := by
    refine convexHull_min ?_ (convex_convexHull ℝ _)
    intro y hy
    simp only [frameOf, Finset.coe_insert, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.mem_insert_iff, Set.mem_range] at hy
    have hcm : c ∈ convexHull ℝ (frameOf c η L : Set (E d)) :=
      subset_convexHull ℝ _ (by simp [frameOf])
    rcases hy with rfl | ⟨j, rfl⟩
    · exact hcm
    · have hjm : c + L j • η j ∈ convexHull ℝ (frameOf c η L : Set (E d)) :=
        subset_convexHull ℝ _ (by simp [frameOf])
      have := (convex_convexHull ℝ (frameOf c η L : Set (E d))).add_smul_sub_mem hcm hjm
        (t := L' j / L j) ⟨div_nonneg (hL j).le (hLpos j).le, (div_le_one (hLpos j)).2 (hLL j)⟩
      rwa [add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ (hLpos j).ne'] at this
  have hD : cellPiece (frameOf c η L') c ⊆ cellPiece (frameOf c η L) c := by
    unfold cellPiece hullBody
    exact inter_subset_inter hH (Set.add_subset_add hconv subset_rfl)
  unfold mu theta
  rw [hN]
  have hv := measureReal_mono hD ((isCompact_cellPiece (frameOf c η L) c).measure_lt_top
    (μ := (volume : Measure (E d)))).ne
  have hk := kappa_pos (d - 1)
  have := div_le_div_of_nonneg_right hv hk.le
  linarith

/-! ### The near/far facts stated once -/

/-- `ζ(E_i) ≤ ζ_i`: the near code is a subset of the claimant directions. -/
theorem zeta_nearCode_le {d : ℕ} (C : Finset (E d)) (c : E d) :
    zeta (nearCode C c) ≤ zetaCell C c :=
  zeta_mono (nearCode_subset_claimantDirs C c) (norm_claimantDirs_le_one C c)

/-- `θ_i > 0 ⟹ θ(E_i) > 0`. -/
theorem thetaCode_nearCode_pos {d : ℕ} (C : Finset (E d)) {c : E d} (hc : c ∈ C)
    (h : 0 < theta C c) : 0 < thetaCode (nearCode C c) := by
  rw [theta_eq_thetaCode_claimantDirs C hc] at h
  exact lt_of_lt_of_le h (thetaCode_anti (nearCode_subset_claimantDirs C c))

/-- `h_i < τ_d ⟹ ζ_i < ζ_K(d) = (τ_d − 1)/L_min` (for `L_min > 0`). -/
theorem zetaCell_lt_zetaK_of_hDepth_lt {d : ℕ} (C : Finset (E d)) (c : E d)
    (hL : 0 < Lmin C c) (h : hDepth C c < tau d) : zetaCell C c < zetaK d (Lmin C c) := by
  unfold hDepth at h
  unfold zetaK
  rw [lt_div_iff₀ hL]
  linarith

/-- `ζ_K(d) < t(L_min)` for `d ≥ 5`, `L_min > 0`: `τ_d − 1 ≤ 0.134 < 2/√3 − 1` (Basic). -/
theorem zetaK_lt_tHole {d : ℕ} (hd : 5 ≤ d) {L : ℝ} (hL : 0 < L) : zetaK d L < tHole L := by
  unfold zetaK tHole
  apply div_lt_div_of_pos_right _ hL
  linarith [tau_sub_one_le hd, two_div_sqrt_three_sub_one_gt]

/-- The chain of near/far facts: `h_i < τ_d ⟹ ζ(E_i) ≤ ζ_i < ζ_K(d) < t(L_min)` (`d ≥ 5`,
`L_min > 0`). -/
theorem hole_chain {d : ℕ} (hd : 5 ≤ d) (C : Finset (E d)) (c : E d) (hL : 0 < Lmin C c)
    (h : hDepth C c < tau d) :
    zeta (nearCode C c) ≤ zetaCell C c ∧ zetaCell C c < zetaK d (Lmin C c) ∧
      zetaK d (Lmin C c) < tHole (Lmin C c) :=
  ⟨zeta_nearCode_le C c, zetaCell_lt_zetaK_of_hDepth_lt C c hL h, zetaK_lt_tHole hd hL⟩

/-- Unbounded cells have `ζ_i ≤ 0` (a nonzero recession direction `u` has `⟨u, ŷ_j⟩ ≤ 0` for
every claimant, recession cone = normal cone). -/
theorem zetaCell_nonpos_of_not_isBounded {d : ℕ} (hd : 1 ≤ d) (C : Finset (E d)) {c : E d}
    (hc : c ∈ C) (h : ¬ Bornology.IsBounded (voronoiCell C c)) : zetaCell C c ≤ 0 := by
  rw [isBounded_voronoiCell_iff C hc] at h
  have h0 : (0 : E d) ∈ normalCone C c := fun y _ => by simp
  obtain ⟨w, hwN, hw0⟩ : ∃ w ∈ normalCone C c, w ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply h
    ext w
    simp only [Set.mem_singleton_iff]
    exact ⟨hcon w, fun hw => hw ▸ h0⟩
  rw [normalCone_eq_claimants C hc] at hwN
  unfold zetaCell
  rw [zeta_le_iff hd _ (by norm_num)]
  refine ⟨‖w‖⁻¹ • w, norm_smul_inv_norm hw0, ?_⟩
  intro η hη
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hη
  have := hwN b hb
  rw [dir, real_inner_smul_left, real_inner_smul_right]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) this)

/-- `card_le_two_of_nearArity_le_one` as stated is false: in `ℝ²` the three-ball sausage
`C = {0, 2e, 4e}` has, at its end centre `0`, exactly one facet claimant (`2e`, near) and no far
claimant (`4e` is not a claimant: the face `H_0 ∩ bisector(0, 4e)` is empty, since `H_0` lies in
`⟨x, e⟩ ≤ 1` and the bisector is `⟨x, e⟩ = 2`), yet `|C| = 3`. Machine-checked counterexample. -/
lemma aux_card_le_two_counterexample :
    ¬ ∀ (C : Finset (E 2)) (c : E 2), c ∈ C → farClaimants C c = ∅ → nearArity C c ≤ 1 →
      C.card ≤ 2 := by
  classical
  intro H
  set e : E 2 := EuclideanSpace.single 0 1 with he
  have he1 : ‖e‖ = 1 := by simp [he]
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he1]; norm_num
  set C : Finset (E 2) := {0, (2 : ℝ) • e, (4 : ℝ) • e} with hC
  have h4 : (4 : ℝ) • e ∉ claimants C 0 := by
    intro hm
    obtain ⟨-, -, hf⟩ := (Finset.mem_filter.1 hm).2
    have hempty : voronoiCell C 0 ∩ bisector 0 ((4 : ℝ) • e) = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hx hbis
      have h1 := (mem_voronoiCell_iff C 0 x).1 hx ((2 : ℝ) • e) (by simp [hC])
      have h2 : x ∈ voronoiCell ({0} : Finset (E 2)) ((4 : ℝ) • e) := by
        intro b hb
        rw [Finset.mem_singleton] at hb
        subst hb
        exact hbis.symm.le
      have h2' := (mem_voronoiCell_iff _ _ x).1 h2 0 (Finset.mem_singleton_self 0)
      rw [sub_zero, sub_zero, real_inner_smul_right, norm_smul, he1] at h1
      rw [zero_sub, inner_neg_right, norm_neg, inner_sub_left, real_inner_smul_right,
        real_inner_smul_right, real_inner_smul_left, hee, norm_smul, he1] at h2'
      norm_num at h1 h2'
      linarith
    rw [hempty, vectorSpan_empty, finrank_bot] at hf
    exact absurd hf (by norm_num)
  have hcl : ∀ b ∈ claimants C 0, b = (2 : ℝ) • e := by
    intro b hb
    have hbC := claimants_subset C 0 hb
    have hb0 := aux_ne_of_mem_claimants hb
    simp only [hC, Finset.mem_insert, Finset.mem_singleton] at hbC
    rcases hbC with rfl | rfl | rfl
    · exact absurd rfl hb0
    · rfl
    · exact absurd hb h4
  have hk : nearArity C 0 ≤ 1 := Finset.card_le_one.2 fun a ha b hb => by
    rw [hcl a (nearClaimants_subset C 0 ha), hcl b (nearClaimants_subset C 0 hb)]
  have hfar : farClaimants C 0 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro b hb
    have hb' := Finset.mem_filter.1 hb
    have h2 : dist ((2 : ℝ) • e) 0 = 2 := by rw [dist_zero_right, norm_smul, he1]; norm_num
    rw [hcl b hb'.1, h2] at hb'
    have hs : 1 < Real.sqrt 2 := by
      rw [Real.lt_sqrt zero_le_one]; norm_num
    linarith [hb'.2]
  have hne : ∀ a b : ℝ, a ≠ b → 0 ≤ a → 0 ≤ b → a • e ≠ b • e := by
    intro a b hab ha hb h
    have := congrArg norm h
    rw [norm_smul, norm_smul, he1, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb] at this
    exact hab (by simpa using this)
  have hcard : C.card = 3 := by
    rw [Finset.card_eq_three]
    refine ⟨0, (2 : ℝ) • e, (4 : ℝ) • e, ?_, ?_, ?_, rfl⟩
    · simpa using hne 0 2 (by norm_num) le_rfl (by norm_num)
    · simpa using hne 0 4 (by norm_num) le_rfl (by norm_num)
    · exact hne 2 4 (by norm_num) (by norm_num) (by norm_num)
  have := H C 0 (by simp [hC]) hfar hk
  omega

/-- The corrected form of `card_le_two_of_nearArity_le_one`: `k ≤ 1` with no far claimant gives
`m_i ≤ 1`, hence (claimant lemma (a), (b)) `n = 1` or every centre lies on one ray from `c` — an end
cell of a collinear configuration, of any size `n`. -/
lemma aux_card_eq_one_or_ray_of_nearArity_le_one {d : ℕ} (hd : 1 ≤ d) (C : Finset (E d))
    {c : E d} (hc : c ∈ C) (hfar : farClaimants C c = ∅) (hk : nearArity C c ≤ 1) :
    C.card = 1 ∨ ∃ η : E d, ‖η‖ = 1 ∧ ∀ b ∈ C, ∃ t : ℝ, 0 ≤ t ∧ b = c + t • η := by
  have hcl : claimants C c = nearClaimants C c := by
    have := (nearClaimants_disjUnion_farClaimants C c).1
    rw [hfar, Finset.union_empty] at this
    exact this.symm
  have hm : numClaimants C c ≤ 1 := by
    unfold numClaimants
    rw [hcl]
    exact hk
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hm with h0 | h1
  · exact Or.inl ((numClaimants_eq_zero_iff hd C hc).1 h0)
  · exact Or.inr (collinear_ray_of_numClaimants_eq_one C hc h1)

/-- **`k ∈ {0, 1}` with no far claimant** (the `{0, 1}` rung's hypothesis read off claimant lemma
(a), (b)): `n = 1`, or `c` is the END of a collinear configuration (`C ⊆ c + ℝ₊ η`), of any size.
The tempting stronger form ("`k ∈ {0,1}` without far claimants forces `n ≤ 2`") is
false — the three-ball sausage `{0, 2e, 4e}` refutes it at its end centre
(`aux_card_le_two_counterexample`, machine-checked). -/
theorem card_eq_one_or_ray_of_nearArity_le_one {d : ℕ} (hd : 1 ≤ d) (C : Finset (E d))
    {c : E d} (hc : c ∈ C) (hfar : farClaimants C c = ∅) (hk : nearArity C c ≤ 1) :
    C.card = 1 ∨ ∃ η : E d, ‖η‖ = 1 ∧ ∀ b ∈ C, ∃ t : ℝ, 0 ≤ t ∧ b = c + t • η :=
  aux_card_eq_one_or_ray_of_nearArity_le_one hd C hc hfar hk

/-! ### The split -/

/-- BURIED: `H_i ⊆ conv C ⊕ B`. -/
def Buried {d : ℕ} (C : Finset (E d)) (c : E d) : Prop := voronoiCell C c ⊆ hullBody C

/-- DEEP-HULL: `h_i ≥ τ_d`. -/
def DeepHull {d : ℕ} (C : Finset (E d)) (c : E d) : Prop := tau d ≤ hDepth C c

/-- The ladder rungs on the near arity `k`, for the threshold arity `m*` (the
disjoint intervals `{0,1}`, `{2}`, `{3}`, `[4, min(d, m*−1)]`, `[d+1, m*−1]`, `[m*, ∞)`).
MODELLING: `m*_d` is a per-`d` certified quantity, so it is a
parameter `mstar` here, not a definition. -/
inductive Rung (d mstar k : ℕ) : Prop
  | zeroOne (h : k ≤ 1)
  | two (h : k = 2)
  | three (h : k = 3)
  | low (h₁ : 4 ≤ k) (h₂ : k ≤ min d (mstar - 1))
  | mid (h₁ : d + 1 ≤ k) (h₂ : k ≤ mstar - 1)
  | top (h : mstar ≤ k)

/-- **The split**: every cell is BURIED, or DEEP-HULL, or has `h_i < τ_d` and its
near arity in one of the rungs. Pure case analysis ("dichotomies on coordinates every cell
has"); which rung is reached by the far-claimant reduction to `E_i` (`k ≤ m*−1`) and which is not
(the top rung) is a statement about the proof, recorded in `Peel.lean` and `HighArity.lean`. -/
theorem split {d : ℕ} (mstar : ℕ) (C : Finset (E d)) (c : E d) :
    Buried C c ∨ DeepHull C c ∨ (hDepth C c < tau d ∧ Rung d mstar (nearArity C c)) := by
  by_cases hB : Buried C c
  · exact Or.inl hB
  by_cases hD : DeepHull C c
  · exact Or.inr (Or.inl hD)
  refine Or.inr (Or.inr ⟨lt_of_not_ge hD, ?_⟩)
  generalize nearArity C c = k
  rcases le_or_gt k 1 with h | h
  · exact Rung.zeroOne h
  rcases Nat.lt_or_ge k 4 with h4 | h4
  · interval_cases k
    · exact Rung.two rfl
    · exact Rung.three rfl
  rcases le_or_gt mstar k with hm | hm
  · exact Rung.top hm
  rcases le_or_gt k d with hdk | hdk
  · exact Rung.low h4 (le_min hdk (by omega))
  · exact Rung.mid (by omega) (by omega)

/-- The rungs are disjoint: a cell's near arity lies in exactly one. -/
theorem rung_disjoint {d mstar k : ℕ} (hm : 5 ≤ mstar) :
    (k ≤ 1 → k ≠ 2 ∧ k ≠ 3 ∧ ¬ 4 ≤ k) ∧
    (4 ≤ k → k ≤ min d (mstar - 1) → ¬ (d + 1 ≤ k) ∧ ¬ (mstar ≤ k)) ∧
    (d + 1 ≤ k → k ≤ mstar - 1 → ¬ (mstar ≤ k)) := by
  refine ⟨fun h => ⟨by omega, by omega, by omega⟩, fun h₁ h₂ => ?_, fun h₁ h₂ => by omega⟩
  have := min_le_left d (mstar - 1)
  have := min_le_right d (mstar - 1)
  exact ⟨by omega, by omega⟩

end Sausage
