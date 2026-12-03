module

public import SausageLean.Floors
public import SausageLean.Kernel
public import SausageLean.Analytic
public import SausageLean.ConeVolume

@[expose] public section

/-!
# The near/far split of a Voronoi cell

The far kernel `χ`, the wall foot `f_b` and the near integral `I_b` are defined here;
`DeepHull.lean` imports them. The theorem proved here,
`nearfar_split_aux`, is the near/far split for every cell of a packing — bounded or not — in the form
`Σ_b (ℓ_b/d) I_b + κ_d ∫ χ_{h_i,d}(α_{𝒴_i}) dω ≤ κ_d (E[ρ_i^d] − T_d)`; `DeepHull.lean`'s
`nearfar_split` is this theorem.

**Route (volumes, no cube).** `κ_d (E[ρ_D^d] − T) = V(D) − T·V(B)` (polar formula, `V(B) = κ_d`).
For each facet claimant `b` the **near cone** `N_b = {c + t(ℓ_b ŷ_b + p) : p ∈ S_b, 0 < t ≤ 1}`
over the near base `S_b = {p ∈ ŷ_b^⊥ : |p| ≤ 1, f_b + p ∈ H}` lies in `D` (the segment from `c`
to a near facet point is within `1` of the segment `[c, b] ⊆ conv C`), and the cones are pairwise
null-disjoint (a common point puts the common exit point on two walls, a codimension-2 affine set
whose cone is a hyperplane). `V(N_b) − T V(B ∩ N_b) = (ℓ_b/d) I_b` by `volume_coneSet` twice.
Off the near directions `Near = ⋃_b dirs(N_b)` every ray stays in `H` up to `√2` (the first exit
wall of a shorter ray would be a near facet point), so the floors of `Floors.lean` (`union_route_floor`,
`inscribed_floor`, the unit ball) give `ρ_D ≥ F := min(√2, max(csc β, h_i))` there, and
`F^d − T ≥ χ_{h_i,d}(β)` pointwise, while `χ = 0` on `Near` (`β ≤ 45°`). Hence
`V(D) − T V(B) ≥ Σ_b [V(N_b) − T V(B ∩ N_b)] + V(D ∖ ⋃N_b) − T V(B ∖ ⋃N_b)`, the last bracket
`≥ κ_d ∫_{Far} (F^d − T) dω` by `volume_starSet` (`D ∖ ⋃ N_b ⊇ starSet(F·1_Far)`,
`B ∖ ⋃ N_b ⊆ starSet(1_Far)`). A box truncation is not needed: `Far` is defined
as the complement of the near directions, and the exit argument never uses boundedness.
-/

open MeasureTheory Metric Set InnerProductGeometry
open scoped RealInnerProductSpace Real ENNReal Pointwise

noncomputable section

namespace Sausage

/-! ### The far kernel and the near integral -/

/-- `csc β` for `β < 90°`, `1` from `90°` on. -/
def cscOne (β : ℝ) : ℝ := if β < π / 2 then 1 / Real.sin β else 1

/-- **The far kernel** `χ_{h,d}(β) = (min(√2, max(csc β, h))^d − T_d)·1[β > 45°]` (the
`√2` cap is inert for `h < √2`, the case in use). -/
def chi (d : ℕ) (h β : ℝ) : ℝ :=
  if π / 4 < β then min (Real.sqrt 2) (max (cscOne β) h) ^ d - T d else 0

/-- **Sign of the far kernel**: `h ≥ τ_d ⟹ χ_{h,d}(β) ≥ 0` for every `β` (`min(√2, max(csc β, h)) ≥ min(√2,
h) ≥ τ_d` since `τ_d < √2`, and `τ_d^d = T_d`). -/
theorem chi_nonneg_of_deep {d : ℕ} (hd : 1 ≤ d) {h : ℝ} (hτ : tau d ≤ h) (β : ℝ) :
    0 ≤ chi d h β := by
  unfold chi
  split_ifs with hβ
  · have hτ2 := tau_lt_sqrt_two hd
    have hτ0 := tau_pos d
    have hmin : tau d ≤ min (Real.sqrt 2) (max (cscOne β) h) :=
      le_min hτ2.le (hτ.trans (le_max_right _ _))
    have := pow_le_pow_left₀ hτ0.le hmin d
    rw [tau_pow hd] at this
    linarith
  · exact le_rfl

/-- `χ_{1,d} ≤ χ_{h,d}` pointwise for every `h` (for `h ≤ 1` the two
agree, since `csc β ≥ 1`). -/
theorem chi_one_le_chi (d : ℕ) (h β : ℝ) : chi d 1 β ≤ chi d h β := by
  unfold chi
  split_ifs with hβ
  · have hcsc : 1 ≤ cscOne β := by
      unfold cscOne
      split_ifs with hβ2
      · have hs : 0 < Real.sin β :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
        rw [le_div_iff₀ hs, one_mul]; exact Real.sin_le_one β
      · exact le_rfl
    have hmax : max (cscOne β) 1 ≤ max (cscOne β) h := by
      rw [max_eq_left hcsc]; exact le_max_left _ _
    have h0 : 0 ≤ min (Real.sqrt 2) (max (cscOne β) 1) :=
      le_min (Real.sqrt_nonneg 2) (by linarith [le_max_right (cscOne β) 1])
    have := pow_le_pow_left₀ h0 (min_le_min_left _ hmax) d
    linarith
  · exact le_rfl

/-! ### The near integral of a facet -/

/-- The foot `f_b = c + (L_b/2) ŷ_b` of the wall of claimant `b`. -/
def wallFoot {d : ℕ} (c b : E d) : E d := c + (dist b c / 2) • dir c b

/-- **The near integral** `I_b` of facet claimant `b`: over the points `x = f_b + p`
of the facet `F_b = H_i ∩ W_b` within the unit disc about the foot (`p ∈ ŷ_b^⊥`, `|p| ≤ 1`),
`∫ (1 − T_d (ℓ_b² + |p|²)^{−d/2}) dA(p)`, `dA` the Lebesgue measure of the `(d−1)`-dimensional
subspace `ŷ_b^⊥`. -/
def nearIntegral (d : ℕ) (C : Finset (E d)) (c b : E d) : ℝ :=
  ∫ p in {p : (ℝ ∙ dir c b)ᗮ | ‖p‖ ≤ 1 ∧ wallFoot c b + (p : E d) ∈ voronoiCell C c},
    (1 - T d * ((dist b c / 2) ^ 2 + ‖p‖ ^ 2) ^ (-(d : ℝ) / 2))


/-! ### The near cone of a facet claimant -/

section NearFar

variable {d : ℕ}

/-- `ℓ_b = L_b/2`, the wall distance of claimant `b`. -/
abbrev wallDist (c b : E d) : ℝ := dist b c / 2

/-- The near base `S_b = {p ∈ ŷ_b^⊥ : |p| ≤ 1, f_b + p ∈ H_i}` (the set `nearIntegral` integrates
over). -/
def nearBase (C : Finset (E d)) (c b : E d) : Set (ℝ ∙ dir c b)ᗮ :=
  {p | ‖p‖ ≤ 1 ∧ wallFoot c b + (p : E d) ∈ voronoiCell C c}

theorem nearIntegral_eq (C : Finset (E d)) (c b : E d) :
    nearIntegral d C c b = ∫ p in nearBase C c b,
      (1 - T d * ((dist b c / 2) ^ 2 + ‖p‖ ^ 2) ^ (-(d : ℝ) / 2)) := rfl

/-! #### Private helpers -/

private lemma aux_nf_mem_C {C : Finset (E d)} {c b : E d} (hb : b ∈ claimants C c) :
    b ∈ C ∧ b ≠ c := by
  classical
  exact ⟨(Finset.mem_filter.1 hb).1, (Finset.mem_filter.1 hb).2.2.1⟩

private lemma aux_nf_norm_dir {C : Finset (E d)} {c b : E d} (hb : b ∈ claimants C c) :
    ‖dir c b‖ = 1 :=
  norm_dir (aux_nf_mem_C hb).2

/-- `b − c = (2 ℓ_b) ŷ_b`. -/
private lemma aux_nf_sub_eq {c b : E d} (hbc : b ≠ c) :
    b - c = (2 * wallDist c b) • dir c b := by
  rw [wallDist, dist_eq_norm, dir, smul_smul,
    show 2 * (‖b - c‖ / 2) * ‖b - c‖⁻¹ = 1 by
      field_simp [norm_ne_zero_iff.2 (sub_ne_zero.2 hbc)],
    one_smul]

private lemma aux_nf_wallDist_pos {c b : E d} (hbc : b ≠ c) : 0 < wallDist c b := by
  unfold wallDist; exact div_pos (dist_pos.2 hbc) two_pos

/-- The half-space of `b` in wall form: `dist x c ≤ dist x b ↔ ⟨x − c, ŷ_b⟩ ≤ ℓ_b`. -/
private lemma aux_nf_dist_le_iff {c b : E d} (hbc : b ≠ c) (x : E d) :
    dist x c ≤ dist x b ↔ ⟪x - c, dir c b⟫ ≤ wallDist c b := by
  have hℓ := aux_nf_wallDist_pos hbc
  have key : ‖x - b‖ ^ 2 = ‖x - c‖ ^ 2 - 2 * ⟪x - c, b - c⟫ + ‖b - c‖ ^ 2 := by
    rw [show x - b = (x - c) - (b - c) by abel, norm_sub_sq_real]
  rw [dist_eq_norm, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), key,
    aux_nf_sub_eq hbc, real_inner_smul_right, norm_smul, norm_dir hbc, Real.norm_eq_abs,
    abs_of_pos (by linarith)]
  constructor <;> intro h <;> nlinarith

/-- `H_i` in wall form over the claimants. -/
private lemma aux_nf_mem_H_iff {C : Finset (E d)} {c : E d} (hc : c ∈ C) (x : E d) :
    x ∈ voronoiCell C c ↔ ∀ b ∈ claimants C c, ⟪x - c, dir c b⟫ ≤ wallDist c b := by
  rw [voronoiCell_eq_claimants C hc]
  exact forall₂_congr fun b hb => aux_nf_dist_le_iff (aux_nf_mem_C hb).2 x

private lemma aux_nf_wall_of_mem_H {C : Finset (E d)} {c b x : E d} (hb : b ∈ C) (hbc : b ≠ c)
    (hx : x ∈ voronoiCell C c) : ⟪x - c, dir c b⟫ ≤ wallDist c b :=
  (aux_nf_dist_le_iff hbc x).1 (hx b hb)

private lemma aux_nf_inner_dir_le {C : Finset (E d)} {c b : E d} (hb : b ∈ claimants C c)
    (u : sphere (0 : E d) 1) : ⟪(u : E d), dir c b⟫ ≤ 1 := by
  have := real_inner_le_norm (u : E d) (dir c b)
  rwa [norm_eq_of_mem_sphere, aux_nf_norm_dir hb, one_mul] at this

private lemma aux_nf_one_le_wallDist {C : Finset (E d)} (hC : IsPacking C) {c : E d}
    (hc : c ∈ C) {b : E d} (hb : b ∈ claimants C c) : 1 ≤ wallDist c b := by
  obtain ⟨hbC, hbc⟩ := aux_nf_mem_C hb
  have := hC b hbC c hc hbc
  unfold wallDist; linarith

private lemma aux_nf_inner_orth {η : E d} (p : (ℝ ∙ η)ᗮ) : ⟪(p : E d), η⟫ = 0 := by
  rw [real_inner_comm]; exact inner_orthogonal_singleton p

/-- `‖ℓ η + p‖² = ℓ² + ‖p‖²` for a unit `η` and `p ⊥ η`. -/
private lemma aux_nf_norm_sq {η : E d} (hη : ‖η‖ = 1) (ℓ : ℝ) (p : (ℝ ∙ η)ᗮ) :
    ‖ℓ • η + (p : E d)‖ ^ 2 = ℓ ^ 2 + ‖p‖ ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_left, inner_orthogonal_singleton p, norm_smul, hη,
    Real.norm_eq_abs, Submodule.norm_coe]
  simp [sq_abs]

private lemma aux_nf_norm_eq {η : E d} (hη : ‖η‖ = 1) (ℓ : ℝ) (p : (ℝ ∙ η)ᗮ) :
    ‖ℓ • η + (p : E d)‖ = Real.sqrt (ℓ ^ 2 + ‖p‖ ^ 2) := by
  rw [← aux_nf_norm_sq hη, Real.sqrt_sq (norm_nonneg _)]

private lemma aux_nf_rpow_neg_half {w : ℝ} (hw : 0 ≤ w) :
    w ^ (-(1 : ℝ) / 2) = (Real.sqrt w)⁻¹ := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hw]; congr 1; ring

/-- `⟨ℓ η + p, η⟩ = ℓ` for a unit `η` and `p ⊥ η`. -/
private lemma aux_nf_inner_foot {η : E d} (hη : ‖η‖ = 1) {ℓ : ℝ} (p : (ℝ ∙ η)ᗮ) :
    ⟪ℓ • η + (p : E d), η⟫ = ℓ := by
  rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hη, aux_nf_inner_orth]
  ring

private lemma aux_nf_foot_sub (c b x : E d) :
    wallFoot c b + x - c = wallDist c b • dir c b + x := by
  simp only [wallFoot]; abel

theorem measurableSet_nearBase (C : Finset (E d)) (c b : E d) :
    MeasurableSet (nearBase C c b) := by
  have : IsClosed (nearBase C c b) :=
    (isClosed_le continuous_norm continuous_const).inter
      ((isClosed_voronoiCell C c).preimage (continuous_const.add continuous_subtype_val))
  exact this.measurableSet

/-- The near cone `N_b = coneSet c ŷ_b ℓ_b S_b 1`. -/
def nearCone (C : Finset (E d)) (c b : E d) : Set (E d) :=
  coneSet c (dir c b) (wallDist c b) (nearBase C c b) (fun _ => 1)

/-- The ball-truncated near cone is the cone with fraction `(ℓ² + |p|²)^{−1/2}`. -/
theorem closedBall_inter_nearCone {C : Finset (E d)} (hC : IsPacking C) {c : E d} (hc : c ∈ C)
    {b : E d} (hb : b ∈ claimants C c) :
    closedBall c 1 ∩ nearCone C c b = coneSet c (dir c b) (wallDist c b) (nearBase C c b)
      (fun p => ((wallDist c b) ^ 2 + ‖p‖ ^ 2) ^ (-(1 : ℝ) / 2)) := by
  have hℓ1 := aux_nf_one_le_wallDist hC hc hb
  have hη := aux_nf_norm_dir hb
  ext x
  constructor
  · rintro ⟨hx, p, hp, t, ht0, -, rfl⟩
    refine ⟨p, hp, t, ht0, ?_, rfl⟩
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0.le,
      aux_nf_norm_eq hη] at hx
    have hs : 0 < Real.sqrt (wallDist c b ^ 2 + ‖p‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
    dsimp only
    rw [aux_nf_rpow_neg_half (by positivity), inv_eq_one_div, le_div_iff₀ hs]
    exact hx
  · rintro ⟨p, hp, t, ht0, htr, rfl⟩
    have hs1 : 1 ≤ Real.sqrt (wallDist c b ^ 2 + ‖p‖ ^ 2) :=
      Real.one_le_sqrt.2 (by nlinarith [sq_nonneg ‖p‖])
    have hs : 0 < Real.sqrt (wallDist c b ^ 2 + ‖p‖ ^ 2) := by linarith
    dsimp only at htr
    rw [aux_nf_rpow_neg_half (by positivity), inv_eq_one_div, le_div_iff₀ hs] at htr
    refine ⟨?_, p, hp, t, ht0, ?_, rfl⟩
    · rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht0.le, aux_nf_norm_eq hη]
      exact htr
    · nlinarith

/-- `1 ≤ ℓ_b` for a claimant of a packing. -/
theorem one_le_wallDist {C : Finset (E d)} (hC : IsPacking C) {c : E d} (hc : c ∈ C) {b : E d}
    (hb : b ∈ claimants C c) : 1 ≤ wallDist c b :=
  aux_nf_one_le_wallDist hC hc hb

/-- **The near volume element**: `V(N_b) − T V(B ∩ N_b) = (ℓ_b/d) I_b`. -/
theorem volume_nearCone_sub (hd : 1 ≤ d) {C : Finset (E d)} (hC : IsPacking C) {c : E d}
    (hc : c ∈ C) {b : E d} (hb : b ∈ claimants C c) :
    volume.real (nearCone C c b) - T d * volume.real (closedBall c 1 ∩ nearCone C c b) =
      wallDist c b / d * nearIntegral d C c b := by
  have hℓ1 := aux_nf_one_le_wallDist hC hc hb
  have hℓ : 0 < wallDist c b := by linarith
  have hη := aux_nf_norm_dir hb
  have hS := measurableSet_nearBase C c b
  set ℓ := wallDist c b with hℓdef
  have hw1 : ∀ p : (ℝ ∙ dir c b)ᗮ, 1 ≤ ℓ ^ 2 + ‖p‖ ^ 2 := fun p => by
    nlinarith [sq_nonneg ‖p‖]
  have hrm : Measurable fun p : (ℝ ∙ dir c b)ᗮ => (ℓ ^ 2 + ‖p‖ ^ 2) ^ (-(1 : ℝ) / 2) :=
    (measurable_const.add (measurable_norm.pow_const 2)).pow_const _
  have hr0 : ∀ p ∈ nearBase C c b, 0 ≤ (ℓ ^ 2 + ‖p‖ ^ 2) ^ (-(1 : ℝ) / 2) := fun p _ =>
    Real.rpow_nonneg (by linarith [hw1 p]) _
  have hr1 : ∀ p ∈ nearBase C c b, (ℓ ^ 2 + ‖p‖ ^ 2) ^ (-(1 : ℝ) / 2) ≤ 1 := fun p _ =>
    Real.rpow_le_one_of_one_le_of_nonpos (hw1 p) (by norm_num)
  have hpow : ∀ p : (ℝ ∙ dir c b)ᗮ, ((ℓ ^ 2 + ‖p‖ ^ 2) ^ (-(1 : ℝ) / 2)) ^ d =
      (ℓ ^ 2 + ‖p‖ ^ 2) ^ (-(d : ℝ) / 2) := fun p => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith [hw1 p])]
    congr 1; ring
  have hV1 := volume_coneSet hd c hη hℓ hS (measurable_const (a := (1 : ℝ)))
    (fun _ _ => zero_le_one) (fun _ _ => le_rfl)
  have hV2 := volume_coneSet hd c hη hℓ hS hrm hr0 hr1
  rw [← closedBall_inter_nearCone hC hc hb] at hV2
  simp only [one_pow, setIntegral_const, smul_eq_mul, mul_one] at hV1
  simp only [hpow] at hV2
  have hfin : volume (nearBase C c b) < ⊤ :=
    (measure_mono fun p hp => mem_closedBall_zero_iff.2 hp.1).trans_lt
      (measure_closedBall_lt_top (x := (0 : (ℝ ∙ dir c b)ᗮ)) (r := 1))
  have hint : IntegrableOn (fun p : (ℝ ∙ dir c b)ᗮ => T d * (ℓ ^ 2 + ‖p‖ ^ 2) ^ (-(d : ℝ) / 2))
      (nearBase C c b) := by
    refine IntegrableOn.of_bound hfin
      ((measurable_const.mul ((measurable_const.add (measurable_norm.pow_const 2)).pow_const
        _)).aestronglyMeasurable) (T d) (Filter.Eventually.of_forall fun p => ?_)
    have h0 : 0 ≤ (ℓ ^ 2 + ‖p‖ ^ 2) ^ (-(d : ℝ) / 2) :=
      Real.rpow_nonneg (by linarith [hw1 p]) _
    have h1 : (ℓ ^ 2 + ‖p‖ ^ 2) ^ (-(d : ℝ) / 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (hw1 p)
        (by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith)
    have hT := T_pos d
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    nlinarith
  have e : ∫ p in nearBase C c b, (1 - T d * (ℓ ^ 2 + ‖p‖ ^ 2) ^ (-(d : ℝ) / 2)) =
      volume.real (nearBase C c b) -
        T d * ∫ p in nearBase C c b, (ℓ ^ 2 + ‖p‖ ^ 2) ^ (-(d : ℝ) / 2) := by
    have h1 : IntegrableOn (fun _ : (ℝ ∙ dir c b)ᗮ => (1 : ℝ)) (nearBase C c b) :=
      integrableOn_const (C := (1 : ℝ)) hfin.ne
    rw [integral_sub h1 hint, integral_const_mul, setIntegral_const, smul_eq_mul, mul_one]
  rw [nearIntegral_eq]
  change volume.real (coneSet c (dir c b) ℓ (nearBase C c b) fun _ => 1) - _ =
    ℓ / d * ∫ p in nearBase C c b, (1 - T d * (ℓ ^ 2 + ‖p‖ ^ 2) ^ (-(d : ℝ) / 2))
  rw [e, hV1, hV2]
  ring

/-- The near cone lies in the cell piece `D_i` (its points are within `1` of `[c, b]`, and in
`H_i` by convexity). -/
theorem nearCone_subset_cellPiece {C : Finset (E d)} (hC : IsPacking C) {c : E d} (hc : c ∈ C)
    {b : E d} (hb : b ∈ claimants C c) : nearCone C c b ⊆ cellPiece C c := by
  obtain ⟨hbC, hbc⟩ := aux_nf_mem_C hb
  rintro x ⟨p, hp, t, ht0, ht1, rfl⟩
  have hp1 : ‖(p : E d)‖ ≤ 1 := hp.1
  refine ⟨?_, ?_⟩
  · have := convex_voronoiCell C c (mem_voronoiCell_self C c) hp.2 (a := 1 - t) (b := t)
      (by linarith) ht0.le (by ring)
    convert this using 1
    simp only [wallFoot]
    module
  · have hcC : c ∈ (C : Set (E d)) := by exact_mod_cast hc
    have hbC' : b ∈ (C : Set (E d)) := by exact_mod_cast hbC
    have hb_eq : b = c + (2 * wallDist c b) • dir c b := by
      rw [← aux_nf_sub_eq hbc]; abel
    have hseg : c + (t * wallDist c b) • dir c b ∈ convexHull ℝ (C : Set (E d)) := by
      refine segment_subset_convexHull hcC hbC' ⟨1 - t / 2, t / 2, by linarith, by linarith,
        by ring, ?_⟩
      generalize dir c b = y at hb_eq ⊢
      generalize wallDist c b = l at hb_eq ⊢
      subst hb_eq
      module
    have hball : t • (p : E d) ∈ closedBall (0 : E d) 1 := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg ht0.le]
      nlinarith [norm_nonneg (p : E d)]
    have := Set.add_mem_add hseg hball
    show _ ∈ convexHull ℝ (C : Set (E d)) + closedBall (0 : E d) 1
    convert this using 1
    module

/-- Two near cones of distinct claimants meet in a null set: a common point puts the common exit
point `z` on both walls, so `z − c ⊥ ℓ_{b′} ŷ_b − ℓ_b ŷ_{b′} ≠ 0`, and so does every point of the
cone over `z`. -/
theorem volume_nearCone_inter {C : Finset (E d)} (hC : IsPacking C) {c : E d} (hc : c ∈ C)
    {b b' : E d} (hb : b ∈ claimants C c) (hb' : b' ∈ claimants C c) (hne : b ≠ b') :
    volume (nearCone C c b ∩ nearCone C c b') = 0 := by
  obtain ⟨hbC, hbc⟩ := aux_nf_mem_C hb
  obtain ⟨hb'C, hb'c⟩ := aux_nf_mem_C hb'
  have hℓ := aux_nf_wallDist_pos hbc
  have hℓ' := aux_nf_wallDist_pos hb'c
  have hη := norm_dir hbc
  have hη' := norm_dir hb'c
  set v : E d := wallDist c b' • dir c b - wallDist c b • dir c b' with hv_def
  have hv : v ≠ 0 := by
    intro h0
    have e1 : wallDist c b' • dir c b = wallDist c b • dir c b' := sub_eq_zero.1 h0
    have e2 : wallDist c b' = wallDist c b := by
      have := congrArg norm e1
      rwa [norm_smul, norm_smul, hη, hη', Real.norm_of_nonneg hℓ'.le,
        Real.norm_of_nonneg hℓ.le, mul_one, mul_one] at this
    rw [e2] at e1
    have e3 : dir c b = dir c b' := smul_right_injective _ hℓ.ne' e1
    apply hne
    have h1 := aux_nf_sub_eq hbc
    have h2 := aux_nf_sub_eq hb'c
    rw [← e3, e2, ← h1] at h2
    exact (sub_left_injective h2).symm
  have hsub : nearCone C c b ∩ nearCone C c b' ⊆
      (fun x => x + -c) ⁻¹' (LinearMap.ker (innerₛₗ ℝ v) : Set (E d)) := by
    rintro x ⟨⟨p, hp, t, ht0, -, rfl⟩, ⟨p', hp', t', ht0', -, hx⟩⟩
    have hw : t • (wallDist c b • dir c b + (p : E d)) =
        t' • (wallDist c b' • dir c b' + (p' : E d)) := add_left_cancel hx
    have i1 : ⟪t • (wallDist c b • dir c b + (p : E d)), dir c b⟫ = t * wallDist c b := by
      rw [real_inner_smul_left, aux_nf_inner_foot hη]
    have i2 : ⟪t' • (wallDist c b' • dir c b' + (p' : E d)), dir c b'⟫ =
        t' * wallDist c b' := by
      rw [real_inner_smul_left, aux_nf_inner_foot hη']
    have w1 := aux_nf_wall_of_mem_H hb'C hb'c hp.2
    have w2 := aux_nf_wall_of_mem_H hbC hbc hp'.2
    rw [aux_nf_foot_sub] at w1 w2
    -- `⟨w, ŷ'⟩ = t ⟨z − c, ŷ'⟩ ≤ t ℓ'` and `⟨w, ŷ⟩ = t' ⟨z' − c, ŷ⟩ ≤ t' ℓ`
    have j1 : ⟪t • (wallDist c b • dir c b + (p : E d)), dir c b'⟫ ≤ t * wallDist c b' := by
      rw [real_inner_smul_left]; exact mul_le_mul_of_nonneg_left w1 ht0.le
    have j2 : ⟪t' • (wallDist c b' • dir c b' + (p' : E d)), dir c b⟫ ≤ t' * wallDist c b := by
      rw [real_inner_smul_left]; exact mul_le_mul_of_nonneg_left w2 ht0'.le
    rw [hw, i2] at j1
    rw [← hw, i1] at j2
    have htt : t = t' := le_antisymm (le_of_mul_le_mul_right j2 hℓ)
      (le_of_mul_le_mul_right j1 hℓ')
    simp only [mem_preimage, SetLike.mem_coe, LinearMap.mem_ker, innerₛₗ_apply_apply]
    rw [show c + t • (wallDist c b • dir c b + (p : E d)) + -c =
      t • (wallDist c b • dir c b + (p : E d)) by abel, hv_def, inner_sub_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_comm, i1, real_inner_comm, hw, i2,
      htt]
    ring
  refine measure_mono_null hsub ?_
  rw [measure_preimage_add_right]
  refine Measure.addHaar_submodule volume _ ?_
  intro h
  have hm : v ∈ LinearMap.ker (innerₛₗ ℝ v) := h ▸ Submodule.mem_top
  simp only [LinearMap.mem_ker, innerₛₗ_apply_apply, inner_self_eq_zero] at hm
  exact hv hm

/-! ### Near and far directions -/

/-- The ray through a near facet point: if `⟨u, ŷ_b⟩ = a > 0`, the crossing point
`c + (ℓ/a) u` is in `H_i` and within `1` of the foot, then `c + t u ∈ N_b` for `0 < t ≤ ℓ/a`. -/
private lemma aux_nf_mem_nearCone_of_cross {C : Finset (E d)} {c b : E d}
    (hb : b ∈ claimants C c) {u : E d} (ha : 0 < ⟪u, dir c b⟫)
    (hH : c + (wallDist c b / ⟪u, dir c b⟫) • u ∈ voronoiCell C c)
    (hn : ‖(wallDist c b / ⟪u, dir c b⟫) • u - wallDist c b • dir c b‖ ≤ 1) {t : ℝ}
    (ht0 : 0 < t) (ht : t ≤ wallDist c b / ⟪u, dir c b⟫) : c + t • u ∈ nearCone C c b := by
  have hbc := (aux_nf_mem_C hb).2
  have hη := norm_dir hbc
  have hℓ := aux_nf_wallDist_pos hbc
  set a := ⟪u, dir c b⟫ with ha_def
  set ℓ := wallDist c b with hℓ_def
  have hmem : (ℓ / a) • u - ℓ • dir c b ∈ (ℝ ∙ dir c b)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_comm, ← ha_def,
      real_inner_self_eq_norm_sq, hη]
    field_simp
    ring
  set p : (ℝ ∙ dir c b)ᗮ := ⟨_, hmem⟩
  have hp : (p : E d) = (ℓ / a) • u - ℓ • dir c b := rfl
  have hpb : p ∈ nearBase C c b := by
    refine ⟨?_, ?_⟩
    · show ‖(p : E d)‖ ≤ 1
      rw [hp]; exact hn
    · convert hH using 1
      rw [hp]; simp only [wallFoot, hℓ_def, wallDist]; abel
  refine ⟨p, hpb, t * a / ℓ, by positivity, ?_, ?_⟩
  · show t * a / ℓ ≤ 1
    rw [div_le_one hℓ]
    rw [le_div_iff₀ ha] at ht
    exact ht
  · rw [hp, add_sub_cancel, smul_smul]
    congr 2
    field_simp

/-- The near directions: those whose ray from `c` enters some near cone. -/
def nearDirs (C : Finset (E d)) (c : E d) : Set (sphere (0 : E d) 1) :=
  {u | ∃ b ∈ claimants C c, ∃ t : ℝ, 0 < t ∧ c + t • (u : E d) ∈ nearCone C c b}

/-- A direction is near for `b` iff its wall-crossing point `c + (ℓ/⟨u, ŷ⟩) u` is a near facet
point: `⟨u, ŷ_b⟩ > 0`, the crossing point is in `H_i`, and it is within `1` of the foot. -/
theorem mem_nearDirs_iff {C : Finset (E d)} (hC : IsPacking C) {c : E d} (hc : c ∈ C)
    (u : sphere (0 : E d) 1) :
    u ∈ nearDirs C c ↔ ∃ b ∈ claimants C c, 0 < ⟪(u : E d), dir c b⟫ ∧
      c + (wallDist c b / ⟪(u : E d), dir c b⟫) • (u : E d) ∈ voronoiCell C c ∧
      ‖(wallDist c b / ⟪(u : E d), dir c b⟫) • (u : E d) - wallDist c b • dir c b‖ ≤ 1 := by
  constructor
  · rintro ⟨b, hb, s, hs0, p, hp, t', ht'0, -, hx⟩
    have hbc := (aux_nf_mem_C hb).2
    have hη := norm_dir hbc
    have hℓ := aux_nf_wallDist_pos hbc
    have hsu : s • (u : E d) = t' • (wallDist c b • dir c b + (p : E d)) := add_left_cancel hx
    have hsa : s * ⟪(u : E d), dir c b⟫ = t' * wallDist c b := by
      rw [← real_inner_smul_left, hsu, real_inner_smul_left, aux_nf_inner_foot hη]
    have ha : 0 < ⟪(u : E d), dir c b⟫ := by
      by_contra h
      push Not at h
      nlinarith [mul_pos ht'0 hℓ]
    have hkey : (wallDist c b / ⟪(u : E d), dir c b⟫) • (u : E d) =
        wallDist c b • dir c b + (p : E d) := by
      have e : wallDist c b / ⟪(u : E d), dir c b⟫ = t'⁻¹ * s := by
        rw [div_eq_iff ha.ne', mul_assoc, hsa, ← mul_assoc, inv_mul_cancel₀ ht'0.ne', one_mul]
      rw [e, ← smul_smul, hsu, smul_smul, inv_mul_cancel₀ ht'0.ne', one_smul]
    refine ⟨b, hb, ha, ?_, ?_⟩
    · rw [hkey]
      convert hp.2 using 1
      simp only [wallFoot]; abel
    · rw [hkey, add_sub_cancel_left]
      exact hp.1
  · rintro ⟨b, hb, ha, hH, hn⟩
    have hℓ := aux_nf_wallDist_pos (aux_nf_mem_C hb).2
    exact ⟨b, hb, _, div_pos hℓ ha,
      aux_nf_mem_nearCone_of_cross hb ha hH hn (div_pos hℓ ha) le_rfl⟩

theorem measurableSet_nearDirs {C : Finset (E d)} (hC : IsPacking C) {c : E d} (hc : c ∈ C) :
    MeasurableSet (nearDirs C c) := by
  have e : nearDirs C c = ⋃ b ∈ claimants C c, {u : sphere (0 : E d) 1 |
      0 < ⟪(u : E d), dir c b⟫ ∧
      c + (wallDist c b / ⟪(u : E d), dir c b⟫) • (u : E d) ∈ voronoiCell C c ∧
      ‖(wallDist c b / ⟪(u : E d), dir c b⟫) • (u : E d) - wallDist c b • dir c b‖ ≤ 1} := by
    ext u
    rw [mem_nearDirs_iff hC hc]
    simp only [mem_iUnion, mem_ofPred_eq, exists_prop]
  rw [e]
  refine Finset.measurableSet_biUnion _ fun b _ => ?_
  have hf : Measurable fun u : sphere (0 : E d) 1 => ⟪(u : E d), dir c b⟫ :=
    (continuous_subtype_val.inner continuous_const).measurable
  have hg : Measurable fun u : sphere (0 : E d) 1 =>
      (wallDist c b / ⟪(u : E d), dir c b⟫) • (u : E d) :=
    (measurable_const.div hf).smul measurable_subtype_coe
  refine (measurableSet_lt measurable_const hf).inter
    (MeasurableSet.inter ?_ (measurableSet_le (hg.sub measurable_const).norm measurable_const))
  exact (isClosed_voronoiCell C c).measurableSet.preimage (measurable_const.add hg)

/-- On a near direction the whole segment up to the wall-crossing point lies in the near cone;
in particular the unit segment does (`ℓ_b ≥ 1`). -/
theorem segment_subset_nearCone_of_mem_nearDirs {C : Finset (E d)} (hC : IsPacking C) {c : E d}
    (hc : c ∈ C) {u : sphere (0 : E d) 1} (hu : u ∈ nearDirs C c) :
    ∃ b ∈ claimants C c, ∀ t : ℝ, 0 < t → t ≤ 1 → c + t • (u : E d) ∈ nearCone C c b := by
  obtain ⟨b, hb, ha, hH, hn⟩ := (mem_nearDirs_iff hC hc u).1 hu
  refine ⟨b, hb, fun t ht0 ht1 => aux_nf_mem_nearCone_of_cross hb ha hH hn ht0 ?_⟩
  have h1 := aux_nf_inner_dir_le hb u
  have hℓ1 := aux_nf_one_le_wallDist hC hc hb
  rw [le_div_iff₀ ha]
  nlinarith

/-- A near direction makes an angle `≤ 45°` with its claimant, so `β ≤ 45°` and `χ = 0`. -/
theorem chi_eq_zero_of_mem_nearDirs {C : Finset (E d)} (hC : IsPacking C) {c : E d} (hc : c ∈ C)
    {u : sphere (0 : E d) 1} (hu : u ∈ nearDirs C c) (h : ℝ) :
    chi d h (alphaE (claimantDirs C c) (u : E d)) = 0 := by
  obtain ⟨b, hb, ha, -, hn⟩ := (mem_nearDirs_iff hC hc u).1 hu
  have hbc := (aux_nf_mem_C hb).2
  have hη := norm_dir hbc
  have hℓ1 := aux_nf_one_le_wallDist hC hc hb
  have hu1 : ‖(u : E d)‖ = 1 := norm_eq_of_mem_sphere u
  set a := ⟪(u : E d), dir c b⟫ with ha_def
  set ℓ := wallDist c b with hℓ_def
  -- `‖(ℓ/a) u − ℓ ŷ‖² = (ℓ/a)² − ℓ²`
  have hsq : ‖(ℓ / a) • (u : E d) - ℓ • dir c b‖ ^ 2 = (ℓ / a) ^ 2 - ℓ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, hu1, hη, real_inner_smul_left,
      real_inner_smul_right, ← ha_def, Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one,
      sq_abs, sq_abs]
    field_simp
    ring
  have h1 : (ℓ / a) ^ 2 - ℓ ^ 2 ≤ 1 := by
    rw [← hsq]; nlinarith [norm_nonneg ((ℓ / a) • (u : E d) - ℓ • dir c b)]
  have ha2 : 1 ≤ 2 * a ^ 2 := by
    rw [div_pow] at h1
    have ha2pos : 0 < a ^ 2 := by positivity
    rw [sub_le_iff_le_add, div_le_iff₀ ha2pos] at h1
    have ha1 : a ≤ 1 := aux_nf_inner_dir_le hb u
    nlinarith [sq_nonneg ℓ, mul_le_mul_of_nonneg_left (show a ^ 2 ≤ 1 by nlinarith)
      (sq_nonneg ℓ)]
  have hs2 : Real.sqrt 2 / 2 ≤ a := by
    have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    have h2' := Real.sqrt_nonneg 2
    nlinarith
  have hang : angle (u : E d) (dir c b) ≤ π / 4 := by
    rw [angle, hu1, hη, mul_one, div_one, ← ha_def]
    exact Real.arccos_le_pi_div_four.2 hs2
  have hmem : dir c b ∈ claimantDirs C c := Finset.mem_image_of_mem _ hb
  have hne : (claimantDirs C c).Nonempty := ⟨_, hmem⟩
  have hβ : alphaE (claimantDirs C c) (u : E d) ≤ π / 4 := by
    refine le_trans ?_ hang
    simp only [alphaE, hne, dite_true]
    exact Finset.inf'_le _ hmem
  unfold chi
  simp [not_lt.2 hβ]

/-- **Off the near directions the ray stays in `H_i` up to `√2`** (the
first exit point of a shorter ray would be a near facet point). -/
theorem mem_voronoiCell_of_not_mem_nearDirs {C : Finset (E d)} (hC : IsPacking C) {c : E d}
    (hc : c ∈ C) {u : sphere (0 : E d) 1} (hu : u ∉ nearDirs C c) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t ≤ Real.sqrt 2) : c + t • (u : E d) ∈ voronoiCell C c := by
  classical
  have hu1 : ‖(u : E d)‖ = 1 := norm_eq_of_mem_sphere u
  by_contra hx
  rw [aux_nf_mem_H_iff hc] at hx
  push Not at hx
  obtain ⟨b0, hb0, hlt⟩ := hx
  rw [add_sub_cancel_left, real_inner_smul_left] at hlt
  have hℓ0 := aux_nf_wallDist_pos (aux_nf_mem_C hb0).2
  have ha0 : 0 < ⟪(u : E d), dir c b0⟫ := by
    by_contra h; push Not at h; nlinarith
  set T := (claimants C c).filter (fun b => 0 < ⟪(u : E d), dir c b⟫) with hT_def
  have hb0T : b0 ∈ T := Finset.mem_filter.2 ⟨hb0, ha0⟩
  have hT : T.Nonempty := ⟨b0, hb0T⟩
  set f : E d → ℝ := fun b => wallDist c b / ⟪(u : E d), dir c b⟫ with hf_def
  obtain ⟨bs, hbsT, hbs_eq⟩ := Finset.exists_mem_eq_inf' hT f
  set ts := T.inf' hT f with hts_def
  obtain ⟨hbs, has⟩ := Finset.mem_filter.1 hbsT
  have hℓs1 := aux_nf_one_le_wallDist hC hc hbs
  have hts_le : ts ≤ f b0 := Finset.inf'_le _ hb0T
  have hf0 : f b0 < t := by
    simp only [hf_def]; rw [div_lt_iff₀ ha0]; linarith
  have hts_pos : 0 < ts := by
    rw [hbs_eq]; simp only [hf_def]; exact div_pos (by linarith) has
  have htsa : ts * ⟪(u : E d), dir c bs⟫ = wallDist c bs := by
    rw [hbs_eq]; simp only [hf_def]; field_simp
  have hH : c + ts • (u : E d) ∈ voronoiCell C c := by
    rw [aux_nf_mem_H_iff hc]
    intro b hb
    rw [add_sub_cancel_left, real_inner_smul_left]
    have hℓb := aux_nf_wallDist_pos (aux_nf_mem_C hb).2
    by_cases hab : 0 < ⟪(u : E d), dir c b⟫
    · have hle : ts ≤ f b := Finset.inf'_le _ (Finset.mem_filter.2 ⟨hb, hab⟩)
      simp only [hf_def] at hle
      rwa [le_div_iff₀ hab] at hle
    · push Not at hab; nlinarith
  apply hu
  rw [mem_nearDirs_iff hC hc]
  have hfs : wallDist c bs / ⟪(u : E d), dir c bs⟫ = ts := by rw [hbs_eq]
  refine ⟨bs, hbs, has, by rw [hfs]; exact hH, ?_⟩
  rw [hfs]
  have hη := norm_dir (aux_nf_mem_C hbs).2
  have hsq : ‖ts • (u : E d) - wallDist c bs • dir c bs‖ ^ 2 = ts ^ 2 - wallDist c bs ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, hu1, hη, real_inner_smul_left,
      real_inner_smul_right, Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one, sq_abs,
      sq_abs]
    linear_combination (-2 * wallDist c bs) * htsa
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hts2 : ts ^ 2 < 2 := by nlinarith
  have hlt1 : ‖ts • (u : E d) - wallDist c bs • dir c bs‖ ^ 2 < 1 := by rw [hsq]; nlinarith
  nlinarith [norm_nonneg (ts • (u : E d) - wallDist c bs • dir c bs)]

private lemma aux_nf_measurable_cscOne : Measurable cscOne := by
  unfold cscOne
  exact Measurable.ite (measurableSet_Iio (a := π / 2))
    (measurable_const.div Real.measurable_sin) measurable_const

private lemma aux_nf_cscOne_nonneg {β : ℝ} (h0 : 0 ≤ β) (hπ : β ≤ π) : 0 ≤ cscOne β := by
  unfold cscOne
  split_ifs
  · exact div_nonneg zero_le_one (Real.sin_nonneg_of_nonneg_of_le_pi h0 hπ)
  · exact zero_le_one

/-- `A_E(u) ≤ 0 ⟺ α_E(u) ≥ 90°` (private copy of `Peel.lean`'s helper). -/
private lemma aux_nf_maxCos_nonpos_iff (D : Finset (E d)) (u : E d) :
    maxCos D u ≤ 0 ↔ π / 2 ≤ alphaE D u := by
  unfold maxCos alphaE
  split_ifs with hne
  · rw [Finset.sup'_le_iff, Finset.le_inf'_iff]
    exact forall₂_congr fun η _ => inner_nonpos_iff_pi_div_two_le_angle
  · constructor
    · intro _; linarith [Real.pi_pos]
    · intro _; norm_num

private lemma aux_nf_hDepth_of_empty {C : Finset (E d)} {c : E d}
    (hne : ¬ (claimants C c).Nonempty) : hDepth C c = 1 := by
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  simp [hDepth, Lmin, hne, Real.sInf_empty]

/-- The far floor `F(u) = min(√2, max(csc β(u), h_i))`, `β = α_{𝒴_i}(u)`, `csc := 1` from `90°`. -/
def farFloor (C : Finset (E d)) (c : E d) (u : sphere (0 : E d) 1) : ℝ :=
  min (Real.sqrt 2) (max (cscOne (alphaE (claimantDirs C c) (u : E d))) (hDepth C c))

theorem measurable_farFloor (C : Finset (E d)) (c : E d) : Measurable (farFloor C c) :=
  measurable_const.min
    ((aux_nf_measurable_cscOne.comp (measurable_alphaE _)).max measurable_const)

theorem farFloor_nonneg (C : Finset (E d)) (c : E d) (u : sphere (0 : E d) 1) :
    0 ≤ farFloor C c u :=
  le_min (Real.sqrt_nonneg 2) ((aux_nf_cscOne_nonneg (alphaE_nonneg _ _)
    (alphaE_le_pi _ _)).trans (le_max_left _ _))

theorem farFloor_le_sqrt_two (C : Finset (E d)) (c : E d) (u : sphere (0 : E d) 1) :
    farFloor C c u ≤ Real.sqrt 2 := min_le_left _ _

/-- **The capsule floor off the near directions**: `c + t u ∈ D_i` for `0 ≤ t ≤ F(u)` — the
capsule of the nearest claimant (`union_route_floor`), the inscribed ball of radius `h_i`
(`inscribed_floor`), and the unit ball. -/
theorem mem_cellPiece_of_le_farFloor {C : Finset (E d)} (hC : IsPacking C) {c : E d} (hc : c ∈ C)
    {u : sphere (0 : E d) 1} (hu : u ∉ nearDirs C c) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t ≤ farFloor C c u) : c + t • (u : E d) ∈ cellPiece C c := by
  have hu1 : ‖(u : E d)‖ = 1 := norm_eq_of_mem_sphere u
  have hH := mem_voronoiCell_of_not_mem_nearDirs hC hc hu ht0
    (ht.trans (farFloor_le_sqrt_two C c u))
  have hball : t ≤ 1 → c + t • (u : E d) ∈ cellPiece C c := fun h1 => by
    apply closedBall_subset_cellPiece hC hc
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hu1, mul_one,
      Real.norm_of_nonneg ht0]
    exact h1
  have ht' : t ≤ max (cscOne (alphaE (claimantDirs C c) (u : E d))) (hDepth C c) :=
    ht.trans (min_le_right _ _)
  rcases le_max_iff.1 ht' with h1 | h2
  · unfold cscOne at h1
    split_ifs at h1 with hβ
    · have hA : 0 < maxCos (claimantDirs C c) (u : E d) := by
        by_contra h
        push Not at h
        exact absurd ((aux_nf_maxCos_nonpos_iff _ _).1 h) (not_le.2 hβ)
      refine union_route_floor C hc hu1 hA ht0 hH ?_
      have hs0 : 0 ≤ Real.sin (alphaE (claimantDirs C c) (u : E d)) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (alphaE_nonneg _ _) (alphaE_le_pi _ _)
      rcases hs0.eq_or_lt with hs | hs
      · rw [← hs, mul_zero]; exact zero_le_one
      · rwa [le_div_iff₀ hs] at h1
    · exact hball h1
  · by_cases hne : (claimants C c).Nonempty
    · exact inscribed_floor C hc hne hu1 ht0 hH h2
    · rw [aux_nf_hDepth_of_empty hne] at h2
      exact hball h2

/-- `F(u)^d − T_d ≥ χ_{h_i,d}(β(u))` wherever `β(u) > 0` (`d ≥ 1`). -/
private lemma aux_nf_chi_le_farFloor_pow_sub_of_pos (hd : 1 ≤ d) (C : Finset (E d)) (c : E d)
    (u : sphere (0 : E d) 1) (hβ0 : 0 < alphaE (claimantDirs C c) (u : E d)) :
    chi d (hDepth C c) (alphaE (claimantDirs C c) (u : E d)) ≤ farFloor C c u ^ d - T d := by
  unfold chi farFloor
  split_ifs with hβ
  · exact le_rfl
  · push Not at hβ
    set β := alphaE (claimantDirs C c) (u : E d)
    have hpi := Real.pi_pos
    have hs : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hβ0 (by linarith)
    have hsle : Real.sin β ≤ Real.sqrt 2 / 2 := by
      rw [← Real.sin_pi_div_four]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hβ
    have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    have hcsc : Real.sqrt 2 ≤ cscOne β := by
      unfold cscOne
      have hlt : β < π / 2 := by linarith
      simp only [hlt, ↓reduceIte]
      rw [le_div_iff₀ hs]
      nlinarith [Real.sqrt_nonneg 2]
    rw [min_eq_left (hcsc.trans (le_max_left _ _))]
    linarith [T_lt_sqrt_two_pow hd]

/-! #### `chi_le_farFloor_pow_sub` fails at `β = 0` (`cscOne 0 = 1/sin 0 = 0`) -/

private lemma aux_nf_cex_inner (x : E 1) :
    ⟪x, EuclideanSpace.single (0 : Fin 1) (1 : ℝ)⟫ = x 0 := by
  rw [EuclideanSpace.inner_single_right]; simp

private lemma aux_nf_cex_ext {x y : E 1} (h : x 0 = y 0) : x = y := by
  ext i; fin_cases i; simpa using h

private lemma aux_nf_cex_norm_e : ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1 := by simp

/-- In `E 1`, with `e = (1)`, `C = {0, 2e}`: the face of `2e` is the single point `e`. -/
private lemma aux_nf_cex_face :
    voronoiCell ({0, (2 : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)} : Finset (E 1)) 0 ∩
      bisector 0 ((2 : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) =
      {EuclideanSpace.single (0 : Fin 1) (1 : ℝ)} := by
  set e := EuclideanSpace.single (0 : Fin 1) (1 : ℝ) with he
  have he1 : ‖e‖ = 1 := aux_nf_cex_norm_e
  have key : ∀ x : E 1, dist x 0 = dist x ((2 : ℝ) • e) ↔ x 0 = 1 := by
    intro x
    have h : ‖x - (2 : ℝ) • e‖ ^ 2 = ‖x‖ ^ 2 - 4 * x 0 + 4 := by
      rw [norm_sub_sq_real, real_inner_smul_right, aux_nf_cex_inner, norm_smul, he1]
      norm_num; ring
    rw [dist_eq_norm, dist_eq_norm, sub_zero, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), h]
    constructor <;> intro h' <;> linarith
  ext x
  simp only [mem_inter_iff, mem_singleton_iff]
  constructor
  · rintro ⟨-, hx⟩
    exact aux_nf_cex_ext (by rw [(key x).1 hx, he]; simp)
  · rintro rfl
    have he0 : e 0 = 1 := by rw [he]; simp
    refine ⟨?_, (key e).2 he0⟩
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact le_rfl
    · exact ((key e).2 he0).le

/-- The two-centre configuration in `E 1`: `claimants = {2e}`, `𝒴 = {e}`, `h ≤ −1`. -/
private lemma aux_nf_cex_config :
    claimantDirs ({0, (2 : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)} : Finset (E 1)) 0 =
      {EuclideanSpace.single (0 : Fin 1) (1 : ℝ)} ∧
    hDepth ({0, (2 : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)} : Finset (E 1)) 0 ≤ -1 := by
  classical
  set e := EuclideanSpace.single (0 : Fin 1) (1 : ℝ) with he
  set C : Finset (E 1) := {0, (2 : ℝ) • e} with hC
  have he1 : ‖e‖ = 1 := aux_nf_cex_norm_e
  have hb2 : ‖(2 : ℝ) • e‖ = 2 := by rw [norm_smul, he1]; norm_num
  have hb0 : (2 : ℝ) • e ≠ 0 := by
    intro h; rw [h, norm_zero] at hb2; norm_num at hb2
  have hcl : claimants C 0 = {(2 : ℝ) • e} := by
    ext x
    simp only [claimants, Finset.mem_filter, hC, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hx | hx, hfc⟩
      · exact absurd hx hfc.2.1
      · exact hx
    · rintro rfl
      refine ⟨Or.inr rfl, by simp, hb0, ?_, ?_⟩
      · rw [aux_nf_cex_face]; exact singleton_nonempty _
      · rw [aux_nf_cex_face, vectorSpan_singleton, finrank_bot]
  have hdir : dir 0 ((2 : ℝ) • e) = e := by
    rw [dir, sub_zero, hb2, smul_smul]; norm_num
  have hdirs : claimantDirs C 0 = {e} := by
    rw [claimantDirs, hcl, Finset.image_singleton, hdir]
  refine ⟨hdirs, ?_⟩
  have hL : Lmin C 0 = 2 := by
    rw [Lmin, hcl, Finset.image_singleton, Finset.coe_singleton, csInf_singleton, dist_eq_norm,
      sub_zero, hb2]
  have hmax : ∀ u : sphere (0 : E 1) 1, maxCos {e} (u : E 1) = ⟪(u : E 1), e⟫ := fun u => by
    simp [maxCos]
  have hz : zetaCell C 0 ≤ -1 := by
    rw [zetaCell, hdirs, zeta]
    have hbdd : BddBelow (range fun u : sphere (0 : E 1) 1 => maxCos {e} (u : E 1)) := by
      refine ⟨-1, ?_⟩
      rintro _ ⟨u, rfl⟩
      show -1 ≤ maxCos {e} (u : E 1)
      rw [hmax]
      have h1 := abs_real_inner_le_norm (u : E 1) e
      rw [norm_eq_of_mem_sphere u, he1, mul_one] at h1
      linarith [neg_abs_le ⟪(u : E 1), e⟫]
    have hne : -e ∈ sphere (0 : E 1) 1 := by simp [he1]
    refine (ciInf_le hbdd ⟨-e, hne⟩).trans ?_
    rw [hmax]
    simp only [inner_neg_left, real_inner_self_eq_norm_sq, he1]
    norm_num
  rw [hDepth, hL]
  linarith

/-- **`chi_le_farFloor_pow_sub` is false as stated**: in `E 1` with `C = {0, 2e}`, `c = 0` and
`u = e` (the claimant direction), `β = α_𝒴(e) = 0`, so `χ = 0` while `cscOne 0 = 1/sin 0 = 0`
(Lean's `1/0 = 0`) and `h_0 = 1 + L_min ζ = 1 + 2·(−1) ≤ −1`, giving `F(e) = min(√2, max(0, h)) = 0`
and `F^1 − T_1 = −T_1 < 0`. The same failure occurs in every `d ≥ 1` at every claimant direction
of a cell with `h_i < τ_d` (an `ω`-null set of directions, which is why `nearfar_split_aux`
survives). -/
lemma aux_nf_chi_le_farFloor_pow_sub_counterexample :
    ¬ ∀ (C : Finset (E 1)) (c : E 1) (u : sphere (0 : E 1) 1),
      chi 1 (hDepth C c) (alphaE (claimantDirs C c) (u : E 1)) ≤ farFloor C c u ^ 1 - T 1 := by
  intro h
  set e := EuclideanSpace.single (0 : Fin 1) (1 : ℝ) with he
  have he1 : ‖e‖ = 1 := aux_nf_cex_norm_e
  obtain ⟨hdirs, hD⟩ := aux_nf_cex_config
  have hmem : e ∈ sphere (0 : E 1) 1 := by simp [he1]
  have := h {0, (2 : ℝ) • e} 0 ⟨e, hmem⟩
  have he0 : e ≠ 0 := by intro h0; rw [h0, norm_zero] at he1; norm_num at he1
  have hα : alphaE (claimantDirs ({0, (2 : ℝ) • e} : Finset (E 1)) 0) e = 0 := by
    rw [hdirs]
    simp only [alphaE, Finset.singleton_nonempty, dite_true, Finset.inf'_singleton]
    exact angle_self he0
  have hcsc : cscOne 0 = 0 := by simp [cscOne, Real.pi_pos]
  simp only [farFloor] at this
  rw [hα, hcsc, max_eq_left (by linarith), min_eq_right (Real.sqrt_nonneg 2)] at this
  have hchi : chi 1 (hDepth ({0, (2 : ℝ) • e} : Finset (E 1)) 0) 0 = 0 := by
    unfold chi
    split_ifs with h0
    · linarith [Real.pi_pos]
    · rfl
  rw [hchi] at this
  linarith [T_pos 1]

/-- `F(u)^d − T_d ≥ χ_{h_i,d}(β(u))` pointwise for `β > 0` (`d ≥ 1`): equality where `β > 45°`;
where `0 < β ≤ 45°`, `csc β ≥ √2` makes `F = √2` and `√2^d > T_d`. The hypothesis
`0 < β` is needed: without it the statement is false at a claimant
direction, where Lean's `1/sin 0 = 0` makes `cscOne 0 = 0`
(`aux_nf_chi_le_farFloor_pow_sub_counterexample`); the claimant directions are `ω`-null
(`aux_nf_omega_alphaE_zero_null`), which is how the assembly uses this lemma. -/
theorem chi_le_farFloor_pow_sub (hd : 1 ≤ d) (C : Finset (E d)) (c : E d)
    (u : sphere (0 : E d) 1) (hβ0 : 0 < alphaE (claimantDirs C c) (u : E d)) :
    chi d (hDepth C c) (alphaE (claimantDirs C c) (u : E d)) ≤ farFloor C c u ^ d - T d :=
  aux_nf_chi_le_farFloor_pow_sub_of_pos hd C c u hβ0

/-! ### The assembly -/

private lemma aux_nf_measurableSet_nearCone {C : Finset (E d)} {c b : E d}
    (hb : b ∈ claimants C c) : MeasurableSet (nearCone C c b) :=
  measurableSet_coneSet c (aux_nf_norm_dir hb) (aux_nf_wallDist_pos (aux_nf_mem_C hb).2)
    (measurableSet_nearBase C c b) measurable_const

/-- The near cones are pairwise null-disjoint, so the volume of their union is the sum. -/
theorem volume_biUnion_nearCone {C : Finset (E d)} (hC : IsPacking C) {c : E d} (hc : c ∈ C) :
    volume.real (⋃ b ∈ claimants C c, nearCone C c b) =
      ∑ b ∈ claimants C c, volume.real (nearCone C c b) := by
  refine measureReal_biUnion_finset₀ (fun b hb b' hb' hne => volume_nearCone_inter hC hc hb hb' hne)
    (fun b hb => (aux_nf_measurableSet_nearCone hb).nullMeasurableSet) (fun b hb => ?_)
  exact ((measure_mono (nearCone_subset_cellPiece hC hc hb)).trans_lt
    (isCompact_cellPiece C c).measure_lt_top).ne

theorem volume_closedBall_inter_biUnion_nearCone {C : Finset (E d)} (hC : IsPacking C)
    {c : E d} (hc : c ∈ C) :
    volume.real (closedBall c 1 ∩ ⋃ b ∈ claimants C c, nearCone C c b) =
      ∑ b ∈ claimants C c, volume.real (closedBall c 1 ∩ nearCone C c b) := by
  rw [Set.inter_iUnion₂]
  refine measureReal_biUnion_finset₀ (fun b hb b' hb' hne => ?_)
    (fun b hb => (measurableSet_closedBall.inter
      (aux_nf_measurableSet_nearCone hb)).nullMeasurableSet) (fun b hb => ?_)
  · exact measure_mono_null (inter_subset_inter inter_subset_right inter_subset_right)
      (volume_nearCone_inter hC hc hb hb' hne)
  · exact ((measure_mono inter_subset_left).trans_lt measure_closedBall_lt_top).ne

/-- `starSet(F · 1_Far) ⊆ D_i ∖ ⋃ N_b` up to the apex `c`. -/
theorem starSet_farFloor_subset {C : Finset (E d)} (hC : IsPacking C) {c : E d} (hc : c ∈ C)
    {η : E d} (hη : ‖η‖ = 1) :
    starSet c η hη ((nearDirs C c)ᶜ.indicator (farFloor C c)) ⊆
      (cellPiece C c \ ⋃ b ∈ claimants C c, nearCone C c b) ∪ {c} := by
  intro x hx
  by_cases hxc : x = c
  · exact Or.inr hxc
  left
  have hy : x - c ≠ 0 := sub_ne_zero.2 hxc
  set u := sphereProj η hη (x - c) with hu_def
  have ht0 : 0 < ‖x - c‖ := norm_pos_iff.2 hy
  have hxeq : x = c + ‖x - c‖ • (u : E d) := by
    rw [hu_def, smul_sphereProj hη hy]; abel
  have hx' : ‖x - c‖ ≤ (nearDirs C c)ᶜ.indicator (farFloor C c) u := hx
  have hu : u ∉ nearDirs C c := by
    intro hu
    rw [Set.indicator_of_notMem (show u ∉ (nearDirs C c)ᶜ from fun h => h hu)] at hx'
    linarith
  rw [Set.indicator_of_mem hu] at hx'
  refine ⟨?_, ?_⟩
  · rw [hxeq]; exact mem_cellPiece_of_le_farFloor hC hc hu ht0.le hx'
  · simp only [mem_iUnion]
    rintro ⟨b, hb, hxN⟩
    exact hu ⟨b, hb, _, ht0, hxeq ▸ hxN⟩

/-- `B ∖ ⋃ N_b ⊆ starSet(1_Far)`. -/
theorem closedBall_diff_subset_starSet {C : Finset (E d)} (hC : IsPacking C) {c : E d}
    (hc : c ∈ C) {η : E d} (hη : ‖η‖ = 1) :
    closedBall c 1 \ ⋃ b ∈ claimants C c, nearCone C c b ⊆
      starSet c η hη ((nearDirs C c)ᶜ.indicator 1) := by
  rintro x ⟨hxB, hxU⟩
  show ‖x - c‖ ≤ (nearDirs C c)ᶜ.indicator 1 (sphereProj η hη (x - c))
  by_cases hxc : x = c
  · rw [hxc, sub_self, norm_zero]
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hy : x - c ≠ 0 := sub_ne_zero.2 hxc
  set u := sphereProj η hη (x - c) with hu_def
  have ht0 : 0 < ‖x - c‖ := norm_pos_iff.2 hy
  have ht1 : ‖x - c‖ ≤ 1 := by rw [← dist_eq_norm]; exact hxB
  have hxeq : x = c + ‖x - c‖ • (u : E d) := by
    rw [hu_def, smul_sphereProj hη hy]; abel
  by_cases hu : u ∈ nearDirs C c
  · obtain ⟨b, hb, hseg⟩ := segment_subset_nearCone_of_mem_nearDirs hC hc hu
    exact absurd (mem_biUnion hb (hxeq ▸ hseg _ ht0 ht1)) hxU
  · rw [Set.indicator_of_mem hu]
    exact ht1

/-- The directions `u` with `α_{𝒴}(u) = 0` (the claimant directions themselves) are `ω`-null for
`d ≥ 2`: each is a point of the sphere, inside the great subsphere `⟨u, w⟩ = 0` of any
`w ⊥ ŷ`, `w ≠ 0`. -/
private lemma aux_nf_omega_alphaE_zero_null (hd : 2 ≤ d) (C : Finset (E d)) (c : E d) :
    omega d {u | alphaE (claimantDirs C c) (u : E d) = 0} = 0 := by
  have hsub : {u : sphere (0 : E d) 1 | alphaE (claimantDirs C c) (u : E d) = 0} ⊆
      ⋃ η ∈ (claimantDirs C c : Set (E d)), {u : sphere (0 : E d) 1 | (u : E d) = η} := by
    intro u hu
    simp only [mem_ofPred_eq] at hu
    by_cases hne : (claimantDirs C c).Nonempty
    · simp only [alphaE, hne, dite_true] at hu
      obtain ⟨η, hη, hηeq⟩ := Finset.exists_mem_eq_inf' hne (fun η => angle (u : E d) η)
      rw [hηeq] at hu
      obtain ⟨-, r, hr, hreq⟩ := angle_eq_zero_iff.1 hu
      have hu1 : ‖(u : E d)‖ = 1 := norm_eq_of_mem_sphere u
      have hη1 := norm_claimantDirs_eq_one C c η hη
      have hr1 : r = 1 := by
        have := congrArg norm hreq
        rwa [norm_smul, hu1, hη1, mul_one, Real.norm_of_nonneg hr.le, eq_comm] at this
      rw [hr1, one_smul] at hreq
      exact mem_biUnion (Finset.mem_coe.2 hη) hreq.symm
    · simp only [alphaE, hne, dite_false] at hu
      exact absurd hu Real.pi_pos.ne'
  refine measure_mono_null hsub ((measure_biUnion_null_iff (Finset.countable_toSet _)).2 ?_)
  intro η hη
  have hη1 := norm_claimantDirs_eq_one C c η hη
  have hη0 : η ≠ 0 := by rintro rfl; simp at hη1
  have hrank := finrank_orthogonal_singleton (by omega : 1 ≤ d) hη0
  obtain ⟨w, hw⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℝ)
    (M := (ℝ ∙ η)ᗮ)).1 (by omega)
  have hw0 : (w : E d) ≠ 0 := fun h => hw (Subtype.ext h)
  refine measure_mono_null ?_ (omega_hyperplane_null hw0)
  intro u hu
  simp only [mem_ofPred_eq] at hu ⊢
  rw [hu]
  exact inner_orthogonal_singleton w

/-- `χ_{h,d} ∘ α_E` is bounded and measurable on the sphere, hence `ω`-integrable. -/
private lemma aux_nf_integrable_chi (h : ℝ) (Ecode : Finset (E d)) :
    Integrable (fun u : sphere (0 : E d) 1 => chi d h (alphaE Ecode (u : E d))) (omega d) := by
  have hm : Measurable (chi d h) := by
    unfold chi
    exact Measurable.ite (measurableSet_Ioi (a := π / 4))
      (((measurable_const.min (aux_nf_measurable_cscOne.max measurable_const)).pow_const
        d).sub_const _) measurable_const
  refine Integrable.of_bound (hm.comp (measurable_alphaE Ecode)).aestronglyMeasurable
    (Real.sqrt 2 ^ d + T d) (Filter.Eventually.of_forall fun u => ?_)
  have hT := T_pos d
  have hs := Real.sqrt_nonneg 2
  have hpow := pow_nonneg hs d
  simp only [Real.norm_eq_abs]
  unfold chi
  split_ifs
  · set β := alphaE Ecode (u : E d)
    have m0 : 0 ≤ min (Real.sqrt 2) (max (cscOne β) h) :=
      le_min hs ((aux_nf_cscOne_nonneg (alphaE_nonneg _ _) (alphaE_le_pi _ _)).trans
        (le_max_left _ _))
    have m1 : min (Real.sqrt 2) (max (cscOne β) h) ^ d ≤ Real.sqrt 2 ^ d :=
      pow_le_pow_left₀ m0 (min_le_left _ _) d
    have m2 := pow_nonneg m0 d
    rw [abs_le]
    constructor <;> linarith
  · rw [abs_zero]; positivity

/-- **The near/far split**, every cell of a packing, `d ≥ 2` (binder-identical to
`DeepHull.lean`'s `nearfar_split`, which is this theorem). -/
theorem nearfar_split_aux (hd : 2 ≤ d) {C : Finset (E d)} (hC : IsPacking C) {c : E d}
    (hc : c ∈ C) :
    (∑ b ∈ claimants C c, (dist b c / 2 / d) * nearIntegral d C c b) +
      kappa d * (∫ u, chi d (hDepth C c) (alphaE (claimantDirs C c) (u : E d)) ∂(omega d))
      ≤ kappa d * ((∫ u, rho C c (u : E d) ^ d ∂(omega d)) - T d) := by
  classical
  have hd1 : 1 ≤ d := by omega
  set U := ⋃ b ∈ claimants C c, nearCone C c b with hU_def
  set D := cellPiece C c with hD_def
  set B := closedBall c 1 with hB_def
  have hUm : MeasurableSet U :=
    Finset.measurableSet_biUnion _ fun b hb => aux_nf_measurableSet_nearCone hb
  have hDfin : volume D ≠ ⊤ := (isCompact_cellPiece C c).measure_lt_top.ne
  have hBfin : volume B ≠ ⊤ := measure_closedBall_lt_top.ne
  have hUD : U ⊆ D := iUnion₂_subset fun b hb => nearCone_subset_cellPiece hC hc hb
  have hκ := kappa_pos d
  have hT := T_pos d
  -- (a) the polar formula and the unit ball
  have hVD : volume.real D = kappa d * ∫ u, rho C c (u : E d) ^ d ∂(omega d) :=
    volume_eq_kappa_mul_integral_radial_pow hd1 D c (isCompact_cellPiece C c)
      (starConvex_cellPiece C hc)
  have hVB : volume.real B = kappa d := by
    rw [Measure.real, volume_closedBall_eq_kappa hd1, ENNReal.toReal_ofReal hκ.le]
  -- (b) the near/far splits of `D` and `B`
  have hDsplit : volume.real D = volume.real U + volume.real (D \ U) := by
    rw [← measureReal_inter_add_sdiff hUm hDfin, inter_eq_right.2 hUD]
  have hBsplit : volume.real B = volume.real (B ∩ U) + volume.real (B \ U) :=
    (measureReal_inter_add_sdiff hUm hBfin).symm
  have hUsum := volume_biUnion_nearCone hC hc
  have hBUsum := volume_closedBall_inter_biUnion_nearCone hC hc
  have hnear : (∑ b ∈ claimants C c, (dist b c / 2 / d) * nearIntegral d C c b) =
      volume.real U - T d * volume.real (B ∩ U) := by
    rw [hUsum, hBUsum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun b hb => (volume_nearCone_sub hd1 hC hc hb).symm
  -- the pole for `sphereProj`
  set η : E d := EuclideanSpace.single (⟨0, by omega⟩ : Fin d) (1 : ℝ) with hη_def
  have hη : ‖η‖ = 1 := by simp [hη_def]
  have hND := measurableSet_nearDirs hC hc
  set F := (nearDirs C c)ᶜ.indicator (farFloor C c) with hF_def
  set G := (nearDirs C c)ᶜ.indicator (1 : sphere (0 : E d) 1 → ℝ) with hG_def
  have hFm : Measurable F := (measurable_farFloor C c).indicator hND.compl
  have hGm : Measurable G := measurable_one.indicator hND.compl
  have hF0 : ∀ u, 0 ≤ F u := fun u => Set.indicator_nonneg (fun u _ => farFloor_nonneg C c u) u
  have hG0 : ∀ u, 0 ≤ G u := fun u => Set.indicator_nonneg (fun _ _ => zero_le_one) u
  have hFM : ∀ u, F u ≤ Real.sqrt 2 := fun u => by
    by_cases hu : u ∈ (nearDirs C c)ᶜ
    · rw [hF_def, Set.indicator_of_mem hu]; exact farFloor_le_sqrt_two C c u
    · rw [hF_def, Set.indicator_of_notMem hu]; exact Real.sqrt_nonneg 2
  have hGM : ∀ u, G u ≤ 1 := fun u => by
    by_cases hu : u ∈ (nearDirs C c)ᶜ
    · rw [hG_def, Set.indicator_of_mem hu]; rfl
    · rw [hG_def, Set.indicator_of_notMem hu]; exact zero_le_one
  -- (c) `V(D ∖ U) ≥ κ ∫ F^d`
  have hstarF := volume_starSet hd1 c hη hFm hF0 hFM
  have hc_D : volume.real (starSet c η hη F) ≤ volume.real (D \ U) := by
    have hsub := starSet_farFloor_subset hC hc hη
    have hfin : volume ((D \ U) ∪ {c}) ≠ ⊤ :=
      ((measure_mono (union_subset sdiff_subset
        (singleton_subset_iff.2 (mem_cellPiece_self C c hc)))).trans_lt
        (isCompact_cellPiece C c).measure_lt_top).ne
    have h1 := measureReal_mono hsub hfin
    have h2 := measureReal_union_le (μ := volume) (D \ U) {c}
    have : Nontrivial (E d) := ⟨⟨η, 0, fun h => by rw [h, norm_zero] at hη; exact zero_ne_one hη⟩⟩
    have h3 : volume.real ({c} : Set (E d)) = 0 := by
      rw [Measure.real, measure_singleton, ENNReal.toReal_zero]
    linarith
  -- (d) `V(B ∖ U) ≤ κ ∫ G^d`
  have hstarG := volume_starSet hd1 c hη hGm hG0 hGM
  have hd_B : volume.real (B \ U) ≤ volume.real (starSet c η hη G) := by
    refine measureReal_mono (closedBall_diff_subset_starSet hC hc hη) ?_
    refine ((measure_mono (t := B) fun x hx => ?_).trans_lt measure_closedBall_lt_top).ne
    have hx' : ‖x - c‖ ≤ G (sphereProj η hη (x - c)) := hx
    rw [hB_def, mem_closedBall, dist_eq_norm]
    exact hx'.trans (hGM _)
  -- (e) pointwise, off the `ω`-null set `{α = 0}`
  have hpt : ∀ u : sphere (0 : E d) 1, 0 < alphaE (claimantDirs C c) (u : E d) →
      chi d (hDepth C c) (alphaE (claimantDirs C c) (u : E d)) ≤ F u ^ d - T d * G u ^ d := by
    intro u hβ
    by_cases hu : u ∈ nearDirs C c
    · have hu' : u ∉ (nearDirs C c)ᶜ := fun h => h hu
      rw [hF_def, hG_def, Set.indicator_of_notMem hu', Set.indicator_of_notMem hu',
        chi_eq_zero_of_mem_nearDirs hC hc hu, zero_pow (by omega : d ≠ 0)]
      simp
    · have hu' : u ∈ (nearDirs C c)ᶜ := hu
      rw [hF_def, hG_def, Set.indicator_of_mem hu', Set.indicator_of_mem hu', Pi.one_apply,
        one_pow, mul_one]
      exact aux_nf_chi_le_farFloor_pow_sub_of_pos hd1 C c u hβ
  have hae : ∀ᵐ u : sphere (0 : E d) 1 ∂(omega d),
      chi d (hDepth C c) (alphaE (claimantDirs C c) (u : E d)) ≤ F u ^ d - T d * G u ^ d := by
    refine measure_mono_null (fun u hu => ?_) (aux_nf_omega_alphaE_zero_null hd C c)
    simp only [mem_ofPred_eq] at hu ⊢
    by_contra hne
    exact hu (hpt u (lt_of_le_of_ne (alphaE_nonneg _ _) (Ne.symm hne)))
  have hFi : Integrable (fun u => F u ^ d) (omega d) :=
    Integrable.of_bound (hFm.pow_const d).aestronglyMeasurable (Real.sqrt 2 ^ d)
      (Filter.Eventually.of_forall fun u => by
        rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hF0 u) d)]
        exact pow_le_pow_left₀ (hF0 u) (hFM u) d)
  have hGi : Integrable (fun u => G u ^ d) (omega d) :=
    Integrable.of_bound (hGm.pow_const d).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun u => by
        rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hG0 u) d)]
        exact pow_le_one₀ (hG0 u) (hGM u))
  have hint : ∫ u, chi d (hDepth C c) (alphaE (claimantDirs C c) (u : E d)) ∂(omega d) ≤
      ∫ u, (F u ^ d - T d * G u ^ d) ∂(omega d) :=
    integral_mono_ae (aux_nf_integrable_chi (hDepth C c) (claimantDirs C c))
      (hFi.sub (hGi.const_mul (T d))) hae
  rw [integral_sub hFi (hGi.const_mul (T d)), integral_const_mul] at hint
  -- (f) assemble
  have h1 := mul_le_mul_of_nonneg_left hint hκ.le
  have h2 := mul_le_mul_of_nonneg_left hd_B hT.le
  rw [hnear]
  nlinarith [hVD, hVB, hDsplit, hBsplit, hstarF, hstarG, hc_D]

end NearFar

end Sausage
