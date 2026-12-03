module

public import SausageLean.Csikos.MovingCap
public import SausageLean.Csikos.LineFluxHemi

@[expose] public section

/-!
# The line-jump flux identity (second half of the master lemma for Csikós's wall formula)

The moving-cap derivative (`hasDerivAt_measureReal_capCombo_inter_cap`) is
`(sin^{d−2}x / Z_d) · sectionFlux a (capCombo y r Λ) x v`, a flux of the constant field `v`
through the unit sphere of `a^⊥`, restricted by a Boolean combination of half-spaces (in `a`'s
chart each other cap is a half-space). This file evaluates that flux as a sum over the facets
`{⟨·, ν_m⟩ = c_m} ∩ B` of the hyperplane arrangement in the unit ball of `a^⊥`, each weighted by
`⟨v, ν_m⟩` and by the jump of `Λ` across it. It is the divergence theorem for a constant field on
the cells of the arrangement (Csikós 2001, formula (4), proved there by the divergence theorem),
proved here by the fundamental theorem of calculus on lines in the manner of H. Kneser's proof of
the Schläfli formula (as reproduced by Suárez-Peiró 2000, §1.3): the hemisphere law turns the flux
into an integral of chord differences along `b = v/‖v‖`; on each chord the difference is the sum
of the jumps at the crossings with the hyperplanes; and the crossing points over `b^⊥` are the
facets seen through the projection Jacobian `|⟨b, ν_m⟩|`. No surface measure on a curved set, no
divergence theorem and no Dirichlet–Voronoi cell is used.

## The fixed statements

1. `telescope_singleSwitch` (with `SingleSwitch`, `switchJump`): for a Boolean path whose
   coordinates switch at most once, at distinct times, none at the endpoints, `Λ(v w) − Λ(v u)`
   is the sum of the jumps at the switches in `(u, w)`. Consumed by 2.
2. `sub_eq_sum_facetJump` (with `halfVec`, `facetJump`, `sgnR`): along the chord
   `y ± √(1 − ‖y‖²) b`, `y ⊥ b`, the difference of `Λ(halfVec ν c ·)` is
   `Σ_m sgn⟨b, ν_m⟩ · 1_B · facetJump` at the crossing point `hypGraph b ν_m c_m y`, when the
   crossings are distinct and off the sphere. Consumed by 4.
3. `volume_norm_hypGraph_eq_one_null`, `volume_crossing_eq_null` (with `volume_inner_eq_null`):
   the exceptional `y` of 2 form a null set of `b^⊥`, for pairwise distinct hyperplanes.
   Consumed by 4.
4. `integral_halfVec_mul_inner` (**the line-jump flux identity in a space `W`**): for unit
   `ν_m`, pairwise distinct hyperplanes `{⟨·, ν_m⟩ = c_m}`, any real function `Λ` of the
   membership vector and any `v ∈ W`, `∫_{S(W)} Λ(halfVec ν c ξ) ⟨ξ, v⟩ dω(ξ) =
   |S^{n−1}|^{−1} Σ_m ⟨v, ν_m⟩ ∫_{l ∈ ν_m^⊥} 1_B(c_m ν_m + l) facetJump Λ ν c m (c_m ν_m + l) dl`.
   Consumed by 5; `Λ` may be signed (e.g. `Λ|_{i=1} − Λ|_{i=0}`).
5. `sectionFlux_capCombo_eq` (with `facetNormal`, `facetHeight`, `capHalfVec`, `capJump`,
   `FacetsDistinct`): `d ≥ 3`, `0 < x < π`, unit `y_m ≠ ±a`, `r_m ∈ [0, π]`, distinct facets:
   `sectionFlux a (capCombo y r Λ) x v = |S(a^⊥)|^{−1} Σ_m ⟨v, ν_m⟩ ∫_{l ∈ ν_m^⊥ ⊆ a^⊥}
   1_B · capJump(cos x · a + sin x · (c_m ν_m + l)) dl`, `ν_m = facetNormal a y_m` (the unit
   direction of `y_m − ⟨y_m, a⟩ a`), `c_m = facetHeight a x y_m r_m`, with `capJump` the jump of
   `Λ` across `Ĥ_{y_m}`, the other entries being the half-space memberships of the chart point.
   Consumed by `hasDerivAt_measureReal_capCombo_inter_cap_wall` (the one-moving-cap lemma in wall
   form) and by the all-pairs corollary.
6. `facetsDistinct_of_eq_radius`: the hypothesis `FacetsDistinct` of 5 holds for equal radii
   `r_m = x`, `x ≠ π/2`, and pairwise distinct centres (the wall hypothesis (T)). Consumed by the
   corollaries away from `x = π/2`.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace Real ENNReal

noncomputable section

namespace Sausage.Csikos

/-! ### Telescoping a Boolean path whose coordinates switch at most once -/

section Telescope

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The jump of `Λ` at the switch of coordinate `m`, counted when the switch time lies in
`(u, w)`: `Λ(v(t_m) with m := α_m) − Λ(v(t_m) with m := β_m)`. -/
def switchJump (Λ : (ι → Bool) → ℝ) (v : ℝ → ι → Bool) (t : ι → ℝ) (β α : ι → Bool) (u w : ℝ)
    (m : ι) : ℝ :=
  if u < t m ∧ t m < w then
    Λ (Function.update (v (t m)) m (α m)) - Λ (Function.update (v (t m)) m (β m))
  else 0

/-- The hypotheses of the telescoping identity: coordinate `m` of the path `v` equals `β m`
before the time `t m` and `α m` after it, and is constant when `β m = α m`; the switching
coordinates switch at distinct times, none at the endpoints `u`, `w`. -/
structure SingleSwitch (v : ℝ → ι → Bool) (t : ι → ℝ) (β α : ι → Bool) (u w : ℝ) : Prop where
  before : ∀ m τ, τ < t m → v τ m = β m
  after : ∀ m τ, t m < τ → v τ m = α m
  const : ∀ m, β m = α m → ∀ τ, v τ m = β m
  ne_left : ∀ m, β m ≠ α m → t m ≠ u
  ne_right : ∀ m, β m ≠ α m → t m ≠ w
  distinct : ∀ m m', m ≠ m' → β m ≠ α m → β m' ≠ α m' → t m ≠ t m'

private lemma aux_tel_none {Λ : (ι → Bool) → ℝ} {v : ℝ → ι → Bool} {t : ι → ℝ}
    {β α : ι → Bool} {u w : ℝ} (huw : u < w) (h : SingleSwitch v t β α u w)
    (hS : ¬ ∃ m, β m ≠ α m ∧ u < t m ∧ t m < w) :
    Λ (v w) - Λ (v u) = ∑ m, switchJump Λ v t β α u w m := by
  push Not at hS
  have hvw : v w = v u := by
    funext m
    by_cases hm : β m = α m
    · rw [h.const m hm, h.const m hm]
    · rcases lt_or_gt_of_ne (h.ne_left m hm) with h1 | h1
      · rw [h.after m w (h1.trans huw), h.after m u h1]
      · have h2 : w < t m := by
          rcases lt_or_gt_of_ne (h.ne_right m hm) with h2 | h2
          · exact absurd h2 (not_lt.2 (hS m hm h1))
          · exact h2
        rw [h.before m w h2, h.before m u h1]
  rw [hvw, sub_self]
  symm
  refine Finset.sum_eq_zero fun m _ => ?_
  unfold switchJump
  split_ifs with h1
  · by_cases hm : β m = α m
    · rw [hm, sub_self]
    · exact absurd h1.2 (not_lt.2 (hS m hm h1.1))
  · rfl

/-- **Telescoping identity for single-switch Boolean paths.** If every coordinate of the path
`v : ℝ → (ι → Bool)` switches at most once (from `β m` to `α m` at time `t m`), at distinct
times, none at the endpoints, then `Λ(v w) − Λ(v u)` is the sum of the jumps of `Λ` at the
switches inside `(u, w)`, each evaluated with the other coordinates at the switch time. -/
theorem telescope_singleSwitch (Λ : (ι → Bool) → ℝ) {v : ℝ → ι → Bool} {t : ι → ℝ}
    {β α : ι → Bool} {u w : ℝ} (huw : u < w) (h : SingleSwitch v t β α u w) :
    Λ (v w) - Λ (v u) = ∑ m, switchJump Λ v t β α u w m := by
  -- induction on the number of switching coordinates
  suffices key : ∀ N : ℕ, ∀ (v : ℝ → ι → Bool) (α : ι → Bool),
      (Finset.univ.filter fun m => β m ≠ α m).card ≤ N → SingleSwitch v t β α u w →
      Λ (v w) - Λ (v u) = ∑ m, switchJump Λ v t β α u w m from key _ v α le_rfl h
  intro N
  induction N with
  | zero =>
    intro v α hN h
    refine aux_tel_none huw h fun ⟨m, hm, _⟩ => ?_
    have : m ∈ Finset.univ.filter fun m => β m ≠ α m := by simp [hm]
    have := Finset.card_pos.2 ⟨m, this⟩
    omega
  | succ N ih =>
    intro v α hN h
    by_cases hS : ∃ m, β m ≠ α m ∧ u < t m ∧ t m < w
    swap
    · exact aux_tel_none huw h hS
    -- the last switch inside `(u, w)`
    set S := Finset.univ.filter fun m => β m ≠ α m ∧ u < t m ∧ t m < w with hSdef
    have hSne : S.Nonempty := by
      obtain ⟨m, hm⟩ := hS
      exact ⟨m, by simp [hSdef, hm]⟩
    obtain ⟨m₀, hm₀S, hmax⟩ := S.exists_max_image t hSne
    simp only [hSdef, Finset.mem_filter, Finset.mem_univ, true_and] at hm₀S hmax
    obtain ⟨hm₀, hu₀, hw₀⟩ := hm₀S
    -- freeze coordinate `m₀` at its initial value
    set v' : ℝ → ι → Bool := fun τ => Function.update (v τ) m₀ (β m₀) with hv'
    set α' : ι → Bool := Function.update α m₀ (β m₀) with hα'
    have hα'ne : ∀ m, β m ≠ α' m → m ≠ m₀ ∧ β m ≠ α m := by
      intro m hm
      by_cases hmm : m = m₀
      · subst hmm; simp [hα'] at hm
      · exact ⟨hmm, by rwa [hα', Function.update_of_ne hmm] at hm⟩
    have h' : SingleSwitch v' t β α' u w := by
      refine ⟨fun m τ hτ => ?_, fun m τ hτ => ?_, fun m hm τ => ?_, fun m hm => ?_,
        fun m hm => ?_, fun m m' hmm' hm hm' => ?_⟩
      · by_cases hmm : m = m₀
        · subst hmm; simp [hv']
        · simp only [hv', Function.update_of_ne hmm]; exact h.before m τ hτ
      · by_cases hmm : m = m₀
        · subst hmm; simp [hv', hα']
        · simp only [hv', hα', Function.update_of_ne hmm]; exact h.after m τ hτ
      · by_cases hmm : m = m₀
        · subst hmm; simp [hv']
        · simp only [hv', Function.update_of_ne hmm]
          rw [hα', Function.update_of_ne hmm] at hm
          exact h.const m hm τ
      · exact h.ne_left m (hα'ne m hm).2
      · exact h.ne_right m (hα'ne m hm).2
      · exact h.distinct m m' hmm' (hα'ne m hm).2 (hα'ne m' hm').2
    have hcard : (Finset.univ.filter fun m => β m ≠ α' m).card ≤ N := by
      have hsub : (Finset.univ.filter fun m => β m ≠ α' m) ⊆
          (Finset.univ.filter fun m => β m ≠ α m).erase m₀ := by
        intro m hm
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hα'ne m hm
      have hmem : m₀ ∈ Finset.univ.filter fun m => β m ≠ α m := by simp [hm₀]
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hmem] at this
      omega
    have hIH := ih v' α' hcard h'
    -- the endpoints
    have hu' : v' u = v u := by
      rw [hv']
      simp only
      rw [← h.before m₀ u hu₀, Function.update_eq_self]
    have hw_eq : v w = Function.update (v (t m₀)) m₀ (α m₀) := by
      funext m
      by_cases hmm : m = m₀
      · subst hmm; rw [Function.update_self, h.after m w hw₀]
      · rw [Function.update_of_ne hmm]
        by_cases hm : β m = α m
        · rw [h.const m hm, h.const m hm]
        · have hne := h.distinct m m₀ hmm hm hm₀
          rcases lt_or_gt_of_ne hne with h1 | h1
          · rw [h.after m w (h1.trans hw₀), h.after m (t m₀) h1]
          · have h2 : w < t m := by
              rcases lt_or_gt_of_ne (h.ne_right m hm) with h2 | h2
              · exact absurd (hmax m ⟨hm, hu₀.trans h1, h2⟩) (not_le.2 h1)
              · exact h2
            rw [h.before m w h2, h.before m (t m₀) h1]
    have hw' : v' w = Function.update (v (t m₀)) m₀ (β m₀) := by
      rw [hv']
      simp only
      rw [hw_eq, Function.update_idem]
    -- the jumps of `v'` are those of `v`, except at `m₀`
    have hjump : ∀ m, switchJump Λ v t β α u w m =
        (if m = m₀ then switchJump Λ v t β α u w m₀ else 0) + switchJump Λ v' t β α' u w m := by
      intro m
      by_cases hmm : m = m₀
      · subst hmm
        simp only [ite_true, switchJump, hα', Function.update_self, sub_self, ite_self, add_zero]
      · rw [ite_eq_right hmm, zero_add]
        unfold switchJump
        split_ifs with hin
        · by_cases hm : β m = α m
          · simp only [hα', Function.update_of_ne hmm, hm, sub_self]
          · have hlt : t m < t m₀ :=
              lt_of_le_of_ne (hmax m ⟨hm, hin⟩) (h.distinct m m₀ hmm hm hm₀)
            have hv0 : v (t m) m₀ = β m₀ := h.before m₀ (t m) hlt
            simp only [hv', hα', Function.update_of_ne hmm]
            rw [← hv0, Function.update_eq_self]
        · rfl
    rw [Finset.sum_congr rfl fun m _ => hjump m, Finset.sum_add_distrib, Finset.sum_ite_eq',
      ite_eq_left (Finset.mem_univ _), ← hIH, hu', hw']
    simp only [switchJump, ite_eq_left (show u < t m₀ ∧ t m₀ < w from ⟨hu₀, hw₀⟩)]
    rw [← hw_eq]
    ring

/-- A function of the membership vector is bounded by the sum of its absolute values. -/
theorem abs_le_sum_abs (Λ : (ι → Bool) → ℝ) (X : ι → Bool) : |Λ X| ≤ ∑ Y, |Λ Y| :=
  Finset.single_le_sum (f := fun Y => |Λ Y|) (fun _ _ => abs_nonneg _) (Finset.mem_univ X)

end Telescope

/-! ### Boolean combinations of half-spaces along lines -/

section Halfspaces

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The membership vector of `ξ` in the closed half-spaces `{ξ : c_m ≤ ⟪ξ, ν_m⟫}`. -/
def halfVec (ν : ι → W) (c : ι → ℝ) (ξ : W) : ι → Bool := fun m => decide (c m ≤ ⟪ξ, ν m⟫)

/-- The jump of `Λ` across the hyperplane `m` at the point `p`:
`Λ(… , m ↦ in, …) − Λ(… , m ↦ out, …)`, the other entries evaluated at `p`. -/
def facetJump (Λ : (ι → Bool) → ℝ) (ν : ι → W) (c : ι → ℝ) (m : ι) (p : W) : ℝ :=
  Λ (Function.update (halfVec ν c p) m true) - Λ (Function.update (halfVec ν c p) m false)

/-- The sign of a real number, as a real number. -/
def sgnR (β : ℝ) : ℝ := if 0 < β then 1 else if β < 0 then -1 else 0

theorem sgnR_mul_abs (β : ℝ) : sgnR β * |β| = β := by
  unfold sgnR
  split_ifs with h1 h2
  · rw [abs_of_pos h1, one_mul]
  · rw [abs_of_neg h2]; ring
  · have : β = 0 := le_antisymm (not_lt.1 h1) (not_lt.1 h2)
    rw [this]; simp

omit [FiniteDimensional ℝ W] [Fintype ι] [DecidableEq ι] in
theorem measurable_halfVec (ν : ι → W)
    (c : ι → ℝ) : Measurable (halfVec ν c) := by
  refine measurable_pi_iff.2 fun m => measurable_to_bool ?_
  have : (fun ξ => halfVec ν c ξ m) ⁻¹' {true} = {ξ | c m ≤ ⟪ξ, ν m⟫} := by
    ext ξ; simp [halfVec]
  rw [this]
  exact measurableSet_le measurable_const (continuous_id.inner continuous_const).measurable

omit [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] in
/-- **The jump identity on one line.** Along `τ ↦ y + τ b` (`b` unit, `y ⊥ b`, `‖y‖ < 1`) the
membership in the half-space `m` switches only where the line meets the hyperplane
`{⟪·, ν_m⟫ = c_m}`, at `hypGraph b ν_m c_m y`. If the crossing points of different hyperplanes
are distinct and none lies on the unit sphere, then the difference of `Λ` between the two ends
`y ± √(1 − ‖y‖²) b` of the chord is the sum, over the crossings inside the unit ball, of the jumps
of `Λ`, each with the sign of `⟪b, ν_m⟫`. -/
theorem sub_eq_sum_facetJump {b : W} (hb : ‖b‖ = 1) (ν : ι → W) (c : ι → ℝ)
    (Λ : (ι → Bool) → ℝ) {y : W} (hyb : ⟪y, b⟫ = 0) (hy : ‖y‖ < 1)
    (hdist : ∀ m m', m ≠ m' → ⟪b, ν m⟫ ≠ 0 → ⟪b, ν m'⟫ ≠ 0 →
      (c m - ⟪y, ν m⟫) / ⟪b, ν m⟫ ≠ (c m' - ⟪y, ν m'⟫) / ⟪b, ν m'⟫)
    (hsph : ∀ m, ⟪b, ν m⟫ ≠ 0 → ‖hypGraph b (ν m) (c m) y‖ ≠ 1) :
    Λ (halfVec ν c (y + √(1 - ‖y‖ ^ 2) • b)) - Λ (halfVec ν c (y - √(1 - ‖y‖ ^ 2) • b)) =
      ∑ m, sgnR ⟪b, ν m⟫ *
        (ball (0 : W) 1).indicator (facetJump Λ ν c m) (hypGraph b (ν m) (c m) y) := by
  set σ := √(1 - ‖y‖ ^ 2) with hσ
  have hσ0 : 0 < σ := Real.sqrt_pos.2 (by nlinarith [norm_nonneg y])
  have hσsq : σ ^ 2 = 1 - ‖y‖ ^ 2 := Real.sq_sqrt (by nlinarith [norm_nonneg y])
  have hbb : ⟪b, b⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hb, one_pow]
  have hby : ⟪b, y⟫ = 0 := by rw [real_inner_comm]; exact hyb
  -- `‖y + τ b‖² = ‖y‖² + τ²`
  have hnorm : ∀ τ : ℝ, ‖y + τ • b‖ ^ 2 = ‖y‖ ^ 2 + τ ^ 2 := by
    intro τ
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hyb,
      hby, hbb]
    ring
  set t : ι → ℝ := fun m => (c m - ⟪y, ν m⟫) / ⟪b, ν m⟫ with ht
  set v : ℝ → ι → Bool := fun τ => halfVec ν c (y + τ • b) with hv
  set β : ι → Bool := fun m => if ⟪b, ν m⟫ = 0 then decide (c m ≤ ⟪y, ν m⟫)
    else decide (⟪b, ν m⟫ < 0) with hβ
  set α : ι → Bool := fun m => if ⟪b, ν m⟫ = 0 then decide (c m ≤ ⟪y, ν m⟫)
    else decide (0 < ⟪b, ν m⟫) with hα
  have hinner : ∀ m τ, ⟪y + τ • b, ν m⟫ = ⟪y, ν m⟫ + τ * ⟪b, ν m⟫ := by
    intro m τ; rw [inner_add_left, real_inner_smul_left]
  have hswitch : ∀ m, β m ≠ α m ↔ ⟪b, ν m⟫ ≠ 0 := by
    intro m
    simp only [hβ, hα]
    by_cases h0 : ⟪b, ν m⟫ = 0
    · simp [h0]
    · rw [ite_eq_right h0, ite_eq_right h0]
      rcases lt_or_gt_of_ne h0 with h | h
      · simp [h, lt_asymm h, h0]
      · simp [h, lt_asymm h, h0]
  have hgraph : ∀ m, hypGraph b (ν m) (c m) y = y + t m • b := fun m => rfl
  have hend : ∀ m, ⟪b, ν m⟫ ≠ 0 → t m ≠ σ ∧ t m ≠ -σ := by
    intro m hm
    have h1 := hsph m hm
    rw [hgraph] at h1
    constructor
    · intro h; apply h1
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, hnorm, h, hσsq]; ring
    · intro h; apply h1
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, hnorm, h, neg_sq, hσsq]; ring
  have hss : SingleSwitch v t β α (-σ) σ := by
    refine ⟨fun m τ hτ => ?_, fun m τ hτ => ?_, fun m hm τ => ?_, fun m hm => ?_,
      fun m hm => ?_, fun m m' hmm' hm hm' => ?_⟩
    · simp only [hv, hβ, halfVec, hinner]
      by_cases h0 : ⟪b, ν m⟫ = 0
      · simp [h0]
      · rw [ite_eq_right h0]
        rcases lt_or_gt_of_ne h0 with h | h
        · have : (c m - ⟪y, ν m⟫) < τ * ⟪b, ν m⟫ := (lt_div_iff_of_neg h).1 hτ
          simp [h, show c m ≤ ⟪y, ν m⟫ + τ * ⟪b, ν m⟫ by linarith]
        · have : τ * ⟪b, ν m⟫ < (c m - ⟪y, ν m⟫) := (lt_div_iff₀ h).1 hτ
          simp [lt_asymm h, show ¬ c m ≤ ⟪y, ν m⟫ + τ * ⟪b, ν m⟫ by linarith]
    · simp only [hv, hα, halfVec, hinner]
      by_cases h0 : ⟪b, ν m⟫ = 0
      · simp [h0]
      · rw [ite_eq_right h0]
        rcases lt_or_gt_of_ne h0 with h | h
        · have : τ * ⟪b, ν m⟫ < (c m - ⟪y, ν m⟫) := (div_lt_iff_of_neg h).1 hτ
          simp [lt_asymm h, show ¬ c m ≤ ⟪y, ν m⟫ + τ * ⟪b, ν m⟫ by linarith]
        · have : (c m - ⟪y, ν m⟫) < τ * ⟪b, ν m⟫ := (div_lt_iff₀ h).1 hτ
          simp [h, show c m ≤ ⟪y, ν m⟫ + τ * ⟪b, ν m⟫ by linarith]
    · have h0 : ⟪b, ν m⟫ = 0 := by
        by_contra h0; exact (hswitch m).2 h0 hm
      simp only [hv, hβ, halfVec, hinner, h0, mul_zero, add_zero, ite_true]
    · exact (hend m ((hswitch m).1 hm)).2
    · exact (hend m ((hswitch m).1 hm)).1
    · exact hdist m m' hmm' ((hswitch m).1 hm) ((hswitch m').1 hm')
  have htel := telescope_singleSwitch Λ (by linarith) hss
  have hv1 : v σ = halfVec ν c (y + σ • b) := rfl
  have hv2 : v (-σ) = halfVec ν c (y - σ • b) := by
    simp only [hv, neg_smul, ← sub_eq_add_neg]
  rw [← hv1, ← hv2, htel]
  refine Finset.sum_congr rfl fun m _ => ?_
  -- each switch term
  have hin : (-σ < t m ∧ t m < σ) ↔ hypGraph b (ν m) (c m) y ∈ ball (0 : W) 1 := by
    rw [mem_ball_zero_iff, hgraph, ← abs_lt, ← sq_lt_one_iff₀ (norm_nonneg _), hnorm]
    constructor
    · intro h
      have := sq_lt_sq' (abs_lt.1 h).1 (abs_lt.1 h).2
      nlinarith
    · intro h
      exact abs_lt_of_sq_lt_sq (by nlinarith) hσ0.le
  have hvt : v (t m) = halfVec ν c (hypGraph b (ν m) (c m) y) := rfl
  unfold switchJump
  rw [hvt]
  by_cases h0 : ⟪b, ν m⟫ = 0
  · have hab : α m = β m := by simp only [hα, hβ, h0, ite_true]
    rw [hab, sub_self, ite_self, h0]
    simp [sgnR]
  · by_cases hmem : hypGraph b (ν m) (c m) y ∈ ball (0 : W) 1
    · rw [ite_eq_left (hin.2 hmem), indicator_of_mem hmem]
      unfold facetJump sgnR
      rcases lt_or_gt_of_ne h0 with h | h
      · simp only [hα, hβ, ite_eq_right h0, h, lt_asymm h, decide_true, decide_false,
          ite_false, ite_true]
        ring
      · simp only [hα, hβ, ite_eq_right h0, h, lt_asymm h, decide_true, decide_false,
          ite_false, ite_true]
        ring
    · rw [ite_eq_right (fun h => hmem (hin.1 h)), indicator_of_notMem hmem, mul_zero]

/-! ### The exceptional sets are null -/

omit [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] [Fintype ι] [DecidableEq ι] in
/-- An affine hyperplane `{⟪·, u⟫ = e}`, `u ≠ 0`, is Lebesgue-null. -/
theorem volume_inner_eq_null {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    [FiniteDimensional ℝ K] [MeasurableSpace K] [BorelSpace K] {u : K} (hu : u ≠ 0) (e : ℝ) :
    volume {z : K | ⟪z, u⟫ = e} = 0 := by
  let s : AffineSubspace ℝ K :=
    { carrier := {z | ⟪z, u⟫ = e}
      smul_vsub_vadd_mem' := fun r p1 p2 p3 h1 h2 h3 => by
        simp only [Set.mem_ofPred_eq, vsub_eq_sub, vadd_eq_add] at h1 h2 h3 ⊢
        rw [inner_add_left, real_inner_smul_left, inner_sub_left, h1, h2, h3]
        ring }
  have hs : s ≠ ⊤ := by
    intro h
    have huu : ⟪u, u⟫ ≠ 0 := by
      rw [real_inner_self_eq_norm_sq]
      exact pow_ne_zero 2 (norm_ne_zero_iff.2 hu)
    have hmem : ((e + 1) / ⟪u, u⟫) • u ∈ s := h ▸ AffineSubspace.mem_top ℝ K _
    change ⟪((e + 1) / ⟪u, u⟫) • u, u⟫ = e at hmem
    rw [real_inner_smul_left, div_mul_cancel₀ _ huu] at hmem
    linarith
  exact Measure.addHaar_affineSubspace volume s hs

omit [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] [Fintype ι] [DecidableEq ι] in
/-- `‖hypGraph b ν c z‖² = ‖z‖² + t²` for `z ⊥ b`: the graph point lies above `z` along `b`. -/
theorem norm_le_norm_hypGraph {b : W} (hb : ‖b‖ = 1) (ν : W) (c : ℝ) {z : W} (hz : ⟪z, b⟫ = 0) :
    ‖z‖ ≤ ‖hypGraph b ν c z‖ := by
  have hbb : ⟪b, b⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hb, one_pow]
  have hbz : ⟪b, z⟫ = 0 := by rw [real_inner_comm]; exact hz
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  unfold hypGraph
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hz,
    hbz, hbb]
  nlinarith [sq_nonneg ((c - ⟪z, ν⟫) / ⟪b, ν⟫)]

omit [Fintype ι] [DecidableEq ι] in
/-- The points of `b^⊥` whose graph point on `{⟪·, ν⟫ = c}` lies on the unit sphere form a null
set (`⟪b, ν⟫ ≠ 0`): by the projection Jacobian it is a sphere of the hyperplane. -/
theorem volume_norm_hypGraph_eq_one_null (hn : 2 ≤ Module.finrank ℝ W) {b ν : W}
    (hb : ‖b‖ = 1) (hν : ‖ν‖ = 1) (hβ : ⟪b, ν⟫ ≠ 0) (c : ℝ) :
    volume {z : (ℝ ∙ b)ᗮ | ‖hypGraph b ν c (z : W)‖ = 1} = 0 := by
  have hνν : ⟪ν, ν⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hν, one_pow]
  have hmeas : Measurable fun z : (ℝ ∙ b)ᗮ => hypGraph b ν c (z : W) :=
    ((continuous_hypGraph b ν c).comp continuous_subtype_val).measurable
  have hset : {z : (ℝ ∙ b)ᗮ | ‖hypGraph b ν c (z : W)‖ = 1} =
      (fun z : (ℝ ∙ b)ᗮ => hypGraph b ν c (z : W)) ⁻¹' sphere (0 : W) 1 := by
    ext z; simp
  have hL : Module.finrank ℝ (ℝ ∙ ν)ᗮ = Module.finrank ℝ W - 1 := by
    have h := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ ν)
    rw [finrank_span_singleton (unit_ne_zero hν)] at h
    omega
  have : Nontrivial (ℝ ∙ ν)ᗮ := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  rw [hset, ← Measure.map_apply hmeas isClosed_sphere.measurableSet, map_hypGraph_volume hb hν hβ c,
    Measure.smul_apply, Measure.map_apply (by fun_prop) isClosed_sphere.measurableSet, smul_eq_mul]
  refine mul_eq_zero_of_right _ (measure_mono_null (fun l hl => ?_)
    (Measure.addHaar_sphere volume (0 : (ℝ ∙ ν)ᗮ) √(1 - c ^ 2)))
  simp only [mem_preimage, mem_sphere_zero_iff_norm] at hl ⊢
  have hl0 : ⟪(l : W), ν⟫ = 0 := (Submodule.mem_orthogonal_singleton_iff_inner_left).1 l.2
  have hsq : ‖c • ν + (l : W)‖ ^ 2 = c ^ 2 + ‖l‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq (l : (ℝ ∙ ν)ᗮ),
      Submodule.coe_inner]
    have hνl : ⟪ν, (l : W)⟫ = 0 := by rw [real_inner_comm]; exact hl0
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hνν,
      hl0, hνl]
    ring
  rw [hl, one_pow] at hsq
  rw [← Real.sqrt_sq (norm_nonneg (l : (ℝ ∙ ν)ᗮ))]
  congr 1
  linarith

omit [Fintype ι] [DecidableEq ι] in
/-- The points of `b^⊥` above which the line along `b` crosses two distinct hyperplanes
`{⟪·, ν⟫ = c}`, `{⟪·, ν'⟫ = c'}` (neither parallel to `b`) at the same time form a null set. -/
theorem volume_crossing_eq_null {b ν ν' : W} (hν : ‖ν‖ = 1) (hν' : ‖ν'‖ = 1)
    (hβ : ⟪b, ν⟫ ≠ 0) (hβ' : ⟪b, ν'⟫ ≠ 0) {c c' : ℝ}
    (hne : ¬ (ν = ν' ∧ c = c') ∧ ¬ (ν = -ν' ∧ c = -c')) :
    volume {z : (ℝ ∙ b)ᗮ | (c - ⟪(z : W), ν⟫) / ⟪b, ν⟫ = (c' - ⟪(z : W), ν'⟫) / ⟪b, ν'⟫} = 0 := by
  set β := ⟪b, ν⟫
  set β' := ⟪b, ν'⟫
  set uW : W := β • ν' - β' • ν with huW
  set e : ℝ := c' * β - c * β' with he
  have hset : {z : (ℝ ∙ b)ᗮ | (c - ⟪(z : W), ν⟫) / β = (c' - ⟪(z : W), ν'⟫) / β'} =
      {z : (ℝ ∙ b)ᗮ | ⟪(z : W), uW⟫ = e} := by
    ext z
    simp only [mem_ofPred_eq, div_eq_div_iff hβ hβ', huW, he, inner_sub_right,
      real_inner_smul_right]
    constructor <;> intro h <;> linarith
  rw [hset]
  have huWb : ⟪uW, b⟫ = 0 := by
    simp only [huW, inner_sub_left, real_inner_smul_left, real_inner_comm b ν', real_inner_comm b ν]
    ring
  by_cases hu0 : uW = 0
  · -- equal normals up to sign: the hyperplanes would coincide unless the set is empty
    have he0 : e ≠ 0 := by
      intro he0
      have hsm : β • ν' = β' • ν := sub_eq_zero.1 hu0
      have habs : |β| = |β'| := by
        have := congrArg norm hsm
        rwa [norm_smul, norm_smul, hν, hν', mul_one, mul_one, Real.norm_eq_abs,
          Real.norm_eq_abs] at this
      have hce : c' * β = c * β' := sub_eq_zero.1 he0
      rcases abs_eq_abs.1 habs with h | h
      · rw [← h] at hsm hce
        have h1 : ν' = ν := smul_right_injective W hβ hsm
        have h2 : c' = c := mul_right_cancel₀ hβ hce
        exact hne.1 ⟨h1.symm, h2.symm⟩
      · have hβ'eq : β' = -β := by linarith
        rw [hβ'eq, neg_smul, ← smul_neg] at hsm
        rw [hβ'eq] at hce
        have h1 : ν' = -ν := smul_right_injective W hβ hsm
        have h2 : c' = -c := mul_right_cancel₀ hβ (by linarith)
        exact hne.2 ⟨by rw [h1, neg_neg], by rw [h2, neg_neg]⟩
    have : {z : (ℝ ∙ b)ᗮ | ⟪(z : W), uW⟫ = e} = ∅ := by
      ext z
      simp only [hu0, inner_zero_right, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact fun h => he0 h.symm
    rw [this, measure_empty]
  · have hmem : uW ∈ (ℝ ∙ b)ᗮ := Submodule.mem_orthogonal_singleton_iff_inner_left.2 huWb
    set u : (ℝ ∙ b)ᗮ := ⟨uW, hmem⟩
    have hu : u ≠ 0 := fun h => hu0 (congrArg Subtype.val h)
    have : {z : (ℝ ∙ b)ᗮ | ⟪(z : W), uW⟫ = e} = {z : (ℝ ∙ b)ᗮ | ⟪z, u⟫ = e} := by
      ext z; simp [u, Submodule.coe_inner]
    rw [this]
    exact volume_inner_eq_null hu e

/-! ### The line-jump flux identity -/

omit [Fintype ι] [DecidableEq ι] in
/-- A bounded measurable function vanishing off the unit ball is integrable. -/
theorem integrable_of_bound_of_ball {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    [FiniteDimensional ℝ K] [MeasurableSpace K] [BorelSpace K] {f : K → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ z, |f z| ≤ C) (hs : ∀ z, f z ≠ 0 → z ∈ ball (0 : K) 1) : Integrable f := by
  have hfe : f = (ball (0 : K) 1).indicator f := by
    funext z
    by_cases hz : z ∈ ball (0 : K) 1
    · rw [indicator_of_mem hz]
    · rw [indicator_of_notMem hz]
      by_contra h
      exact hz (hs z h)
  rw [hfe, integrable_indicator_iff measurableSet_ball]
  exact Measure.integrableOn_of_bounded measure_ball_lt_top.ne hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hC z)

omit [FiniteDimensional ℝ W] [Fintype ι] in
theorem measurable_facetJump [Finite ι] (Λ : (ι → Bool) → ℝ)
    (ν : ι → W) (c : ι → ℝ) (m : ι) : Measurable (facetJump Λ ν c m) :=
  ((measurable_of_countable fun X => Λ (Function.update X m true)).comp
    (measurable_halfVec ν c)).sub
    ((measurable_of_countable fun X => Λ (Function.update X m false)).comp
      (measurable_halfVec ν c))

/-- **The line-jump flux identity** (the second half of the master lemma, in a space `W` of
dimension `n ≥ 2`). Let `Λ` be any real function of the membership vector of a point in the
closed half-spaces `{c_m ≤ ⟪·, ν_m⟫}` (`ν_m` unit, the hyperplanes `{⟪·, ν_m⟫ = c_m}` pairwise
distinct). Then for every `v ∈ W`,
`∫_{S(W)} Λ(ξ) ⟪ξ, v⟫ dω(ξ)
  = |S^{n−1}|^{−1} Σ_m ⟪v, ν_m⟫ ∫_{facet_m} (Λ|_{m = in} − Λ|_{m = out}) dV`,
where `facet_m = {⟪·, ν_m⟫ = c_m} ∩ B` is parametrised by Lebesgue measure on `ν_m^⊥`,
`l ↦ c_m ν_m + l`, and the other entries of `Λ` are evaluated at the facet point.

Proof: the hemisphere law along the unit vector `b = v/‖v‖` turns the flux into an integral over
the unit ball of `b^⊥` of the difference of `Λ` between the ends of the chord along `b`; on each
chord this difference is the sum of the jumps of `Λ` at its crossings with the hyperplanes
(`sub_eq_sum_facetJump`), for all `z` off a null set (`volume_crossing_eq_null`,
`volume_norm_hypGraph_eq_one_null`); and the crossing points of hyperplane `m` above `b^⊥` are
its facet seen through the projection Jacobian `|⟪b, ν_m⟫|` (`integral_hypGraph`). This is the
divergence theorem for the constant field `v` on the cells of the hyperplane arrangement in the
unit ball, proved by the fundamental theorem of calculus on lines. -/
theorem integral_halfVec_mul_inner (hn : 2 ≤ Module.finrank ℝ W) (ν : ι → W)
    (hν : ∀ m, ‖ν m‖ = 1) (c : ι → ℝ)
    (hdist : ∀ m m', m ≠ m' → ¬ (ν m = ν m' ∧ c m = c m') ∧ ¬ (ν m = -ν m' ∧ c m = -c m'))
    (Λ : (ι → Bool) → ℝ) (v : W) :
    ∫ ξ, Λ (halfVec ν c (ξ : W)) * ⟪(ξ : W), v⟫ ∂(omegaOf W) =
      (sphereAreaDim (Module.finrank ℝ W))⁻¹ * ∑ m, ⟪v, ν m⟫ *
        ∫ l : (ℝ ∙ ν m)ᗮ, (ball (0 : W) 1).indicator (facetJump Λ ν c m) (c m • ν m + l) := by
  by_cases hv0 : v = 0
  · simp [hv0]
  set b : W := ‖v‖⁻¹ • v with hbdef
  have hv : 0 < ‖v‖ := norm_pos_iff.2 hv0
  have hb : ‖b‖ = 1 := by
    rw [hbdef, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv.ne']
  have hvb : v = ‖v‖ • b := by rw [hbdef, smul_smul, mul_inv_cancel₀ hv.ne', one_smul]
  set M : ℝ := ∑ Y, |Λ Y| with hM
  set g : W → ℝ := fun ξ => Λ (halfVec ν c ξ) with hg
  have hgm : Measurable g := (measurable_of_countable Λ).comp (measurable_halfVec ν c)
  have hgb : ∀ ξ, |g ξ| ≤ M := fun ξ => abs_le_sum_abs Λ _
  -- the flux along `v` is `‖v‖` times the flux along `b`
  have hflux : ∫ ξ, Λ (halfVec ν c (ξ : W)) * ⟪(ξ : W), v⟫ ∂(omegaOf W) =
      ‖v‖ * ∫ ξ, g (ξ : W) * ⟪(ξ : W), b⟫ ∂(omegaOf W) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    simp only [hg, hbdef, real_inner_smul_right]
    field_simp
  rw [hflux, integral_mul_inner_omegaOf_eq hn hb hgm hgb]
  -- the chord differences, a.e. on `b^⊥`
  set F : ι → W → ℝ := fun m => (ball (0 : W) 1).indicator (facetJump Λ ν c m) with hF
  have hgood : ∀ᵐ z : (ℝ ∙ b)ᗮ ∂volume,
      (∀ m, ⟪b, ν m⟫ ≠ 0 → ‖hypGraph b (ν m) (c m) (z : W)‖ ≠ 1) ∧
      (∀ m m', m ≠ m' → ⟪b, ν m⟫ ≠ 0 → ⟪b, ν m'⟫ ≠ 0 →
        (c m - ⟪(z : W), ν m⟫) / ⟪b, ν m⟫ ≠ (c m' - ⟪(z : W), ν m'⟫) / ⟪b, ν m'⟫) := by
    refine Filter.Eventually.and (ae_all_iff.2 fun m => ?_) (ae_all_iff.2 fun m =>
      ae_all_iff.2 fun m' => ?_)
    · by_cases hm : ⟪b, ν m⟫ = 0
      · exact Filter.Eventually.of_forall fun _ h => absurd hm h
      · refine (ae_iff.2 ?_).mono fun z hz _ => hz
        simpa using volume_norm_hypGraph_eq_one_null hn hb (hν m) hm (c m)
    · by_cases hmm : m = m'
      · exact Filter.Eventually.of_forall fun _ h => absurd hmm h
      by_cases hm : ⟪b, ν m⟫ = 0
      · exact Filter.Eventually.of_forall fun _ _ h => absurd hm h
      by_cases hm' : ⟪b, ν m'⟫ = 0
      · exact Filter.Eventually.of_forall fun _ _ _ h => absurd hm' h
      refine (ae_iff.2 ?_).mono fun z hz _ _ _ => hz
      simpa using volume_crossing_eq_null (hν m) (hν m') hm hm' (hdist m m' hmm)
  have hae : (fun z : (ℝ ∙ b)ᗮ => (ball (0 : (ℝ ∙ b)ᗮ) 1).indicator (fun z : (ℝ ∙ b)ᗮ =>
        g ((z : W) + √(1 - ‖z‖ ^ 2) • b) - g ((z : W) - √(1 - ‖z‖ ^ 2) • b)) z) =ᵐ[volume]
      fun z => ∑ m, sgnR ⟪b, ν m⟫ * F m (hypGraph b (ν m) (c m) (z : W)) := by
    filter_upwards [hgood] with z hz
    have hzb : ⟪(z : W), b⟫ = 0 :=
      (Submodule.mem_orthogonal_singleton_iff_inner_left).1 z.2
    by_cases hz1 : z ∈ ball (0 : (ℝ ∙ b)ᗮ) 1
    · rw [indicator_of_mem hz1]
      have hz1' : ‖(z : W)‖ < 1 := by
        rw [mem_ball_zero_iff] at hz1; rwa [Submodule.norm_coe]
      have := sub_eq_sum_facetJump hb ν c Λ hzb hz1' hz.2 hz.1
      simp only [hg, Submodule.norm_coe] at this ⊢
      exact this
    · rw [indicator_of_notMem hz1]
      symm
      refine Finset.sum_eq_zero fun m _ => ?_
      have hn1 : 1 ≤ ‖hypGraph b (ν m) (c m) (z : W)‖ := by
        rw [mem_ball_zero_iff, not_lt] at hz1
        exact hz1.trans (by rw [← Submodule.norm_coe]; exact norm_le_norm_hypGraph hb _ _ hzb)
      simp only [hF]
      rw [indicator_of_notMem (by rw [mem_ball_zero_iff]; linarith), mul_zero]
  -- each crossing family is integrable on `b^⊥`
  have hint : ∀ m, Integrable (fun z : (ℝ ∙ b)ᗮ => F m (hypGraph b (ν m) (c m) (z : W))) := by
    intro m
    refine integrable_of_bound_of_ball (C := 2 * M) ?_ (fun z => ?_) (fun z hz => ?_)
    · exact ((measurable_facetJump Λ ν c m).indicator measurableSet_ball).comp
        ((continuous_hypGraph _ _ _).comp continuous_subtype_val).measurable
    · simp only [hF]
      by_cases hp : hypGraph b (ν m) (c m) (z : W) ∈ ball (0 : W) 1
      · rw [indicator_of_mem hp]
        unfold facetJump
        have h1 := abs_le_sum_abs Λ (Function.update (halfVec ν c
          (hypGraph b (ν m) (c m) (z : W))) m true)
        have h2 := abs_le_sum_abs Λ (Function.update (halfVec ν c
          (hypGraph b (ν m) (c m) (z : W))) m false)
        have := abs_sub (Λ (Function.update (halfVec ν c
          (hypGraph b (ν m) (c m) (z : W))) m true)) (Λ (Function.update (halfVec ν c
          (hypGraph b (ν m) (c m) (z : W))) m false))
        linarith
      · rw [indicator_of_notMem hp, abs_zero]
        exact mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    · have hzb : ⟪(z : W), b⟫ = 0 :=
        (Submodule.mem_orthogonal_singleton_iff_inner_left).1 z.2
      have hp : hypGraph b (ν m) (c m) (z : W) ∈ ball (0 : W) 1 := by
        by_contra hp
        exact hz (by simp only [hF]; rw [indicator_of_notMem hp])
      rw [mem_ball_zero_iff] at hp ⊢
      rw [← Submodule.norm_coe] at *
      exact (norm_le_norm_hypGraph hb _ _ hzb).trans_lt hp
  rw [integral_congr_ae hae, integral_finsetSum _ fun m _ => (hint m).const_mul _]
  simp_rw [integral_const_mul]
  -- the projection Jacobian, crossing by crossing
  have hjac : ∀ m, sgnR ⟪b, ν m⟫ * ∫ z : (ℝ ∙ b)ᗮ, F m (hypGraph b (ν m) (c m) (z : W)) =
      ⟪b, ν m⟫ * ∫ l : (ℝ ∙ ν m)ᗮ, F m (c m • ν m + l) := by
    intro m
    by_cases hm : ⟪b, ν m⟫ = 0
    · simp [hm, sgnR]
    · rw [integral_hypGraph hb (hν m) hm (c m) (F m), ← mul_assoc, sgnR_mul_abs]
  simp_rw [hjac]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hvm : ⟪v, ν m⟫ = ‖v‖ * ⟪b, ν m⟫ := by
    rw [hbdef, real_inner_smul_left]
    field_simp
  rw [hvm]
  simp only [hF]
  ring

end Halfspaces

/-! ### The section term of the moving-cap derivative as a sum over facets -/

section Caps

variable {d : ℕ}

/-- The unit normal, inside `a^⊥`, of the trace of the cap boundary about `y` on the boundary
sphere of the cap about `a`: the unit direction of `y − ⟨y, a⟩ a`. -/
def facetNormal (a y : E d) : (ℝ ∙ a)ᗮ :=
  ‖(ℝ ∙ a)ᗮ.orthogonalProjectionOnto y‖⁻¹ • (ℝ ∙ a)ᗮ.orthogonalProjectionOnto y

/-- The height of that trace inside `a^⊥`: `cos x · a + sin x · ξ ∈ cap(y, r)` iff
`facetHeight a x y r ≤ ⟨ξ, facetNormal a y⟩` (`le_inner_facetNormal_iff`). -/
def facetHeight (a : E d) (x : ℝ) (y : E d) (r : ℝ) : ℝ :=
  (Real.cos r - Real.cos x * ⟪a, y⟫) / (Real.sin x * ‖(ℝ ∙ a)ᗮ.orthogonalProjectionOnto y‖)

/-- The membership vector of a point `u ∈ ℝ^d` in the closed half-spaces
`{u : cos r_m ≤ ⟨u, y_m⟩}` bounded by the hyperplanes `Ĥ_{y_m}` of the cap boundaries. -/
def capHalfVec {k : ℕ} (y : Fin k → E d) (r : Fin k → ℝ) (u : E d) : Fin k → Bool :=
  fun m => decide (Real.cos (r m) ≤ ⟪u, y m⟫)

/-- The jump of a Boolean `Λ` across the hyperplane `Ĥ_{y_m}` at `u`:
`Λ(… , m ↦ in, …) − Λ(… , m ↦ out, …)` as a real number, the other entries evaluated at `u`. -/
def capJump {k : ℕ} (Λ : (Fin k → Bool) → Bool) (y : Fin k → E d) (r : Fin k → ℝ) (m : Fin k)
    (u : E d) : ℝ :=
  (if Λ (Function.update (capHalfVec y r u) m true) then 1 else 0) -
    (if Λ (Function.update (capHalfVec y r u) m false) then 1 else 0)

/-- The facet hyperplanes `{ξ ∈ a^⊥ : ⟨ξ, facetNormal a y_m⟩ = facetHeight a x y_m r_m}` are
pairwise distinct (as sets). -/
def FacetsDistinct {k : ℕ} (a : E d) (x : ℝ) (y : Fin k → E d) (r : Fin k → ℝ) : Prop :=
  ∀ m m', m ≠ m' →
    ¬ (facetNormal a (y m) = facetNormal a (y m') ∧
        facetHeight a x (y m) (r m) = facetHeight a x (y m') (r m')) ∧
    ¬ (facetNormal a (y m) = -facetNormal a (y m') ∧
        facetHeight a x (y m) (r m) = -facetHeight a x (y m') (r m'))

/-- `‖cos x · a + sin x · p‖² = cos² x + sin² x ‖p‖²` for unit `a` and `p ⊥ a`. -/
private lemma aux_lf_norm_sq_chart {a p : E d} (ha : ‖a‖ = 1) (hp : ⟪p, a⟫ = 0) (x : ℝ) :
    ‖Real.cos x • a + Real.sin x • p‖ ^ 2 = Real.cos x ^ 2 + Real.sin x ^ 2 * ‖p‖ ^ 2 := by
  have haa : ⟪a, a⟫ = 1 := by rw [real_inner_self_eq_norm_sq, ha, one_pow]
  have hap : ⟪a, p⟫ = 0 := by rw [real_inner_comm]; exact hp
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq p]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, haa,
    hp, hap]
  ring

private lemma aux_lf_inner_coe_orth {a : E d} (q : (ℝ ∙ a)ᗮ) : ⟪(q : E d), a⟫ = 0 :=
  (Submodule.mem_orthogonal_singleton_iff_inner_left).1 q.2

theorem orthogonalProjectionOnto_ne_zero {a y : E d} (ha : ‖a‖ = 1) (hy : ‖y‖ = 1)
    (hya : y ≠ a ∧ y ≠ -a) : (ℝ ∙ a)ᗮ.orthogonalProjectionOnto y ≠ 0 := by
  intro h
  rw [Submodule.orthogonalProjectionOnto_eq_zero_iff, Submodule.orthogonal_orthogonal,
    Submodule.mem_span_singleton] at h
  obtain ⟨s, hs⟩ := h
  have hs1 : |s| = 1 := by
    have := congrArg norm hs
    rwa [norm_smul, ha, mul_one, hy, Real.norm_eq_abs] at this
  rcases (abs_eq zero_le_one).1 hs1 with h1 | h1
  · exact hya.1 (by rw [← hs, h1, one_smul])
  · exact hya.2 (by rw [← hs, h1, neg_one_smul])

theorem norm_facetNormal {a y : E d} (ha : ‖a‖ = 1) (hy : ‖y‖ = 1) (hya : y ≠ a ∧ y ≠ -a) :
    ‖facetNormal a y‖ = 1 := by
  rw [facetNormal, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 (orthogonalProjectionOnto_ne_zero ha hy hya))]

/-- **Each cap is a half-space in `a`'s chart**, for every point `p` of `a^⊥` (not only for
unit `p`): `facetHeight ≤ ⟨p, facetNormal⟩ ↔ cos r ≤ ⟨cos x · a + sin x · p, y⟩`. -/
theorem le_inner_facetNormal_iff {a y : E d} (ha : ‖a‖ = 1) (hy : ‖y‖ = 1)
    (hya : y ≠ a ∧ y ≠ -a) {x : ℝ} (hx0 : 0 < x) (hxπ : x < π) (r : ℝ) (p : (ℝ ∙ a)ᗮ) :
    facetHeight a x y r ≤ ⟪p, facetNormal a y⟫ ↔
      Real.cos r ≤ ⟪Real.cos x • a + Real.sin x • (p : E d), y⟫ := by
  set w := (ℝ ∙ a)ᗮ.orthogonalProjectionOnto y
  have hw : 0 < ‖w‖ := norm_pos_iff.2 (orthogonalProjectionOnto_ne_zero ha hy hya)
  have hsx : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx0 hxπ
  have hpw : ⟪p, w⟫ = ⟪(p : E d), y⟫ :=
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left p y
  rw [facetHeight, facetNormal, real_inner_smul_right, hpw, inner_add_left, real_inner_smul_left,
    real_inner_smul_left, div_le_iff₀ (mul_pos hsx hw)]
  constructor <;> intro h
  · have : Real.cos r - Real.cos x * ⟪a, y⟫ ≤ Real.sin x * ⟪(p : E d), y⟫ := by
      calc Real.cos r - Real.cos x * ⟪a, y⟫ ≤ ‖w‖⁻¹ * ⟪(p : E d), y⟫ * (Real.sin x * ‖w‖) := h
        _ = Real.sin x * ⟪(p : E d), y⟫ := by field_simp
    linarith
  · calc Real.cos r - Real.cos x * ⟪a, y⟫ ≤ Real.sin x * ⟪(p : E d), y⟫ := by linarith
      _ = ‖w‖⁻¹ * ⟪(p : E d), y⟫ * (Real.sin x * ‖w‖) := by field_simp

/-- **The line-jump flux identity for the moving-cap section term.** For `d ≥ 3`, a unit pole
`a`, a radius `x ∈ (0, π)`, other caps `cap(y_m, r_m)` with unit centres `y_m ≠ ±a` and radii in
`[0, π]` whose facet hyperplanes in `a^⊥` are pairwise distinct, any Boolean `Λ` and any velocity
`v ∈ ℝ^d`:
`sectionFlux a (capCombo y r Λ) x v = |S^{d−2}|^{−1} Σ_m ⟨v, ν_m⟩ ∫_{facet_m}
  [Λ(m ↦ in) − Λ(m ↦ out)](cos x · a + sin x · p) dV(p)`,
where `ν_m = facetNormal a y_m`, `facet_m = {p ∈ a^⊥ : ⟨p, ν_m⟩ = facetHeight a x y_m r_m,
‖p‖ < 1}` parametrised by Lebesgue measure on `ν_m^⊥ ⊆ a^⊥`, and `Λ`'s other entries are the
half-space memberships of `cos x · a + sin x · p` (`capHalfVec`). -/
theorem sectionFlux_capCombo_eq (hd : 3 ≤ d) {a : E d} (ha : ‖a‖ = 1) {x : ℝ} (hx0 : 0 < x)
    (hxπ : x < π) {k : ℕ} {y : Fin k → E d} (hy : ∀ m, ‖y m‖ = 1)
    (hya : ∀ m, y m ≠ a ∧ y m ≠ -a) {r : Fin k → ℝ} (hr0 : ∀ m, 0 ≤ r m) (hrπ : ∀ m, r m ≤ π)
    (hdist : FacetsDistinct a x y r) (Λ : (Fin k → Bool) → Bool) (v : E d) :
    sectionFlux a ha (capCombo y r Λ) x v =
      (((volume : Measure (ℝ ∙ a)ᗮ).toSphere univ).toReal)⁻¹ *
        ∑ m, ⟪v, (facetNormal a (y m) : E d)⟫ *
          ∫ l : (ℝ ∙ facetNormal a (y m))ᗮ, (ball (0 : E d) 1).indicator (capJump Λ y r m)
            (Real.cos x • a + Real.sin x •
              (((facetHeight a x (y m) (r m) • facetNormal a (y m) + l : (ℝ ∙ a)ᗮ)) : E d)) := by
  have ha0 : a ≠ 0 := fun h => by simp [h] at ha
  have hW : Module.finrank ℝ (ℝ ∙ a)ᗮ = d - 1 := by
    have : Fact (Module.finrank ℝ (E d) = (d - 1) + 1) :=
      ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
    exact Submodule.finrank_orthogonal_span_singleton ha0
  set ν : Fin k → (ℝ ∙ a)ᗮ := fun m => facetNormal a (y m) with hν
  set c : Fin k → ℝ := fun m => facetHeight a x (y m) (r m) with hc
  set ΛR : (Fin k → Bool) → ℝ := fun X => if Λ X then 1 else 0 with hΛR
  -- the half-space vector in `a`'s chart is the `capHalfVec` of the chart point
  have hvec : ∀ p : (ℝ ∙ a)ᗮ, halfVec ν c p = capHalfVec y r (Real.cos x • a + Real.sin x • p) := by
    intro p
    funext m
    simp only [halfVec, capHalfVec, hν, hc]
    exact decide_eq_decide.2 (le_inner_facetNormal_iff ha (hy m) (hya m) hx0 hxπ (r m) p)
  -- the integrand of `sectionFlux`
  have hint : ∀ ξ : sphere (0 : (ℝ ∙ a)ᗮ) 1,
      (capCombo y r Λ).indicator (1 : sphere (0 : E d) 1 → ℝ) (geodPolar a ha (ξ, x)) *
        ⟪((ξ : (ℝ ∙ a)ᗮ) : E d), v⟫ =
      ΛR (halfVec ν c (ξ : (ℝ ∙ a)ᗮ)) *
        ⟪(ξ : (ℝ ∙ a)ᗮ), (ℝ ∙ a)ᗮ.orthogonalProjectionOnto v⟫ := by
    intro ξ
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
    congr 1
    have hmem : geodPolar a ha (ξ, x) ∈ capCombo y r Λ ↔
        Λ (halfVec ν c (ξ : (ℝ ∙ a)ᗮ)) = true := by
      classical
      change Λ (fun m => decide (geodPolar a ha (ξ, x) ∈ cap (y m) (r m))) = true ↔ _
      have : (fun m => decide (geodPolar a ha (ξ, x) ∈ cap (y m) (r m))) =
          halfVec ν c (ξ : (ℝ ∙ a)ᗮ) := by
        rw [hvec]
        funext m
        simp only [capHalfVec]
        refine decide_eq_decide.2 ?_
        rw [mem_cap_geodPolar_iff ha (hy m) (hr0 m) (hrπ m), inner_add_left, real_inner_smul_left,
          real_inner_smul_left]
      rw [this]
    by_cases h : geodPolar a ha (ξ, x) ∈ capCombo y r Λ
    · rw [indicator_of_mem h, hΛR]
      simp [hmem.1 h]
    · rw [indicator_of_notMem h, hΛR]
      have : Λ (halfVec ν c (ξ : (ℝ ∙ a)ᗮ)) = false := by
        simpa using fun h' => h (hmem.2 h')
      simp [this]
  unfold sectionFlux
  simp_rw [hint]
  have : Nontrivial (ℝ ∙ a)ᗮ := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  rw [integral_halfVec_mul_inner (by rw [hW]; omega) ν
    (fun m => norm_facetNormal ha (hy m) (hya m)) c hdist ΛR,
    ← toSphere_univ_toReal_eq_sphereAreaDim]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [real_inner_comm, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, real_inner_comm]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun l => ?_)
  dsimp only
  set q : (ℝ ∙ a)ᗮ := c m • ν m + l
  have hiff : q ∈ ball (0 : (ℝ ∙ a)ᗮ) 1 ↔
      Real.cos x • a + Real.sin x • (q : E d) ∈ ball (0 : E d) 1 := by
    rw [mem_ball_zero_iff, mem_ball_zero_iff, ← Submodule.norm_coe,
      ← sq_lt_one_iff₀ (norm_nonneg _), ← sq_lt_one_iff₀ (norm_nonneg _),
      aux_lf_norm_sq_chart ha (aux_lf_inner_coe_orth q)]
    have hsx : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx0 hxπ
    have hcs := Real.sin_sq_add_cos_sq x
    constructor <;> intro h <;> nlinarith [sq_nonneg (Real.sin x), sq_pos_of_pos hsx]
  by_cases hq : q ∈ ball (0 : (ℝ ∙ a)ᗮ) 1
  · rw [indicator_of_mem hq, indicator_of_mem (hiff.1 hq)]
    simp only [facetJump, capJump, hΛR, hvec]
  · rw [indicator_of_notMem hq, indicator_of_notMem (fun h => hq (hiff.2 h))]

theorem coe_orthogonalProjectionOnto_orthogonal_span {a : E d} (ha : ‖a‖ = 1) (y : E d) :
    (((ℝ ∙ a)ᗮ.orthogonalProjectionOnto y : (ℝ ∙ a)ᗮ) : E d) = y - ⟪a, y⟫ • a := by
  rw [Submodule.coe_orthogonalProjectionOnto_apply, Submodule.starProjection_orthogonal_val,
    Submodule.starProjection_singleton, ha]
  simp

theorem norm_sq_orthogonalProjectionOnto {a y : E d} (ha : ‖a‖ = 1) (hy : ‖y‖ = 1) :
    ‖(ℝ ∙ a)ᗮ.orthogonalProjectionOnto y‖ ^ 2 = 1 - ⟪a, y⟫ ^ 2 := by
  rw [← Submodule.norm_coe, coe_orthogonalProjectionOnto_orthogonal_span ha,
    ← real_inner_self_eq_norm_sq]
  have haa : ⟪a, a⟫ = 1 := by rw [real_inner_self_eq_norm_sq, ha, one_pow]
  have hyy : ⟪y, y⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hy, one_pow]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, haa,
    hyy, real_inner_comm a y]
  ring

/-- **The wall hypothesis (T) for equal radii.** If all caps have the moving cap's radius
`x ∈ (0, π)`, `x ≠ π/2`, and the other centres are pairwise distinct unit vectors different from
`±a`, then their facet hyperplanes in `a^⊥` are pairwise distinct. (At `x = π/2` every facet passes
through `0`, and two centres coplanar with `a` give coincident facets.) -/
theorem facetsDistinct_of_eq_radius {a : E d} (ha : ‖a‖ = 1) {x : ℝ} (hx0 : 0 < x) (hxπ : x < π)
    (hx2 : x ≠ π / 2) {k : ℕ} {y : Fin k → E d} (hy : ∀ m, ‖y m‖ = 1)
    (hya : ∀ m, y m ≠ a ∧ y m ≠ -a) (hinj : Function.Injective y) :
    FacetsDistinct a x y (fun _ => x) := by
  have hsx : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx0 hxπ
  have hcx : Real.cos x ≠ 0 := by
    intro h
    rcases Real.cos_eq_zero_iff.1 h with ⟨n, hn⟩
    have h1 : (0 : ℝ) < (2 * n + 1) * π / 2 := hn ▸ hx0
    have h2 : (2 * n + 1) * π / 2 < π := hn ▸ hxπ
    have hπ := Real.pi_pos
    have hn0 : (n : ℝ) = 0 := by
      have a1 : (-1 : ℝ) < n := by nlinarith
      have a2 : (n : ℝ) < 1 / 2 := by nlinarith
      have b1 : (-1 : ℤ) < n := by exact_mod_cast a1
      have b2 : n < 1 := by
        have : (n : ℝ) < 1 := by linarith
        exact_mod_cast this
      have : n = 0 := by omega
      simp [this]
    exact hx2 (by rw [hn, hn0]; ring)
  -- `t_m = (1 − g_m)/‖w_m‖` determines `g_m = ⟨a, y_m⟩`
  have hg : ∀ m, |⟪a, y m⟫| < 1 := by
    intro m
    have hw := norm_sq_orthogonalProjectionOnto ha (hy m)
    have hpos : 0 < ‖(ℝ ∙ a)ᗮ.orthogonalProjectionOnto (y m)‖ :=
      norm_pos_iff.2 (orthogonalProjectionOnto_ne_zero ha (hy m) (hya m))
    have : ⟪a, y m⟫ ^ 2 < 1 := by nlinarith
    exact abs_lt_of_sq_lt_sq' (by simpa using this) zero_le_one |> fun h => abs_lt.2 h
  set t : Fin k → ℝ := fun m => (1 - ⟪a, y m⟫) / ‖(ℝ ∙ a)ᗮ.orthogonalProjectionOnto (y m)‖
    with ht
  have htpos : ∀ m, 0 < t m := fun m =>
    div_pos (by linarith [(abs_lt.1 (hg m)).2])
      (norm_pos_iff.2 (orthogonalProjectionOnto_ne_zero ha (hy m) (hya m)))
  have hc : ∀ m, facetHeight a x (y m) x = Real.cos x / Real.sin x * t m := by
    intro m
    simp only [facetHeight, ht]
    field_simp
  have hgt : ∀ m, ⟪a, y m⟫ = (1 - t m ^ 2) / (1 + t m ^ 2) := by
    intro m
    have hw := norm_sq_orthogonalProjectionOnto ha (hy m)
    have hpos : 0 < ‖(ℝ ∙ a)ᗮ.orthogonalProjectionOnto (y m)‖ :=
      norm_pos_iff.2 (orthogonalProjectionOnto_ne_zero ha (hy m) (hya m))
    have h1 : 0 < 1 + ⟪a, y m⟫ := by linarith [(abs_lt.1 (hg m)).1]
    have h2 : 0 < 1 - ⟪a, y m⟫ := by linarith [(abs_lt.1 (hg m)).2]
    have h3 : 1 - ⟪a, y m⟫ ^ 2 ≠ 0 := by nlinarith
    have htsq : t m ^ 2 = (1 - ⟪a, y m⟫) / (1 + ⟪a, y m⟫) := by
      simp only [ht, div_pow, hw]
      rw [div_eq_div_iff h3 h1.ne']
      ring
    rw [htsq]
    field_simp
    ring
  intro m m' hmm'
  refine ⟨fun ⟨hν, hcc⟩ => ?_, fun ⟨_, hcc⟩ => ?_⟩
  · have htt : t m = t m' := by
      rw [hc, hc] at hcc
      exact mul_left_cancel₀ (div_ne_zero hcx hsx.ne') hcc
    have hgg : ⟪a, y m⟫ = ⟪a, y m'⟫ := by rw [hgt, hgt, htt]
    have hnn : ‖(ℝ ∙ a)ᗮ.orthogonalProjectionOnto (y m)‖ =
        ‖(ℝ ∙ a)ᗮ.orthogonalProjectionOnto (y m')‖ := by
      have h1 := norm_sq_orthogonalProjectionOnto ha (hy m)
      have h2 := norm_sq_orthogonalProjectionOnto ha (hy m')
      rw [hgg] at h1
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (h1.trans h2.symm)
    have hww : (ℝ ∙ a)ᗮ.orthogonalProjectionOnto (y m) =
        (ℝ ∙ a)ᗮ.orthogonalProjectionOnto (y m') := by
      have hne := norm_ne_zero_iff.2 (orthogonalProjectionOnto_ne_zero ha (hy m) (hya m))
      have h := congrArg (fun z => ‖(ℝ ∙ a)ᗮ.orthogonalProjectionOnto (y m)‖ • z) hν
      simp only [facetNormal, smul_smul, mul_inv_cancel₀ hne, one_smul] at h
      rw [h, hnn, mul_inv_cancel₀ (hnn ▸ hne), one_smul]
    apply hmm'
    apply hinj
    have h1 := coe_orthogonalProjectionOnto_orthogonal_span ha (y m)
    have h2 := coe_orthogonalProjectionOnto_orthogonal_span ha (y m')
    rw [hww, h2, hgg] at h1
    have := congrArg (· + ⟪a, y m'⟫ • a) h1
    simpa using this.symm
  · rw [hc, hc] at hcc
    have := htpos m
    have := htpos m'
    have hq : Real.cos x / Real.sin x * (t m + t m') = 0 := by linarith
    rcases mul_eq_zero.1 hq with h | h
    · exact div_ne_zero hcx hsx.ne' h
    · linarith

end Caps

end Sausage.Csikos
