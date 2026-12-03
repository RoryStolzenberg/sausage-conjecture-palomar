module

public import SausageLean.Polar
public import SausageLean.Caps

@[expose] public section

/-!
# Facet claimants and the geometry of one cell

Definitions, in the paper's words: "Call `c_j` a **facet claimant** of `c_i` if
`H_i ∩ {x : |x − c_i| = |x − c_j|}` is `(d−1)`-dimensional, i.e. the bisector of `c_i, c_j`
carries a facet of `H_i`; write `m_i` for their number. `H_i` is the intersection of the facet
claimants' half-spaces alone (every other bisector half-space is redundant)."

Formalization choices:
* "`(d−1)`-dimensional" is rendered as `finrank (vectorSpan (H_i ∩ bisector)) = d − 1`. Since the
  face lies in the bisector hyperplane (dimension `d − 1`), this says its affine span is the
  hyperplane, i.e. it has nonempty relative interior there.
* NEAR means `|y| < 2√2` strictly and FAR means `|y| ≥ 2√2` (the lemma that near centres are
  claimants is false at `|y| = 2√2`).
* `L_min` is `sInf` of the claimant norms, junk `0` when there are no claimants (`n = 1`); every
  consumer that needs it carries `(claimants C c).Nonempty`.
-/

open MeasureTheory Metric Set InnerProductGeometry
open scoped RealInnerProductSpace Real

noncomputable section

namespace Sausage

/-- The bisector hyperplane of `c` and `b`. -/
def bisector {d : ℕ} (c b : E d) : Set (E d) := {x | dist x c = dist x b}

/-- `b` is a **facet claimant** of `c` in `C`: `b ∈ C`, `b ≠ c`, and the face
`H_c ∩ bisector(c, b)` is `(d − 1)`-dimensional.
"`(d−1)`-dimensional" includes
nonempty (`dim ∅ = −1`); without the clause, at `d = 1` the empty face would have
`finrank (vectorSpan ∅) = 0 = d − 1` and every other centre would be a "claimant". For `d ≥ 2` the
clause is implied by the rank condition. -/
def IsFacetClaimant {d : ℕ} (C : Finset (E d)) (c b : E d) : Prop :=
  b ∈ C ∧ b ≠ c ∧ (voronoiCell C c ∩ bisector c b).Nonempty ∧
    Module.finrank ℝ (vectorSpan ℝ (voronoiCell C c ∩ bisector c b)) = d - 1

open Classical in
/-- `𝒴_i`, the facet claimants of `c`, as a Finset of centres. -/
def claimants {d : ℕ} (C : Finset (E d)) (c : E d) : Finset (E d) :=
  C.filter (fun b => IsFacetClaimant C c b)

/-- `m_i`, the number of facet claimants. -/
def numClaimants {d : ℕ} (C : Finset (E d)) (c : E d) : ℕ := (claimants C c).card

/-- The unit direction `ŷ = (b − c)/|b − c|` from `c` to `b` (junk `0` if `b = c`). -/
def dir {d : ℕ} (c b : E d) : E d := ‖b - c‖⁻¹ • (b - c)

lemma norm_dir {d : ℕ} {c b : E d} (h : b ≠ c) : ‖dir c b‖ = 1 := by
  have : b - c ≠ 0 := sub_ne_zero.2 h
  simp [dir, norm_smul, norm_inv, inv_mul_cancel₀ (norm_ne_zero_iff.2 this)]

/-- The facet-claimant directions `{ŷ_j}` as a code. -/
def claimantDirs {d : ℕ} (C : Finset (E d)) (c : E d) : Finset (E d) :=
  (claimants C c).image (dir c)

/-- The NEAR facet claimants `𝒴_i^{<} = {y ∈ 𝒴_i : |y| < 2√2}` (strict). -/
def nearClaimants {d : ℕ} (C : Finset (E d)) (c : E d) : Finset (E d) :=
  (claimants C c).filter (fun b => dist b c < 2 * Real.sqrt 2)

/-- The FAR facet claimants `𝒴_i^{≥} = {y ∈ 𝒴_i : |y| ≥ 2√2}`; a claimant at exactly `2√2` is
FAR. -/
def farClaimants {d : ℕ} (C : Finset (E d)) (c : E d) : Finset (E d) :=
  (claimants C c).filter (fun b => 2 * Real.sqrt 2 ≤ dist b c)

/-- `k = |𝒴_i^{<}|`, the near arity. -/
def nearArity {d : ℕ} (C : Finset (E d)) (c : E d) : ℕ := (nearClaimants C c).card

/-- `E_i`, the near code: the directions of the near claimants. -/
def nearCode {d : ℕ} (C : Finset (E d)) (c : E d) : Finset (E d) :=
  (nearClaimants C c).image (dir c)

/-- `L_min = min_{y ∈ 𝒴_i} |y|` (junk `0` when `𝒴_i = ∅`, i.e. `n = 1`). -/
def Lmin {d : ℕ} (C : Finset (E d)) (c : E d) : ℝ :=
  sInf ((claimants C c).image (fun b => dist b c) : Set ℝ)

/-- `ζ_i = min_{|u|=1} max_{y ∈ 𝒴_i} ⟨u, ŷ⟩`, the covering cosine of the claimant directions. -/
def zetaCell {d : ℕ} (C : Finset (E d)) (c : E d) : ℝ := zeta (claimantDirs C c)

/-- `h_i = 1 + L_min ζ_i`, the hull depth. -/
def hDepth {d : ℕ} (C : Finset (E d)) (c : E d) : ℝ := 1 + Lmin C c * zetaCell C c

/-- `ζ_K(d) = (τ_d − 1)/L_min`, as a function of `d` and `L_min`. -/
def zetaK (d : ℕ) (L : ℝ) : ℝ := (tau d - 1) / L

lemma claimants_subset {d : ℕ} (C : Finset (E d)) (c : E d) : claimants C c ⊆ C := by
  classical
  exact Finset.filter_subset _ _

lemma nearClaimants_subset {d : ℕ} (C : Finset (E d)) (c : E d) :
    nearClaimants C c ⊆ claimants C c :=
  Finset.filter_subset _ _

lemma farClaimants_subset {d : ℕ} (C : Finset (E d)) (c : E d) :
    farClaimants C c ⊆ claimants C c :=
  Finset.filter_subset _ _

/-- Near and far claimants partition the facet claimants (the `= 2√2` boundary is FAR). -/
lemma nearClaimants_disjUnion_farClaimants {d : ℕ} (C : Finset (E d)) (c : E d) :
    nearClaimants C c ∪ farClaimants C c = claimants C c ∧
      Disjoint (nearClaimants C c) (farClaimants C c) := by
  constructor
  · ext b
    simp only [nearClaimants, farClaimants, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      rcases lt_or_ge (dist b c) (2 * Real.sqrt 2) with h' | h'
      · exact Or.inl ⟨h, h'⟩
      · exact Or.inr ⟨h, h'⟩
  · rw [Finset.disjoint_left]
    intro b hb hb'
    simp only [nearClaimants, farClaimants, Finset.mem_filter] at hb hb'
    linarith [hb.2, hb'.2]

lemma nearCode_subset_claimantDirs {d : ℕ} (C : Finset (E d)) (c : E d) :
    nearCode C c ⊆ claimantDirs C c :=
  Finset.image_subset_image (nearClaimants_subset C c)

/-- Every claimant direction is a unit vector (a facet claimant is `≠ c`). -/
lemma norm_claimantDirs_eq_one {d : ℕ} (C : Finset (E d)) (c : E d) :
    ∀ η ∈ claimantDirs C c, ‖η‖ = 1 := by
  classical
  intro η hη
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hη
  exact norm_dir (Finset.mem_filter.1 hb).2.2.1

lemma norm_claimantDirs_le_one {d : ℕ} (C : Finset (E d)) (c : E d) :
    ∀ η ∈ claimantDirs C c, ‖η‖ ≤ 1 :=
  fun η hη => (norm_claimantDirs_eq_one C c η hη).le

/-- Every facet claimant of a packing centre is at distance `≥ 2`, so `L_min ≥ 2`. -/
lemma two_le_Lmin {d : ℕ} {C : Finset (E d)} (hC : IsPacking C) {c : E d} (hc : c ∈ C)
    (hne : (claimants C c).Nonempty) : 2 ≤ Lmin C c := by
  classical
  unfold Lmin
  refine le_csInf (by exact_mod_cast hne.image _) ?_
  intro y hy
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
  have hb' := Finset.mem_filter.1 hb
  exact hC b hb'.1 c hc hb'.2.2.1

/-! ### Half-space helpers -/

/-- The bisector is Mathlib's perpendicular bisector. -/
private lemma aux_bisector_eq {d : ℕ} (c b : E d) :
    bisector c b = (AffineSubspace.perpBisector c b : Set (E d)) := by
  ext x
  simp [bisector, AffineSubspace.mem_perpBisector_iff_dist_eq]

/-- `dist x c ≤ dist x b` in half-space form. -/
private lemma aux_dist_le_iff {d : ℕ} (c b x : E d) :
    dist x c ≤ dist x b ↔ ⟪x - c, b - c⟫ ≤ ‖b - c‖ ^ 2 / 2 := by
  have key : ‖x - b‖ ^ 2 = ‖x - c‖ ^ 2 - 2 * ⟪x - c, b - c⟫ + ‖b - c‖ ^ 2 := by
    rw [show x - b = (x - c) - (b - c) by abel, norm_sub_sq_real]
  rw [dist_eq_norm, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), key]
  constructor <;> intro h <;> linarith

/-- `dist x c < dist x b` in half-space form. -/
private lemma aux_dist_lt_iff {d : ℕ} (c b x : E d) :
    dist x c < dist x b ↔ ⟪x - c, b - c⟫ < ‖b - c‖ ^ 2 / 2 := by
  have key : ‖x - b‖ ^ 2 = ‖x - c‖ ^ 2 - 2 * ⟪x - c, b - c⟫ + ‖b - c‖ ^ 2 := by
    rw [show x - b = (x - c) - (b - c) by abel, norm_sub_sq_real]
  rw [dist_eq_norm, dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), key]
  constructor <;> intro h <;> linarith

/-- `dist x c = dist x b` in hyperplane form. -/
private lemma aux_dist_eq_iff {d : ℕ} (c b x : E d) :
    dist x c = dist x b ↔ ⟪x - c, b - c⟫ = ‖b - c‖ ^ 2 / 2 := by
  have key : ‖x - b‖ ^ 2 = ‖x - c‖ ^ 2 - 2 * ⟪x - c, b - c⟫ + ‖b - c‖ ^ 2 := by
    rw [show x - b = (x - c) - (b - c) by abel, norm_sub_sq_real]
  rw [dist_eq_norm, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), key]
  constructor <;> intro h <;> linarith

/-- The recession cone of a finite intersection of the half-spaces
`⟨x − c, b − c⟩ ≤ |b − c|²/2` is `{u : ⟨u, b − c⟩ ≤ 0 ∀ b}`. -/
private lemma aux_recCone_halfspaces {d : ℕ} (S : Finset (E d)) (c : E d) :
    recCone {x | ∀ b ∈ S, ⟪x - c, b - c⟫ ≤ ‖b - c‖ ^ 2 / 2} = {u | ∀ b ∈ S, ⟪u, b - c⟫ ≤ 0} := by
  ext u
  simp only [recCone, mem_ofPred_eq]
  constructor
  · intro h b hb
    by_contra hpos
    push Not at hpos
    have hc0 : ∀ b ∈ S, ⟪c - c, b - c⟫ ≤ ‖b - c‖ ^ 2 / 2 := fun b _ => by
      rw [sub_self, inner_zero_left]; positivity
    set t := ‖b - c‖ ^ 2 / ⟪u, b - c⟫ + 1 with ht
    have ht0 : 0 ≤ t := by positivity
    have := h c hc0 t ht0 b hb
    rw [show c + t • u - c = t • u by abel, inner_smul_left, RCLike.conj_to_real, ht, add_mul,
      div_mul_cancel₀ _ hpos.ne'] at this
    nlinarith [sq_nonneg ‖b - c‖]
  · intro h x hx t ht b hb
    rw [show x + t • u - c = (x - c) + t • u by abel, inner_add_left, inner_smul_left,
      RCLike.conj_to_real]
    nlinarith [hx b hb, h b hb]

/-- The Voronoi cell in half-space form, as a set equality. -/
private lemma aux_voronoiCell_eq_halfspaces {d : ℕ} (C : Finset (E d)) (c : E d) :
    voronoiCell C c = {x | ∀ b ∈ C, ⟪x - c, b - c⟫ ≤ ‖b - c‖ ^ 2 / 2} := by
  ext x; exact mem_voronoiCell_iff C c x

/-- `b ≠ c` in `E d` forces `d ≥ 1`. -/
private lemma aux_one_le_d {d : ℕ} {c b : E d} (h : b ≠ c) : 1 ≤ d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact absurd (by ext i; exact i.elim0) h
  · exact hd

/-- **The facet criterion**: if `T` lies in the bisector of `c ≠ b` and contains a relatively
open piece `U ∩ bisector` of it around a point `y` of the bisector, then `T` spans the bisector:
`T` is nonempty and `finrank (vectorSpan T) = d − 1`. -/
private lemma aux_finrank_face {d : ℕ} {T U : Set (E d)} {c b y : E d} (hbc : b ≠ c)
    (hT : T ⊆ bisector c b) (hy : y ∈ bisector c b) (hU : IsOpen U) (hyU : y ∈ U)
    (hUT : U ∩ bisector c b ⊆ T) :
    T.Nonempty ∧ Module.finrank ℝ (vectorSpan ℝ T) = d - 1 := by
  set A := AffineSubspace.perpBisector c b
  rw [aux_bisector_eq] at hT hy hUT
  have hyT : y ∈ T := hUT ⟨hyU, hy⟩
  refine ⟨⟨y, hyT⟩, ?_⟩
  have hspan : vectorSpan ℝ T = A.direction := by
    apply le_antisymm
    · rw [AffineSubspace.direction_eq_vectorSpan]; exact vectorSpan_mono ℝ hT
    · intro w hw
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU y hyU
      set t := ε / (2 * (‖w‖ + 1)) with htdef
      have ht : 0 < t := by positivity
      have hp : t • w +ᵥ y ∈ A := AffineSubspace.vadd_mem_of_mem_direction
        (A.direction.smul_mem t hw) hy
      have hpU : t • w +ᵥ y ∈ U := by
        apply hball
        rw [Metric.mem_ball, vadd_eq_add, dist_eq_norm, add_sub_cancel_right, norm_smul,
          Real.norm_of_nonneg ht.le, htdef]
        have h1 : 0 < ‖w‖ + 1 := by positivity
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [norm_nonneg w]
      have hmem := vsub_mem_vectorSpan ℝ (hUT ⟨hpU, hp⟩) hyT
      rw [vadd_vsub] at hmem
      have := (vectorSpan ℝ T).smul_mem t⁻¹ hmem
      rwa [smul_smul, inv_mul_cancel₀ ht.ne', one_smul] at this
  rw [hspan, AffineSubspace.direction_perpBisector]
  have hd := aux_one_le_d hbc
  have : Fact (Module.finrank ℝ (E d) = d - 1 + 1) := ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
  exact Submodule.finrank_orthogonal_span_singleton (vsub_ne_zero.2 hbc)

/-- **Redundancy of a non-facet half-space.** If the cell is cut out by the half-spaces of
`S ⊆ C`, and `b ∈ S`, `b ≠ c`, is not a facet claimant, then the half-spaces of `S ∖ {b}` already
cut it out. (A point satisfying all of `S ∖ {b}` but violating `b` would, on the segment from `c`,
produce a point of the bisector of `c, b` strictly inside every other half-space, hence a
relatively open piece of `H_c ∩ bisector(c, b)`.) -/
private lemma aux_redundant {d : ℕ} (C : Finset (E d)) (c : E d) (S : Finset (E d)) (hS : S ⊆ C)
    (hP : voronoiCell C c = {x | ∀ b ∈ S, dist x c ≤ dist x b}) {b : E d} (hbS : b ∈ S)
    (hbc : b ≠ c) (hnot : ¬ IsFacetClaimant C c b) :
    voronoiCell C c = {x | ∀ b' ∈ S.erase b, dist x c ≤ dist x b'} := by
  classical
  apply Subset.antisymm
  · rw [hP]; intro x hx b' hb'; exact hx b' (Finset.mem_of_mem_erase hb')
  intro x hx
  by_contra hxP
  rw [hP] at hxP
  have hviol : ¬ dist x c ≤ dist x b := by
    intro h; apply hxP; intro b' hb'
    by_cases hb'b : b' = b
    · rw [hb'b]; exact h
    · exact hx b' (Finset.mem_erase.2 ⟨hb'b, hb'⟩)
  rw [aux_dist_le_iff, not_le] at hviol
  set B := ‖b - c‖ ^ 2 / 2 with hB
  set g := ⟪x - c, b - c⟫ with hg
  have hBpos : 0 < B := by
    have : 0 < ‖b - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hbc)
    positivity
  have hgpos : 0 < g := hBpos.trans hviol
  set t := B / g with ht
  have ht0 : 0 < t := div_pos hBpos hgpos
  have ht1 : t < 1 := (div_lt_one hgpos).2 hviol
  set y := c + t • (x - c) with hy
  have hyc : y - c = t • (x - c) := by rw [hy]; abel
  have hyB : y ∈ bisector c b := by
    show dist y c = dist y b
    rw [aux_dist_eq_iff, hyc, inner_smul_left, RCLike.conj_to_real, ← hg, ht,
      div_mul_cancel₀ _ hgpos.ne']
  set U : Set (E d) := ⋂ z ∈ (S.erase b).erase c, {x | dist x c < dist x z} with hUdef
  have hU : IsOpen U := isOpen_biInter_finset fun z _ =>
    isOpen_lt (continuous_id.dist continuous_const) (continuous_id.dist continuous_const)
  have hyU : y ∈ U := by
    rw [hUdef, mem_iInter₂]
    intro z hz
    have hzc := Finset.ne_of_mem_erase hz
    have hz' := Finset.mem_of_mem_erase hz
    have hxz := (aux_dist_le_iff c z x).1 (hx z hz')
    rw [mem_ofPred_eq, aux_dist_lt_iff, hyc, inner_smul_left, RCLike.conj_to_real]
    have hzpos : 0 < ‖z - c‖ ^ 2 / 2 := by
      have : 0 < ‖z - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hzc)
      positivity
    nlinarith
  apply hnot
  refine ⟨hS hbS, hbc, aux_finrank_face hbc inter_subset_right hyB hU hyU ?_⟩
  rintro x' ⟨hx'U, hx'B⟩
  refine ⟨?_, hx'B⟩
  rw [hP]
  intro z hz
  by_cases hzc : z = c
  · rw [hzc]
  by_cases hzb : z = b
  · rw [hzb]; exact hx'B.le
  exact (mem_iInter₂.1 hx'U z (Finset.mem_erase.2 ⟨hzc, Finset.mem_erase.2 ⟨hzb, hz⟩⟩)).le

/-- Every point satisfying the facet claimants' half-spaces is in the cell (induction on the
number of half-spaces, dropping a non-facet one at a time with `aux_redundant`). -/
private lemma aux_claimants_superset {d : ℕ} (C : Finset (E d)) (c : E d) (S : Finset (E d)) :
    S ⊆ C → voronoiCell C c = {x | ∀ b ∈ S, dist x c ≤ dist x b} →
      {x | ∀ b ∈ claimants C c, dist x c ≤ dist x b} ⊆ voronoiCell C c := by
  classical
  induction S using Finset.strongInduction with
  | H S ih =>
    intro hS hP
    by_cases h : ∃ b ∈ S, b ≠ c ∧ ¬ IsFacetClaimant C c b
    · obtain ⟨b, hbS, hbc, hnot⟩ := h
      exact ih (S.erase b) (Finset.erase_ssubset hbS) ((Finset.erase_subset _ _).trans hS)
        (aux_redundant C c S hS hP hbS hbc hnot)
    · push Not at h
      intro x hx
      rw [hP]
      intro b hb
      by_cases hbc : b = c
      · rw [hbc]
      · exact hx b (Finset.mem_filter.2 ⟨hS hb, h b hb hbc⟩)

/-- `⟨u, ŷ⟩ ≤ 0 ⟺ ⟨u, y⟩ ≤ 0` for the unit direction `ŷ` of `y = b − c ≠ 0`. -/
private lemma aux_inner_dir_nonpos {d : ℕ} {c b : E d} (hbc : b ≠ c) (u : E d) :
    ⟪u, dir c b⟫ ≤ 0 ↔ ⟪u, b - c⟫ ≤ 0 := by
  have hpos : 0 < ‖b - c‖⁻¹ := inv_pos.2 (norm_pos_iff.2 (sub_ne_zero.2 hbc))
  rw [dir, inner_smul_right]
  constructor
  · intro h; by_contra h'; push Not at h'; nlinarith
  · intro h; nlinarith

/-- `b − c = |b − c| ŷ`. -/
private lemma aux_sub_eq_smul_dir {d : ℕ} {c b : E d} (hbc : b ≠ c) :
    b - c = ‖b - c‖ • dir c b := by
  rw [dir, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 (sub_ne_zero.2 hbc)), one_smul]

/-- The claimant half-space conditions, over centres or over directions. -/
private lemma aux_claimants_iff_dirs {d : ℕ} (C : Finset (E d)) (c u : E d) :
    (∀ b ∈ claimants C c, ⟪u, b - c⟫ ≤ 0) ↔ ∀ η ∈ claimantDirs C c, ⟪u, η⟫ ≤ 0 := by
  classical
  constructor
  · intro h η hη
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hη
    exact (aux_inner_dir_nonpos (Finset.mem_filter.1 hb).2.2.1 u).2 (h b hb)
  · intro h b hb
    exact (aux_inner_dir_nonpos (Finset.mem_filter.1 hb).2.2.1 u).1
      (h _ (Finset.mem_image_of_mem _ hb))

/-- Every claimant `b` has `b − c` in the span of the claimant directions. -/
private lemma aux_claimant_sub_mem_span {d : ℕ} (C : Finset (E d)) (c : E d) {b : E d}
    (hb : b ∈ claimants C c) : b - c ∈ Submodule.span ℝ (claimantDirs C c : Set (E d)) := by
  classical
  rw [aux_sub_eq_smul_dir (Finset.mem_filter.1 hb).2.2.1]
  exact Submodule.smul_mem _ _
    (Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hb)))

/-- The great-hemisphere `{⟨u, v⟩ ≤ 0}`, `v ≠ 0`, has `ω`-measure `½` (antipodal symmetry plus
`omega_hyperplane_null`). -/
private lemma aux_omega_halfspace {d : ℕ} (hd : 1 ≤ d) {v : E d} (hv : v ≠ 0) :
    (omega d).real {u | ⟪(u : E d), v⟫ ≤ 0} = 1 / 2 := by
  set A := {u : sphere (0 : E d) 1 | ⟪(u : E d), v⟫ ≤ 0} with hA
  set B := {u : sphere (0 : E d) 1 | 0 ≤ ⟪(u : E d), v⟫} with hB
  have hAm : MeasurableSet A :=
    (isClosed_le (continuous_subtype_val.inner continuous_const) continuous_const).measurableSet
  have hBm : MeasurableSet B :=
    (isClosed_le continuous_const (continuous_subtype_val.inner continuous_const)).measurableSet
  have hmap := omega_map_linearIsometryEquiv (d := d) (LinearIsometryEquiv.neg ℝ)
  set F : sphere (0 : E d) 1 → sphere (0 : E d) 1 :=
    fun u => ⟨(LinearIsometryEquiv.neg ℝ) (u : E d), by simp⟩ with hFdef
  have hF : Measurable F :=
    ((continuous_subtype_val.neg).subtype_mk _).measurable
  have hBA : ((omega d).map F) B = omega d A := by
    rw [Measure.map_apply hF hBm]
    congr 1
    ext u
    simp [hFdef, hA, hB, inner_neg_left]
  rw [hmap] at hBA
  have hAB : A ∪ B = univ := eq_univ_of_forall fun u => by
    rcases le_total ⟪(u : E d), v⟫ 0 with h | h
    · exact Or.inl h
    · exact Or.inr h
  have hnull : omega d (A ∩ B) = 0 :=
    measure_mono_null (fun u hu => le_antisymm hu.1 hu.2) (omega_hyperplane_null hv)
  have hsum := measure_union_add_inter A hBm (μ := omega d)
  rw [hAB, hnull, add_zero, omega_univ hd, hBA] at hsum
  have h := congrArg ENNReal.toReal hsum
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at h
  rw [measureReal_def]
  linarith

/-! ### The claimant lemma -/

/-- **The polyhedral fact behind facet claimants**: `H_i` is the intersection of the facet
claimants' half-spaces alone; every other bisector half-space is redundant. -/
theorem voronoiCell_eq_claimants {d : ℕ} (C : Finset (E d)) {c : E d} (hc : c ∈ C) :
    voronoiCell C c = {x | ∀ b ∈ claimants C c, dist x c ≤ dist x b} := by
  apply Subset.antisymm
  · intro x hx b hb
    exact hx b (claimants_subset C c hb)
  · exact aux_claimants_superset C c C subset_rfl rfl

/-- Claimant lemma (c), stated early for use in (b): the normal cone is cut out by the claimants
(`N_i = rec(H_i)` and `H_i` is cut out by the claimants' half-spaces). -/
private lemma aux_normalCone_eq_claimants {d : ℕ} (C : Finset (E d)) {c : E d} (hc : c ∈ C) :
    normalCone C c = {u | ∀ b ∈ claimants C c, ⟪u, b - c⟫ ≤ 0} := by
  rw [normalCone_eq_of_generators, ← aux_recCone_halfspaces, ← aux_voronoiCell_eq_halfspaces,
    voronoiCell_eq_claimants C hc, ← aux_recCone_halfspaces]
  congr 1
  ext x
  exact forall₂_congr fun b _ => aux_dist_le_iff c b x

/-- **Confinement (i)**, in the form used before `claimantSpan` is defined: every centre lies in
`c + span{ŷ_j}` (a vector orthogonal to every claimant direction is in `±N_i`). -/
private lemma aux_sub_mem_span {d : ℕ} (C : Finset (E d)) {c : E d} (hc : c ∈ C) {b : E d}
    (hb : b ∈ C) : b - c ∈ Submodule.span ℝ (claimantDirs C c : Set (E d)) := by
  set W := Submodule.span ℝ (claimantDirs C c : Set (E d))
  rw [← Submodule.orthogonal_orthogonal W, Submodule.mem_orthogonal]
  intro u hu
  have h0 : ∀ b' ∈ claimants C c, ⟪u, b' - c⟫ = 0 := fun b' hb' =>
    Submodule.inner_left_of_mem_orthogonal (aux_claimant_sub_mem_span C c hb') hu
  have h1 : u ∈ normalCone C c := by
    rw [aux_normalCone_eq_claimants C hc]; intro b' hb'; rw [h0 b' hb']
  have h2 : -u ∈ normalCone C c := by
    rw [aux_normalCone_eq_claimants C hc]; intro b' hb'; rw [inner_neg_left, h0 b' hb', neg_zero]
  rw [normalCone_eq_of_generators] at h1 h2
  have e1 := h1 b hb
  have e2 := h2 b hb
  rw [inner_neg_left] at e2
  linarith


/-- **Claimant lemma (a)**: `m_i = 0 ⟺ n = 1` (`d ≥ 1`). -/
theorem numClaimants_eq_zero_iff {d : ℕ} (hd : 1 ≤ d) (C : Finset (E d)) {c : E d}
    (hc : c ∈ C) : numClaimants C c = 0 ↔ C.card = 1 := by
  classical
  unfold numClaimants
  rw [Finset.card_eq_zero]
  constructor
  · intro h0
    have hC : C = {c} := by
      refine Finset.eq_singleton_iff_unique_mem.2 ⟨hc, fun b hb => ?_⟩
      have hbH : b ∈ voronoiCell C c := by
        rw [voronoiCell_eq_claimants C hc, h0]
        intro b' hb'; exact absurd hb' (Finset.notMem_empty _)
      have := hbH b hb
      rw [dist_self] at this
      exact dist_le_zero.1 this
    rw [hC, Finset.card_singleton]
  · intro h1
    obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h1
    have hac : c = a := by rw [ha] at hc; exact Finset.mem_singleton.1 hc
    refine Finset.eq_empty_of_forall_notMem fun b hb => ?_
    have hb' := Finset.mem_filter.1 hb
    have : b = a := by
      have := hb'.1; rw [ha] at this; exact Finset.mem_singleton.1 this
    exact hb'.2.2.1 (this.trans hac.symm)

/-- **Claimant lemma (b)**: if `m_i = 1`, every centre lies on a ray `c_i + ℝ₊ η` from `c_i`
(so `C` is collinear with `c_i` an end). -/
theorem collinear_ray_of_numClaimants_eq_one {d : ℕ} (C : Finset (E d)) {c : E d} (hc : c ∈ C)
    (h : numClaimants C c = 1) :
    ∃ η : E d, ‖η‖ = 1 ∧ ∀ b ∈ C, ∃ t : ℝ, 0 ≤ t ∧ b = c + t • η := by
  classical
  obtain ⟨b0, hb0⟩ := Finset.card_eq_one.1 h
  have hb0m : b0 ∈ claimants C c := by rw [hb0]; exact Finset.mem_singleton_self _
  have hb0c : b0 ≠ c := (Finset.mem_filter.1 hb0m).2.2.1
  refine ⟨dir c b0, norm_dir hb0c, fun b hb => ?_⟩
  have hspan := aux_sub_mem_span C hc hb
  have hdirs : claimantDirs C c = {dir c b0} := by
    rw [claimantDirs, hb0, Finset.image_singleton]
  rw [hdirs, Finset.coe_singleton, Submodule.mem_span_singleton] at hspan
  obtain ⟨a, ha⟩ := hspan
  have hneg : -dir c b0 ∈ normalCone C c := by
    rw [aux_normalCone_eq_claimants C hc, hb0]
    intro b' hb'
    rw [Finset.mem_singleton.1 hb', aux_sub_eq_smul_dir hb0c, inner_neg_left, inner_smul_right,
      real_inner_self_eq_norm_sq, norm_dir hb0c]
    nlinarith [norm_nonneg (b0 - c)]
  rw [normalCone_eq_of_generators] at hneg
  have := hneg b hb
  rw [← ha, inner_neg_left, inner_smul_right, real_inner_self_eq_norm_sq, norm_dir hb0c] at this
  refine ⟨a, by nlinarith, ?_⟩
  rw [ha]; abel

/-- **Claimant lemma (c)**: `N_i = {u : ⟨u, y⟩ ≤ 0 for every facet claimant}` — `θ_i` depends only on
the claimant directions (Farkas). -/
theorem normalCone_eq_claimants {d : ℕ} (C : Finset (E d)) {c : E d} (hc : c ∈ C) :
    normalCone C c = {u | ∀ b ∈ claimants C c, ⟪u, b - c⟫ ≤ 0} :=
  aux_normalCone_eq_claimants C hc

/-- `θ_i = θ(E)` for the claimant-direction code: the solid angle of the normal cone is the
measure of `{α_E ≥ 90°}` (claimant lemma (c) read on the sphere). -/
theorem theta_eq_thetaCode_claimantDirs {d : ℕ} (C : Finset (E d)) {c : E d} (hc : c ∈ C) :
    theta C c = thetaCode (claimantDirs C c) := by
  unfold theta thetaCode
  congr 1
  ext u
  simp only [mem_ofPred_eq]
  rw [normalCone_eq_claimants C hc, mem_ofPred_eq, aux_claimants_iff_dirs, alphaE]
  split_ifs with hne
  · rw [Finset.le_inf'_iff]
    exact forall₂_congr fun η _ => inner_nonpos_iff_pi_div_two_le_angle
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    simp only [hne, Finset.notMem_empty, IsEmpty.forall_iff, implies_true, true_iff]
    linarith [Real.pi_pos]

/-- A vertex cell with a claimant has `θ_i ≤ ½` (one claimant's open hemisphere misses `N_i`). -/
theorem theta_le_half {d : ℕ} (hd : 1 ≤ d) (C : Finset (E d)) {c : E d} (hc : c ∈ C)
    (h : 1 ≤ numClaimants C c) : theta C c ≤ 1 / 2 := by
  classical
  obtain ⟨b0, hb0⟩ := Finset.card_pos.1 h
  have hb0c : b0 ≠ c := (Finset.mem_filter.1 hb0).2.2.1
  rw [← aux_omega_halfspace hd (sub_ne_zero.2 hb0c)]
  unfold theta
  refine measureReal_mono (fun u hu => ?_)
  have hu' : (u : E d) ∈ normalCone C c := hu
  rw [normalCone_eq_claimants C hc] at hu'
  exact hu' b0 hb0

/-- `m_i = 1` gives `θ_i = ½`: the normal cone is the closed half-space of the one claimant. -/
private lemma aux_theta_eq_half_of_one {d : ℕ} (hd : 1 ≤ d) (C : Finset (E d)) {c : E d}
    (hc : c ∈ C)
    (h : numClaimants C c = 1) : theta C c = 1 / 2 := by
  classical
  obtain ⟨b0, hb0⟩ := Finset.card_eq_one.1 h
  have hb0m : b0 ∈ claimants C c := by rw [hb0]; exact Finset.mem_singleton_self _
  have hb0c : b0 ≠ c := (Finset.mem_filter.1 hb0m).2.2.1
  rw [← aux_omega_halfspace hd (sub_ne_zero.2 hb0c)]
  unfold theta
  congr 1
  ext u
  simp only [mem_ofPred_eq]
  rw [normalCone_eq_claimants C hc, hb0, mem_ofPred_eq]
  simp

/-- A centre farther than another centre in the same direction is not a facet claimant: its
bisector face is empty (it lies beyond the nearer centre's half-space). -/
private lemma aux_not_claimant_of_farther {d : ℕ} {C : Finset (E d)} {c b1 b2 : E d}
    (hb1 : b1 ∈ C) (hb1c : b1 ≠ c) (hb2c : b2 ≠ c) (hdir : dir c b1 = dir c b2)
    (hlt : ‖b1 - c‖ < ‖b2 - c‖) : ¬ IsFacetClaimant C c b2 := by
  rintro ⟨_, _, hface, _⟩
  have hempty : voronoiCell C c ∩ bisector c b2 = ∅ := by
    refine eq_empty_of_forall_notMem fun x ⟨hxH, hxB⟩ => ?_
    have h1 := (mem_voronoiCell_iff C c x).1 hxH b1 hb1
    have h2 := (aux_dist_eq_iff c b2 x).1 hxB
    rw [aux_sub_eq_smul_dir hb1c, inner_smul_right, norm_smul, norm_dir hb1c, hdir] at h1
    rw [aux_sub_eq_smul_dir hb2c, inner_smul_right, norm_smul, norm_dir hb2c] at h2
    simp only [norm_norm, mul_one] at h1 h2
    have hp1 : 0 < ‖b1 - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hb1c)
    have hp2 : 0 < ‖b2 - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hb2c)
    have e2 : ⟪x - c, dir c b2⟫ = ‖b2 - c‖ / 2 := by
      field_simp at h2 ⊢; nlinarith
    rw [e2] at h1
    nlinarith
  rw [hempty] at hface
  exact not_nonempty_empty hface

/-- Distinct facet claimants have distinct directions. -/
private lemma aux_dir_injOn {d : ℕ} {C : Finset (E d)} {c b1 b2 : E d}
    (hb1 : b1 ∈ claimants C c) (hb2 : b2 ∈ claimants C c) (hne : b1 ≠ b2) :
    dir c b1 ≠ dir c b2 := by
  classical
  intro hdir
  have h1 := (Finset.mem_filter.1 hb1).2
  have h2 := (Finset.mem_filter.1 hb2).2
  rcases lt_trichotomy ‖b1 - c‖ ‖b2 - c‖ with hlt | heq | hgt
  · exact aux_not_claimant_of_farther h1.1 h1.2.1 h2.2.1 hdir hlt h2
  · apply hne
    have e1 := aux_sub_eq_smul_dir h1.2.1
    have e2 := aux_sub_eq_smul_dir h2.2.1
    rw [heq, hdir, ← e2] at e1
    exact sub_left_injective e1
  · exact aux_not_claimant_of_farther h2.1 h2.2.1 h1.2.1 hdir.symm hgt h1

/-- Two facet claimants force `θ_i < ½`: besides the hemisphere of one claimant
missing `N_i`, the open set `{⟨u, ŷ₁⟩ < 0 < ⟨u, ŷ₂⟩}` of that hemisphere misses it too. -/
private lemma aux_theta_lt_half {d : ℕ} (hd : 1 ≤ d) (C : Finset (E d)) {c : E d} (hc : c ∈ C)
    {b1 b2 : E d} (hb1 : b1 ∈ claimants C c) (hb2 : b2 ∈ claimants C c) (hne : b1 ≠ b2) :
    theta C c < 1 / 2 := by
  classical
  have hd1 : 1 ≤ d := hd
  have hb1c : b1 ≠ c := (Finset.mem_filter.1 hb1).2.2.1
  have hb2c : b2 ≠ c := (Finset.mem_filter.1 hb2).2.2.1
  set η1 := dir c b1
  set η2 := dir c b2
  have hη1 : ‖η1‖ = 1 := norm_dir hb1c
  have hη2 : ‖η2‖ = 1 := norm_dir hb2c
  have hη : η1 ≠ η2 := aux_dir_injOn hb1 hb2 hne
  set A := {u : sphere (0 : E d) 1 | ⟪(u : E d), b1 - c⟫ ≤ 0}
  set N := {u : sphere (0 : E d) 1 | (u : E d) ∈ normalCone C c}
  set O := {u : sphere (0 : E d) 1 | ⟪(u : E d), η1⟫ < 0} ∩
    {u : sphere (0 : E d) 1 | 0 < ⟪(u : E d), η2⟫}
  have hO : IsOpen O :=
    (isOpen_lt (continuous_subtype_val.inner continuous_const) continuous_const).inter
      (isOpen_lt continuous_const (continuous_subtype_val.inner continuous_const))
  -- a point of `O`
  set v := η2 - η1
  have hv : v ≠ 0 := sub_ne_zero.2 hη.symm
  have hin : ⟪η1, η2⟫ < 1 := by
    have h := norm_sub_sq_real η1 η2
    rw [hη1, hη2] at h
    have : 0 < ‖η1 - η2‖ := norm_pos_iff.2 (sub_ne_zero.2 hη)
    nlinarith
  have hvpos : 0 < ‖v‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hv)
  have hu0 : ‖v‖⁻¹ • v ∈ sphere (0 : E d) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
  have hOne : O.Nonempty := by
    refine ⟨⟨_, hu0⟩, ?_, ?_⟩
    · show ⟪‖v‖⁻¹ • v, η1⟫ < 0
      rw [inner_smul_left, RCLike.conj_to_real, inner_sub_left, real_inner_self_eq_norm_sq, hη1,
        real_inner_comm]
      nlinarith
    · show 0 < ⟪‖v‖⁻¹ • v, η2⟫
      rw [inner_smul_left, RCLike.conj_to_real, inner_sub_left, real_inner_self_eq_norm_sq, hη2]
      nlinarith
  have hOpos : 0 < (omega d).real O :=
    ENNReal.toReal_pos (omega_pos_of_isOpen hd1 hO hOne).ne' (measure_ne_top _ _)
  have hNA : N ∪ O ⊆ A := by
    rintro u (hu | ⟨hu1, _⟩)
    · have hu' : (u : E d) ∈ normalCone C c := hu
      rw [normalCone_eq_claimants C hc] at hu'
      exact hu' b1 hb1
    · exact (aux_inner_dir_nonpos hb1c _).1 (le_of_lt hu1)
  have hdisj : Disjoint N O := by
    rw [Set.disjoint_left]
    rintro u hu ⟨_, hu2⟩
    have hu' : (u : E d) ∈ normalCone C c := hu
    rw [normalCone_eq_claimants C hc] at hu'
    have : ⟪(u : E d), η2⟫ ≤ 0 := (aux_inner_dir_nonpos hb2c _).2 (hu' b2 hb2)
    exact absurd hu2 (not_lt.2 this)
  have hOm : MeasurableSet O := hO.measurableSet
  have hsum := measureReal_union (μ := omega d) hdisj hOm
  have hmono : (omega d).real (N ∪ O) ≤ (omega d).real A := measureReal_mono hNA
  have hA : (omega d).real A = 1 / 2 := aux_omega_halfspace hd1 (sub_ne_zero.2 hb1c)
  show (omega d).real N < 1 / 2
  linarith

/-- **Claimant lemma, last clause**: for `n ≥ 2`, `θ_i = ½ ⟺ m_i = 1` (`d ≥ 1`). -/
theorem theta_eq_half_iff {d : ℕ} (hd : 1 ≤ d) (C : Finset (E d)) {c : E d} (hc : c ∈ C)
    (hn : 2 ≤ C.card) : theta C c = 1 / 2 ↔ numClaimants C c = 1 := by
  classical
  constructor
  · intro h
    have h0 : numClaimants C c ≠ 0 := by
      rw [Ne, numClaimants_eq_zero_iff hd C hc]; omega
    by_contra h1
    have h2 : 1 < (claimants C c).card := by unfold numClaimants at h0 h1; omega
    obtain ⟨b1, hb1, b2, hb2, hne⟩ := Finset.one_lt_card.1 h2
    have := aux_theta_lt_half hd C hc hb1 hb2 hne
    linarith
  · exact aux_theta_eq_half_of_one hd C hc

/-! ### Recession cone = normal cone -/

/-- **Recession cone = normal cone**: `rec(H_i) = N_i`. -/
theorem recCone_voronoiCell {d : ℕ} (C : Finset (E d)) {c : E d} (hc : c ∈ C) :
    recCone (voronoiCell C c) = normalCone C c := by
  rw [aux_voronoiCell_eq_halfspaces, aux_recCone_halfspaces, normalCone_eq_of_generators]

/-- `H_i` is bounded iff `N_i = {0}` (a closed convex set is bounded iff its recession cone is
trivial). -/
theorem isBounded_voronoiCell_iff {d : ℕ} (C : Finset (E d)) {c : E d} (hc : c ∈ C) :
    Bornology.IsBounded (voronoiCell C c) ↔ normalCone C c = {0} := by
  have h0N : (0 : E d) ∈ normalCone C c := by
    rw [normalCone_eq_of_generators]; intro y _; rw [inner_zero_left]
  constructor
  · intro hB
    refine Set.eq_singleton_iff_unique_mem.2 ⟨h0N, fun u hu => ?_⟩
    have hrec : u ∈ recCone (voronoiCell C c) := by rw [recCone_voronoiCell C hc]; exact hu
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall c).1 hB
    by_contra hu0
    have hpos : 0 < ‖u‖ := norm_pos_iff.2 hu0
    set t := (|R| + 1) / ‖u‖ with ht
    have ht0 : 0 ≤ t := by positivity
    have := hR (hrec c (mem_voronoiCell_self C c) t ht0)
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0,
      ht, div_mul_cancel₀ _ hpos.ne'] at this
    linarith [le_abs_self R]
  · intro hN
    rw [Metric.isBounded_iff_subset_closedBall c]
    have hne : C.Nonempty := ⟨c, hc⟩
    by_cases hS : (sphere (0 : E d) 1).Nonempty
    · set φ : E d → ℝ := fun u => C.sup' hne (fun b => ⟪u, b - c⟫) with hφ
      have hφc : Continuous φ :=
        Continuous.finset_sup'_apply hne fun b _ => continuous_id.inner continuous_const
      obtain ⟨u0, hu0S, hmin⟩ := (isCompact_sphere (0 : E d) 1).exists_isMinOn hS
        hφc.continuousOn
      have hu00 : u0 ≠ 0 := by
        intro h; rw [h, mem_sphere_zero_iff_norm, norm_zero] at hu0S; exact zero_ne_one hu0S
      have hδ : 0 < φ u0 := by
        have hnot : u0 ∉ normalCone C c := by rw [hN]; exact hu00
        rw [normalCone_eq_of_generators, mem_ofPred_eq] at hnot
        push Not at hnot
        obtain ⟨b, hb, hbpos⟩ := hnot
        exact (Finset.lt_sup'_iff hne).2 ⟨b, hb, hbpos⟩
      set M := C.sup' hne (fun b => ‖b - c‖ ^ 2 / 2) with hM
      have hM0 : 0 ≤ M := Finset.le_sup'_of_le _ hc (by positivity)
      refine ⟨M / φ u0, fun x hx => ?_⟩
      rw [mem_closedBall, dist_eq_norm]
      by_cases hxc : x = c
      · rw [hxc, sub_self, norm_zero]; positivity
      have hxpos : 0 < ‖x - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hxc)
      have huS : ‖x - c‖⁻¹ • (x - c) ∈ sphere (0 : E d) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ hxpos.ne']
      have hle := isMinOn_iff.1 hmin _ huS
      obtain ⟨b, hb, hbeq⟩ := Finset.exists_mem_eq_sup' hne
        (fun b => ⟪‖x - c‖⁻¹ • (x - c), b - c⟫)
      have hφu : φ (‖x - c‖⁻¹ • (x - c)) = ⟪‖x - c‖⁻¹ • (x - c), b - c⟫ := hbeq
      rw [hφu, inner_smul_left, RCLike.conj_to_real] at hle
      have hxb := (mem_voronoiCell_iff C c x).1 hx b hb
      have hbM : ‖b - c‖ ^ 2 / 2 ≤ M := Finset.le_sup' (fun b => ‖b - c‖ ^ 2 / 2) hb
      rw [le_div_iff₀ hδ]
      have : φ u0 * ‖x - c‖ ≤ ⟪x - c, b - c⟫ := by
        have h := mul_le_mul_of_nonneg_right hle hxpos.le
        have e : ‖x - c‖⁻¹ * ⟪x - c, b - c⟫ * ‖x - c‖ = ⟪x - c, b - c⟫ := by
          field_simp
        linarith
      nlinarith
    · refine ⟨0, fun x _ => ?_⟩
      by_contra hxc
      rw [mem_closedBall, dist_le_zero] at hxc
      apply hS
      have hxpos : 0 < ‖x - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hxc)
      exact ⟨‖x - c‖⁻¹ • (x - c), by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv,
        norm_norm, inv_mul_cancel₀ hxpos.ne']⟩

/-! ### Flat ⟺ `0 ∈ conv` of the claimant directions -/

/-- **Gordan's alternative on the sphere**: for a finite set `D` of nonzero vectors, the cone
`{u : ⟨u, η⟩ ≤ 0 ∀ η ∈ D}` is `ω`-null iff `0 ∈ conv D`. (`0 ∈ conv D` puts the cone inside the
great subspheres `η^⊥`; `0 ∉ conv D` gives, by separation, a `w` with `⟨w, η⟩ < 0` on `D`,
hence an open piece of the cone.) -/
private lemma aux_theta_zero_iff {d : ℕ} (hd : 1 ≤ d) (D : Finset (E d)) (hD : ∀ η ∈ D, η ≠ 0)
    (N : Set (E d)) (hN : N = {u | ∀ η ∈ D, ⟪u, η⟫ ≤ 0}) :
    (omega d).real {u : sphere (0 : E d) 1 | (u : E d) ∈ N} = 0 ↔
      (0 : E d) ∈ convexHull ℝ (D : Set (E d)) := by
  subst hN
  constructor
  · intro h0
    by_contra hnot
    rcases D.eq_empty_or_nonempty with hDe | hDne
    · subst hDe
      have : {u : sphere (0 : E d) 1 |
          (u : E d) ∈ {u : E d | ∀ η ∈ (∅ : Finset (E d)), ⟪u, η⟫ ≤ 0}} = univ := by
        ext u; simp
      rw [this, measureReal_def, omega_univ hd] at h0
      simp at h0
    · obtain ⟨f, r, hf, hr⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
        (isCompact_convexHull D).isClosed hnot
      rw [map_zero] at hr
      set w := (InnerProductSpace.toDual ℝ (E d)).symm f
      have hw : ∀ η ∈ D, ⟪w, η⟫ < 0 := fun η hη => by
        rw [InnerProductSpace.toDual_symm_apply]
        have := hf η (subset_convexHull ℝ _ (Finset.mem_coe.2 hη))
        linarith
      have hw0 : w ≠ 0 := by
        obtain ⟨η, hη⟩ := hDne
        intro h; have := hw η hη; rw [h, inner_zero_left] at this; exact lt_irrefl _ this
      have hwpos : 0 < ‖w‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hw0)
      have hu0 : ‖w‖⁻¹ • w ∈ sphere (0 : E d) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.2 hw0)]
      set O : Set (sphere (0 : E d) 1) := ⋂ η ∈ D, {u | ⟪(u : E d), η⟫ < 0}
      have hO : IsOpen O := isOpen_biInter_finset fun η _ =>
        isOpen_lt (continuous_subtype_val.inner continuous_const) continuous_const
      have hOne : O.Nonempty := by
        refine ⟨⟨_, hu0⟩, mem_iInter₂.2 fun η hη => ?_⟩
        show ⟪‖w‖⁻¹ • w, η⟫ < 0
        rw [inner_smul_left, RCLike.conj_to_real]
        exact mul_neg_of_pos_of_neg hwpos (hw η hη)
      have hsub : O ⊆ {u : sphere (0 : E d) 1 |
          (u : E d) ∈ {u : E d | ∀ η ∈ D, ⟪u, η⟫ ≤ 0}} := fun u hu η hη =>
        (mem_iInter₂.1 hu η hη).le
      have hpos := (omega_pos_of_isOpen hd hO hOne).trans_le (measure_mono hsub)
      rw [measureReal_eq_zero_iff] at h0
      rw [h0] at hpos
      exact lt_irrefl _ hpos
  · intro h0
    have hsub : {u : sphere (0 : E d) 1 | (u : E d) ∈ {u : E d | ∀ η ∈ D, ⟪u, η⟫ ≤ 0}} ⊆
        ⋃ η ∈ D, {u : sphere (0 : E d) 1 | ⟪(u : E d), η⟫ = 0} := by
      intro u hu
      have hu' : ∀ η ∈ D, ⟪(u : E d), η⟫ ≤ 0 := hu
      by_contra hnot
      simp only [mem_iUnion, mem_ofPred_eq, not_exists] at hnot
      have hlt : ∀ η ∈ D, ⟪(u : E d), η⟫ < 0 := fun η hη =>
        lt_of_le_of_ne (hu' η hη) (hnot η hη)
      have hcvx : Convex ℝ {p : E d | ⟪(u : E d), p⟫ < 0} := by
        intro x hx y hy a b ha hb hab
        simp only [mem_ofPred_eq] at hx hy ⊢
        rw [inner_add_right, inner_smul_right, inner_smul_right]
        rcases eq_or_lt_of_le ha with ha0 | ha0
        · rw [← ha0, zero_add] at hab; rw [← ha0, hab]; linarith
        · nlinarith [mul_nonneg hb (neg_nonneg.2 hy.le)]
      have h00 : ⟪(u : E d), (0 : E d)⟫ < 0 :=
        convexHull_min (fun η hη => hlt η (Finset.mem_coe.1 hη)) hcvx h0
      rw [inner_zero_right] at h00
      exact lt_irrefl _ h00
    have hnull : omega d {u : sphere (0 : E d) 1 |
        (u : E d) ∈ {u : E d | ∀ η ∈ D, ⟪u, η⟫ ≤ 0}} = 0 :=
      measure_mono_null hsub ((measure_biUnion_null_iff D.countable_toSet).2
        fun η hη => omega_hyperplane_null (hD η hη))
    rw [measureReal_def, hnull, ENNReal.toReal_zero]

/-- **Flat criterion**, over the facet claimants: `θ_i = 0 ⟺ 0 ∈ conv{ŷ_j}` (Gordan's alternative;
`d ≥ 1`). For `n = 1` both sides are false (`θ = 1`, `conv ∅ = ∅`). -/
theorem theta_eq_zero_iff_claimants {d : ℕ} (hd : 1 ≤ d) (C : Finset (E d)) {c : E d}
    (hc : c ∈ C) :
    theta C c = 0 ↔ (0 : E d) ∈ convexHull ℝ (claimantDirs C c : Set (E d)) := by
  unfold theta
  refine aux_theta_zero_iff hd _ (fun η hη h0 => ?_) _ ?_
  · have := norm_claimantDirs_eq_one C c η hη
    rw [h0, norm_zero] at this; exact zero_ne_one this
  · rw [normalCone_eq_claimants C hc]
    ext u
    exact aux_claimants_iff_dirs C c u

/-- **Flat criterion**, over all centre directions (or any superset of
centre directions): `θ_i = 0 ⟺ 0 ∈ conv{(b − c)/|b − c| : b ∈ C ∖ {c}}`. -/
theorem theta_eq_zero_iff_centres {d : ℕ} (hd : 1 ≤ d) (C : Finset (E d)) {c : E d}
    (hc : c ∈ C) :
    theta C c = 0 ↔
      (0 : E d) ∈ convexHull ℝ (((C.erase c).image (dir c) : Finset (E d)) : Set (E d)) := by
  classical
  unfold theta
  refine aux_theta_zero_iff hd _ (fun η hη h0 => ?_) _ ?_
  · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hη
    have := norm_dir (Finset.ne_of_mem_erase hb)
    rw [h0, norm_zero] at this; exact zero_ne_one this
  · rw [normalCone_eq_of_generators]
    ext u
    simp only [mem_ofPred_eq]
    constructor
    · intro h η hη
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hη
      exact (aux_inner_dir_nonpos (Finset.ne_of_mem_erase hb) u).2
        (h b (Finset.mem_of_mem_erase hb))
    · intro h y hy
      by_cases hyc : y = c
      · rw [hyc, sub_self, inner_zero_right]
      · exact (aux_inner_dir_nonpos hyc u).1
          (h _ (Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨hyc, hy⟩)))

/-! ### Near separation -/

/-- The polynomial core of near separation: on `[2, 2√2]²`, `2L² + 2L′² − 8 ≤ 3LL′`, strictly when
`L′ < 2√2` (convexity in `L` reduces to the endpoints `L = 2` and `L = 2√2`). -/
private lemma aux_sep_poly {L L' : ℝ} (h2 : 2 ≤ L) (h2' : 2 ≤ L') (hL : L ≤ 2 * Real.sqrt 2)
    (hL' : L' ≤ 2 * Real.sqrt 2) :
    2 * L ^ 2 + 2 * L' ^ 2 - 8 ≤ 3 * L * L' ∧
      (L' < 2 * Real.sqrt 2 → 2 * L ^ 2 + 2 * L' ^ 2 - 8 < 3 * L * L') := by
  set s := Real.sqrt 2 with hsdef
  have hs : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg 2
  have hs1 : 1 < s := by nlinarith
  have hs3 : s < 3 / 2 := by nlinarith
  have key : (2 * s - 2) * (2 * L ^ 2 + 2 * L' ^ 2 - 3 * L * L' - 8)
      = (2 * s - L) * (2 * L' * (L' - 3)) + (L - 2) * (2 * ((L' - s) * (L' - 2 * s)))
        - 2 * (2 * s - 2) * ((L - 2) * (2 * s - L)) := by
    linear_combination (4 * L - 8) * hs
  have hA : 2 * L' * (L' - 3) < 0 := by nlinarith
  have hB : (L' - s) * (L' - 2 * s) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have hC : 0 ≤ (L - 2) * (2 * s - L) := mul_nonneg (by linarith) (by linarith)
  have hT1 : (2 * s - L) * (2 * L' * (L' - 3)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) hA.le
  have hT2 : (L - 2) * (2 * ((L' - s) * (L' - 2 * s))) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have hT3 : 0 ≤ 2 * (2 * s - 2) * ((L - 2) * (2 * s - L)) :=
    mul_nonneg (by linarith) hC
  have hpos : 0 < 2 * s - 2 := by linarith
  constructor
  · have : (2 * s - 2) * (2 * L ^ 2 + 2 * L' ^ 2 - 3 * L * L' - 8) ≤ 0 := by
      rw [key]; linarith
    have := nonpos_of_mul_nonpos_right this hpos
    linarith
  · intro hlt
    have hB' : (L' - s) * (L' - 2 * s) < 0 :=
      mul_neg_of_pos_of_neg (by linarith) (by linarith)
    have hT2' : (L - 2) * (2 * ((L' - s) * (L' - 2 * s))) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    have : (2 * s - 2) * (2 * L ^ 2 + 2 * L' ^ 2 - 3 * L * L' - 8) < 0 := by
      rw [key]
      rcases eq_or_lt_of_le hL with hLe | hLt
      · -- `L = 2√2`: the second term is strictly negative
        have : (L - 2) * (2 * ((L' - s) * (L' - 2 * s))) < 0 :=
          mul_neg_of_pos_of_neg (by linarith) (by linarith)
        linarith
      · have : (2 * s - L) * (2 * L' * (L' - 3)) < 0 :=
          mul_neg_of_pos_of_neg (by linarith) hA
        linarith
    have := (mul_neg_iff.1 this)
    rcases this with ⟨_, h⟩ | ⟨h, _⟩
    · linarith
    · linarith

/-- The cosine bound of near separation: `⟨b − c, b′ − c⟩/(|b − c||b′ − c|) ≤ 3/4`, strictly below
`2√2` in the second norm. -/
private lemma aux_sep_cos {d : ℕ} {C : Finset (E d)} (hC : IsPacking C) {c b b' : E d}
    (hb : b ∈ C) (hb' : b' ∈ C) (hbc : b ≠ c) (hb'c : b' ≠ c) (hbb' : b ≠ b') (hc : c ∈ C)
    (hL : dist b c ≤ 2 * Real.sqrt 2) (hL' : dist b' c ≤ 2 * Real.sqrt 2) :
    ⟪b - c, b' - c⟫ / (‖b - c‖ * ‖b' - c‖) ≤ 3 / 4 ∧
      (dist b' c < 2 * Real.sqrt 2 →
        ⟪b - c, b' - c⟫ / (‖b - c‖ * ‖b' - c‖) < 3 / 4) := by
  have h2 : 2 ≤ ‖b - c‖ := by rw [← dist_eq_norm]; exact hC b hb c hc hbc
  have h2' : 2 ≤ ‖b' - c‖ := by rw [← dist_eq_norm]; exact hC b' hb' c hc hb'c
  have hbb : 2 ≤ ‖(b - c) - (b' - c)‖ := by
    rw [sub_sub_sub_cancel_right, ← dist_eq_norm]; exact hC b hb b' hb' hbb'
  have hexp := norm_sub_sq_real (b - c) (b' - c)
  have h4 : 4 ≤ ‖(b - c) - (b' - c)‖ ^ 2 := by nlinarith
  rw [dist_eq_norm] at hL hL'
  obtain ⟨hp, hps⟩ := aux_sep_poly h2 h2' hL hL'
  have hpos : 0 < ‖b - c‖ * ‖b' - c‖ := by positivity
  constructor
  · rw [div_le_iff₀ hpos]; nlinarith
  · intro hlt
    rw [dist_eq_norm] at hlt
    have := hps hlt
    rw [div_lt_iff₀ hpos]; nlinarith


/-- **Near separation**: in a packing, two other centres at norms in `[2, 2√2]` make an angle
`≥ arccos(3/4)` at `c` (law of cosines: `cos ≤ (L² + L′² − 4)/(2LL′) ≤ 3/4`). -/
theorem near_separation {d : ℕ} {C : Finset (E d)} (hC : IsPacking C) {c b b' : E d} (hc : c ∈ C)
    (hb : b ∈ C) (hb' : b' ∈ C) (hbc : b ≠ c) (hb'c : b' ≠ c) (hbb' : b ≠ b')
    (hL : dist b c ≤ 2 * Real.sqrt 2) (hL' : dist b' c ≤ 2 * Real.sqrt 2) :
    Real.arccos (3 / 4) ≤ angle (b - c) (b' - c) := by
  unfold angle
  exact Real.arccos_le_arccos (aux_sep_cos hC hb hb' hbc hb'c hbb' hc hL hL').1

/-- **Near separation, strict form**: below `2√2` the separation is strictly `> arccos(3/4)`
(claimants at norms in `[2, 2√2)` are pairwise `> arccos(3/4)`). -/
theorem near_separation_strict {d : ℕ} {C : Finset (E d)} (hC : IsPacking C) {c b b' : E d}
    (hc : c ∈ C) (hb : b ∈ C) (hb' : b' ∈ C) (hbc : b ≠ c) (hb'c : b' ≠ c) (hbb' : b ≠ b')
    (hL : dist b c < 2 * Real.sqrt 2) (hL' : dist b' c < 2 * Real.sqrt 2) :
    Real.arccos (3 / 4) < angle (b - c) (b' - c) := by
  unfold angle
  exact Real.arccos_lt_arccos (abs_le.1 (abs_real_inner_div_norm_mul_norm_le_one _ _)).1
    ((aux_sep_cos hC hb hb' hbc hb'c hbb' hc hL.le hL'.le).2 hL') (by norm_num)

/-! ### Near centres are claimants -/

/-- **Near centres are claimants**: in a packing, a centre at distance `< 2√2` from `c` is a facet claimant of
`c`. Strict hypothesis (false at `= 2√2`). Proof: the
midpoint `m = (b + c)/2` satisfies `|m − z|² ≥ 4 − |b − c|²/4 > |b − c|²/4 = |m − c|²`
for every other centre `z` (parallelogram law with `|z − b|, |z − c| ≥ 2`), so a neighbourhood of
`m` inside the bisector lies in `H_c`, and the face is `(d − 1)`-dimensional. -/
theorem isFacetClaimant_of_near {d : ℕ} (hd : 1 ≤ d) {C : Finset (E d)} (hC : IsPacking C)
    {c b : E d} (hc : c ∈ C) (hb : b ∈ C) (hbc : b ≠ c) (hL : dist b c < 2 * Real.sqrt 2) :
    IsFacetClaimant C c b := by
  classical
  refine ⟨hb, hbc, ?_⟩
  set U : Set (E d) := ⋂ z ∈ (C.erase c).erase b, {x | dist x c < dist x z} with hUdef
  have hU : IsOpen U := isOpen_biInter_finset fun z _ =>
    isOpen_lt (continuous_id.dist continuous_const) (continuous_id.dist continuous_const)
  set y : E d := (1 / 2 : ℝ) • (c + b) with hydef
  have hyc : y - c = (1 / 2 : ℝ) • (b - c) := by rw [hydef]; module
  have hyb : y - b = (1 / 2 : ℝ) • (c - b) := by rw [hydef]; module
  have hy : y ∈ bisector c b := by
    show dist y c = dist y b
    rw [dist_eq_norm, dist_eq_norm, hyc, hyb, norm_smul, norm_smul, norm_sub_rev]
  have hyU : y ∈ U := by
    rw [hUdef, mem_iInter₂]
    intro z hz
    have hzb := Finset.ne_of_mem_erase hz
    have hz' := Finset.mem_erase.1 (Finset.mem_of_mem_erase hz)
    have hzc := hC z hz'.2 c hc hz'.1
    have hzb2 := hC z hz'.2 b hb hzb
    rw [mem_ofPred_eq]
    refine lt_of_pow_lt_pow_left₀ 2 dist_nonneg ?_
    rw [dist_eq_norm, dist_eq_norm, hyc, norm_smul]
    have hpar := parallelogram_law_with_norm ℝ (c - z) (b - z)
    have hyz : y - z = (1 / 2 : ℝ) • ((c - z) + (b - z)) := by rw [hydef]; module
    have hdiff : (c - z) - (b - z) = -(b - c) := by abel
    rw [hdiff, norm_neg] at hpar
    rw [hyz, norm_smul]
    rw [dist_eq_norm] at hzc hzb2 hL
    rw [norm_sub_rev] at hzc
    rw [norm_sub_rev] at hzb2
    have hL2 : ‖b - c‖ ^ 2 < 8 := by
      have h0 : 0 ≤ ‖b - c‖ := norm_nonneg _
      have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith
    simp only [one_div, norm_inv, Real.norm_ofNat]
    nlinarith [norm_nonneg (c - z), norm_nonneg (b - z)]
  refine aux_finrank_face hbc inter_subset_right hy hU hyU ?_
  rintro x ⟨hxU, hxB⟩
  refine ⟨fun z hz => ?_, hxB⟩
  by_cases hzc : z = c
  · rw [hzc]
  by_cases hzb : z = b
  · rw [hzb]; exact hxB.le
  have : z ∈ (C.erase c).erase b := Finset.mem_erase.2 ⟨hzb, Finset.mem_erase.2 ⟨hzc, hz⟩⟩
  exact (mem_iInter₂.1 hxU z this).le

/-- The near claimants are exactly the centres at distance in `[2, 2√2)` (near centres are claimants, plus packing),
so `k` counts near centres. -/
theorem nearClaimants_eq {d : ℕ} (hd : 1 ≤ d) {C : Finset (E d)} (hC : IsPacking C) {c : E d}
    (hc : c ∈ C) :
    nearClaimants C c = (C.erase c).filter (fun b => dist b c < 2 * Real.sqrt 2) := by
  classical
  ext b
  simp only [nearClaimants, claimants, Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨⟨_, h⟩, hL⟩
    exact ⟨⟨h.2.1, h.1⟩, hL⟩
  · rintro ⟨⟨hbc, hb⟩, hL⟩
    exact ⟨⟨hb, isFacetClaimant_of_near hd hC hc hb hbc hL⟩, hL⟩

/-! ### Circumradius -/

/-- **Circumradius**: a point at distance `r` from each of `n` points pairwise `≥ 2` apart has
`2(n − 1) ≤ n r²` (`Σ_{i<j} |x_i − x_j|² = n Σ|x_i − z|² − |Σ(x_i − z)|²`). So on two walls
(`n = 3`) `r ≥ 2/√3`, on three walls (`n = 4`) `r ≥ √(3/2)`. -/
theorem circumradius_bound {d : ℕ} (s : Finset (E d)) (hs : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 2 ≤ dist x y)
    (z : E d) (r : ℝ) (hr : ∀ x ∈ s, dist x z = r) :
    2 * ((s.card : ℝ) - 1) ≤ s.card * r ^ 2 := by
  classical
  have h1 : ∀ x ∈ s, ∀ y ∈ s, ‖x - y‖ ^ 2 = 2 * r ^ 2 - 2 * ⟪x - z, y - z⟫ := by
    intro x hx y hy
    rw [show x - y = (x - z) - (y - z) by abel, norm_sub_sq_real, ← dist_eq_norm,
      ← dist_eq_norm, hr x hx, hr y hy]
    ring
  have h2 : ∑ x ∈ s, ∑ y ∈ s, ⟪x - z, y - z⟫ = ‖∑ x ∈ s, (x - z)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp_rw [inner_sum]
  have h3 : ∀ x ∈ s, ∑ y ∈ s, ‖x - y‖ ^ 2 + 2 * ∑ y ∈ s, ⟪x - z, y - z⟫
      = s.card * (2 * r ^ 2) := by
    intro x hx
    calc _ = ∑ y ∈ s, (2 * r ^ 2) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun y hy => by rw [h1 x hx y hy]; ring
      _ = _ := by simp
  have h4 : ∑ x ∈ s, ∑ y ∈ s, ‖x - y‖ ^ 2 + 2 * ‖∑ x ∈ s, (x - z)‖ ^ 2
      = s.card * (s.card * (2 * r ^ 2)) := by
    rw [← h2, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_congr rfl h3]
    simp
  have h5 : ∀ x ∈ s, 4 * ((s.card : ℝ) - 1) ≤ ∑ y ∈ s, ‖x - y‖ ^ 2 := by
    intro x hx
    rw [← Finset.add_sum_erase s _ hx, sub_self, norm_zero]
    have hcard : ((s.erase x).card : ℝ) = s.card - 1 := by
      rw [Finset.card_erase_of_mem hx, Nat.cast_sub (Finset.card_pos.2 ⟨x, hx⟩)]
      simp
    have : ∑ y ∈ s.erase x, (4 : ℝ) ≤ ∑ y ∈ s.erase x, ‖x - y‖ ^ 2 := by
      refine Finset.sum_le_sum fun y hy => ?_
      have h := hs x hx y (Finset.mem_of_mem_erase hy) (Finset.ne_of_mem_erase hy).symm
      rw [dist_eq_norm] at h
      nlinarith
    simp only [Finset.sum_const, nsmul_eq_mul, hcard] at this
    norm_num
    linarith
  have h6 : (s.card : ℝ) * (4 * ((s.card : ℝ) - 1)) ≤ ∑ x ∈ s, ∑ y ∈ s, ‖x - y‖ ^ 2 := by
    have := Finset.sum_le_sum h5
    simpa [Finset.sum_const, nsmul_eq_mul] using this
  have h7 : 0 ≤ ‖∑ x ∈ s, (x - z)‖ ^ 2 := sq_nonneg _
  rcases Nat.eq_zero_or_pos s.card with h0 | hpos
  · rw [h0]; norm_num
  · have hn : (0 : ℝ) < s.card := by exact_mod_cast hpos
    nlinarith

/-! ### Confinement of non-spanning cells -/

/-- `W_i`, the span of the facet-claimant directions. -/
def claimantSpan {d : ℕ} (C : Finset (E d)) (c : E d) : Submodule ℝ (E d) :=
  Submodule.span ℝ (claimantDirs C c : Set (E d))

/-- **Confinement (i)**: every centre lies in `c_i + W_i` (a non-claimant direction is a
non-negative combination of claimant directions, claimant lemma (c)). -/
theorem sub_mem_claimantSpan {d : ℕ} (C : Finset (E d)) {c : E d} (hc : c ∈ C) {b : E d}
    (hb : b ∈ C) : b - c ∈ claimantSpan C c := by
  exact aux_sub_mem_span C hc hb

/-- **Confinement (ii)**: `H_i = (H_i ∩ L) × W_i^⊥` — the cell is invariant under translation by
`W_i^⊥`. -/
theorem voronoiCell_add_orthogonal {d : ℕ} (C : Finset (E d)) {c : E d} (hc : c ∈ C) (x : E d)
    {z : E d} (hz : z ∈ (claimantSpan C c)ᗮ) :
    x + z ∈ voronoiCell C c ↔ x ∈ voronoiCell C c := by
  rw [mem_voronoiCell_iff, mem_voronoiCell_iff]
  refine forall₂_congr fun b hb => ?_
  rw [show x + z - c = (x - c) + z by abel, inner_add_left,
    Submodule.inner_left_of_mem_orthogonal (sub_mem_claimantSpan C hc hb) hz, add_zero]

/-- **Confinement (iii)**: `D_i = {w + z : w ∈ H_i ∩ L, |z|² ≤ 1 − dist_L(w, conv C)²}` exactly
(for `w ∈ c_i + W_i`, `z ∈ W_i^⊥`; Pythagoras against the nearest point of `conv C ⊆ L`). -/
theorem mem_cellPiece_add_orthogonal {d : ℕ} (C : Finset (E d)) {c : E d} (hc : c ∈ C) {w : E d}
    (hw : w - c ∈ claimantSpan C c) {z : E d} (hz : z ∈ (claimantSpan C c)ᗮ) :
    w + z ∈ cellPiece C c ↔
      w ∈ voronoiCell C c ∧ ‖z‖ ^ 2 + infDist w (convexHull ℝ (C : Set (E d))) ^ 2 ≤ 1 := by
  set W := claimantSpan C c
  set K := convexHull ℝ (C : Set (E d))
  have hK : ∀ p ∈ K, p - c ∈ W := by
    intro p hp
    have hcvx : Convex ℝ {p : E d | p - c ∈ W} := by
      intro x hx y hy a b ha hb hab
      simp only [mem_ofPred_eq] at hx hy ⊢
      have : a • x + b • y - c = a • (x - c) + b • (y - c) := by
        rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
      rw [this]
      exact W.add_mem (W.smul_mem a hx) (W.smul_mem b hy)
    exact convexHull_min (fun y hy => sub_mem_claimantSpan C hc (Finset.mem_coe.1 hy)) hcvx hp
  have hpyth : ∀ p ∈ K, dist (w + z) p ^ 2 = ‖z‖ ^ 2 + dist w p ^ 2 := by
    intro p hp
    have hwp : w - p ∈ W := by
      rw [show w - p = (w - c) - (p - c) by abel]; exact W.sub_mem hw (hK p hp)
    rw [dist_eq_norm, dist_eq_norm, show w + z - p = (w - p) + z by abel, norm_add_sq_real,
      Submodule.inner_right_of_mem_orthogonal hwp hz]
    ring
  have hKc : IsCompact K := isCompact_convexHull C
  have hKne : K.Nonempty := ⟨c, subset_convexHull ℝ _ (Finset.mem_coe.2 hc)⟩
  have hkey : infDist (w + z) K ^ 2 = ‖z‖ ^ 2 + infDist w K ^ 2 := by
    obtain ⟨p0, hp0, hp0e⟩ := hKc.exists_infDist_eq_dist hKne w
    obtain ⟨p1, hp1, hp1e⟩ := hKc.exists_infDist_eq_dist hKne (w + z)
    apply le_antisymm
    · have h1 : infDist (w + z) K ≤ dist (w + z) p0 := infDist_le_dist_of_mem hp0
      have h2 := pow_le_pow_left₀ infDist_nonneg h1 2
      rw [hpyth p0 hp0, ← hp0e] at h2
      exact h2
    · have h1 : infDist w K ≤ dist w p1 := infDist_le_dist_of_mem hp1
      have h2 := pow_le_pow_left₀ infDist_nonneg h1 2
      rw [hp1e, hpyth p1 hp1]
      linarith
  unfold cellPiece
  rw [mem_inter_iff, voronoiCell_add_orthogonal C hc w hz, mem_hullBody_iff C ⟨c, hc⟩,
    ← sq_le_one_iff₀ infDist_nonneg, hkey]

end Sausage
