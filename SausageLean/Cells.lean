module

public import SausageLean.Basic

@[expose] public section

/-!
# Cells: `H_i`, `D_i`, `N_i`, `ω`, `θ_i`, `μ_i`, and the cell identity

The identity is stated for every nonempty finite
set of distinct centres, with no packing hypothesis — its two ingredients (Voronoi cells tile with
null overlaps; the normal fan covers the sphere with null overlaps) hold for any finite `C`.
Every "partition" is a partition up to a null set.
-/

open MeasureTheory Metric Set
open scoped Pointwise RealInnerProductSpace

noncomputable section

namespace Sausage

/-- The Voronoi cell `H_i` of the centre `c ∈ C`: `{x : |x − c| ≤ |x − b| ∀ b ∈ C}`.
MODELLING: Mathlib has no Voronoi cells (its `GeometryOfNumbers` lists them as a TODO). Defined
directly; closed cells, so neighbouring cells share their boundary (a null set). -/
def voronoiCell {d : ℕ} (C : Finset (E d)) (c : E d) : Set (E d) :=
  {x | ∀ b ∈ C, dist x c ≤ dist x b}

/-- `D_i = H_i ∩ (conv C ⊕ B)` — the only thing the paper calls a *cell*. -/
def cellPiece {d : ℕ} (C : Finset (E d)) (c : E d) : Set (E d) :=
  voronoiCell C c ∩ hullBody C

/-- The normal cone `N_i` of `conv C` at `c`, as a set of vectors:
`{u : ⟨u, y − c⟩ ≤ 0 ∀ y ∈ conv C}`.
MODELLING: Mathlib has no normal cone. Defined over the whole hull; testing only against
the points of `C` gives the same set (`normalCone_eq_of_generators`), which is the form the
proofs use (`N_i = {u : ⟨u, c_j − c_i⟩ ≤ 0 ∀ j}`). -/
def normalCone {d : ℕ} (C : Finset (E d)) (c : E d) : Set (E d) :=
  {u | ∀ y ∈ convexHull ℝ (C : Set (E d)), ⟪u, y - c⟫ ≤ 0}

/-- The recession cone of a set: `{u : x + t u ∈ S ∀ x ∈ S, t ≥ 0}`. MODELLING: Mathlib has no
recession cone; defined directly (the recession-cone lemma is `recCone (voronoiCell C c) = normalCone C c`). -/
def recCone {d : ℕ} (S : Set (E d)) : Set (E d) :=
  {u | ∀ x ∈ S, ∀ t : ℝ, 0 ≤ t → x + t • u ∈ S}

lemma normalCone_eq_of_generators {d : ℕ} (C : Finset (E d)) (c : E d) :
    normalCone C c = {u | ∀ y ∈ C, ⟪u, y - c⟫ ≤ 0} := by
  ext u
  simp only [normalCone, mem_ofPred_eq]
  constructor
  · intro h y hy
    exact h y (subset_convexHull ℝ _ (by exact_mod_cast hy))
  · intro h y hy
    have hcvx : Convex ℝ {y : E d | ⟪u, y - c⟫ ≤ 0} := by
      intro x hx z hz a b ha hb hab
      simp only [mem_ofPred_eq] at hx hz ⊢
      have : a • x + b • z - c = a • (x - c) + b • (z - c) := by
        rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
      rw [this, inner_add_right, inner_smul_right, inner_smul_right]
      nlinarith [mul_nonneg ha (neg_nonneg.2 hx), mul_nonneg hb (neg_nonneg.2 hz)]
    exact convexHull_min (fun y hy => h y (by exact_mod_cast hy)) hcvx hy

/-- Membership in a Voronoi cell, in the half-space form `⟨x − c, b − c⟩ ≤ |b − c|²/2`. -/
lemma mem_voronoiCell_iff {d : ℕ} (C : Finset (E d)) (c x : E d) :
    x ∈ voronoiCell C c ↔ ∀ b ∈ C, ⟪x - c, b - c⟫ ≤ ‖b - c‖ ^ 2 / 2 := by
  simp only [voronoiCell, mem_ofPred_eq]
  refine forall₂_congr fun b _ => ?_
  have key : ‖x - b‖ ^ 2 = ‖x - c‖ ^ 2 - 2 * ⟪x - c, b - c⟫ + ‖b - c‖ ^ 2 := by
    rw [show x - b = (x - c) - (b - c) by abel, norm_sub_sq_real]
  rw [dist_eq_norm, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), key]
  constructor <;> intro h <;> linarith

lemma convex_voronoiCell {d : ℕ} (C : Finset (E d)) (c : E d) :
    Convex ℝ (voronoiCell C c) := by
  intro x hx z hz a b ha hb hab
  rw [mem_voronoiCell_iff] at hx hz ⊢
  intro y hy
  have hx' := hx y hy
  have hz' := hz y hy
  have : a • x + b • z - c = a • (x - c) + b • (z - c) := by
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
  rw [this, inner_add_left, inner_smul_left, inner_smul_left]
  simp only [RCLike.conj_to_real]
  have h1 := mul_le_mul_of_nonneg_left hx' ha
  have h2 := mul_le_mul_of_nonneg_left hz' hb
  have : a * (‖y - c‖ ^ 2 / 2) + b * (‖y - c‖ ^ 2 / 2) = ‖y - c‖ ^ 2 / 2 := by
    rw [← add_mul, hab, one_mul]
  linarith

lemma isClosed_voronoiCell {d : ℕ} (C : Finset (E d)) (c : E d) :
    IsClosed (voronoiCell C c) := by
  have : voronoiCell C c = ⋂ b ∈ C, {x | dist x c ≤ dist x b} := by
    ext x; simp [voronoiCell]
  rw [this]
  exact isClosed_biInter fun b _ =>
    isClosed_le (continuous_id.dist continuous_const) (continuous_id.dist continuous_const)

lemma mem_voronoiCell_self {d : ℕ} (C : Finset (E d)) (c : E d) : c ∈ voronoiCell C c :=
  fun b _ => by simp

lemma convex_cellPiece {d : ℕ} (C : Finset (E d)) (c : E d) : Convex ℝ (cellPiece C c) :=
  (convex_voronoiCell C c).inter (convex_hullBody C)

lemma isCompact_cellPiece {d : ℕ} (C : Finset (E d)) (c : E d) : IsCompact (cellPiece C c) :=
  (isCompact_hullBody C).inter_left (isClosed_voronoiCell C c)

lemma mem_cellPiece_self {d : ℕ} (C : Finset (E d)) (c : E d) (hc : c ∈ C) :
    c ∈ cellPiece C c :=
  ⟨mem_voronoiCell_self C c, ⟨c, subset_convexHull ℝ _ (by exact_mod_cast hc), 0,
    mem_closedBall_self zero_le_one, by simp⟩⟩

/-- In a packing, the closed unit ball about a centre lies in its Voronoi cell. -/
lemma closedBall_subset_voronoiCell {d : ℕ} {C : Finset (E d)} (hC : IsPacking C) {c : E d}
    (hc : c ∈ C) : closedBall c 1 ⊆ voronoiCell C c := by
  intro x hx b hb
  rw [mem_closedBall] at hx
  by_cases hbc : b = c
  · rw [hbc]
  · have h2 := hC c hc b hb (Ne.symm hbc)
    have := dist_triangle c x b
    rw [dist_comm c x] at this
    linarith

/-- In a packing, the closed unit ball about a centre lies in its cell `D_i` (so
`ρ_i ≥ 1`). -/
lemma closedBall_subset_cellPiece {d : ℕ} {C : Finset (E d)} (hC : IsPacking C) {c : E d}
    (hc : c ∈ C) : closedBall c 1 ⊆ cellPiece C c := by
  intro x hx
  refine ⟨closedBall_subset_voronoiCell hC hc hx, ?_⟩
  refine ⟨c, subset_convexHull ℝ _ (by exact_mod_cast hc), x - c, ?_, by simp⟩
  simpa [dist_eq_norm] using hx

/-! ### The normalised surface measure `ω` and the solid angle `θ_i` -/

/-- The normalized surface measure `ω` on the unit sphere `S^{d−1}`.
MODELLING: Mathlib's `Measure.toSphere` is the cone measure (`toSphere s = d · vol((0,1)·s)`),
which for the Euclidean norm is the surface measure; it is normalized here to a probability
measure (`omega_univ`); Mathlib has no `IsProbabilityMeasure` instance for it. -/
def omega (d : ℕ) : Measure (sphere (0 : E d) 1) :=
  ((volume : Measure (E d)).toSphere univ)⁻¹ • (volume : Measure (E d)).toSphere

/-- `ω` is a probability measure (total mass 1) once `d ≥ 1`. -/
lemma omega_univ {d : ℕ} (hd : 1 ≤ d) : omega d univ = 1 := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have h0 : (volume : Measure (E d)).toSphere univ ≠ 0 :=
    Measure.measure_univ_ne_zero.2 (Measure.toSphere_ne_zero _)
  rw [omega, Measure.smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel h0 (measure_ne_top _ _)

instance omega_isFiniteMeasure (d : ℕ) : IsFiniteMeasure (omega d) := by
  unfold omega
  infer_instance

/-- `ω` is invariant under linear isometries (rotations and reflections) of `ℝ^d`: the
rotation-invariance FLM 1977 p. 56 uses to characterise it. Stated as the pushforward identity
for the map induced on the sphere. -/
theorem omega_map_linearIsometryEquiv {d : ℕ} (f : E d ≃ₗᵢ[ℝ] E d) :
    (omega d).map (fun u : sphere (0 : E d) 1 => (⟨f u, by simp⟩ : sphere (0 : E d) 1))
      = omega d := by
  set F : sphere (0 : E d) 1 → sphere (0 : E d) 1 := fun u => ⟨f u, by simp⟩ with hFdef
  have hF : Measurable F :=
    ((f.continuous.comp continuous_subtype_val).subtype_mk _).measurable
  have hset : ∀ s : Set (sphere (0 : E d) 1),
      Ioo (0 : ℝ) 1 • ((Subtype.val : sphere (0 : E d) 1 → E d) '' (F ⁻¹' s))
        = f ⁻¹' (Ioo (0 : ℝ) 1 • ((Subtype.val : sphere (0 : E d) 1 → E d) '' s)) := by
    intro s
    ext x
    simp only [Set.mem_preimage, Set.mem_smul, Set.mem_image]
    constructor
    · rintro ⟨r, hr, _, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨r, hr, _, ⟨_, hu, rfl⟩, by simp [hFdef]⟩
    · rintro ⟨r, hr, _, ⟨w, hw, rfl⟩, hx⟩
      refine ⟨r, hr, _, ⟨⟨f.symm w, by simp⟩, ?_, rfl⟩, ?_⟩
      · convert hw using 1
        ext
        simp [hFdef]
      · apply f.injective
        rw [map_smul, f.apply_symm_apply, hx]
  have hmap : ((volume : Measure (E d)).toSphere).map F = (volume : Measure (E d)).toSphere := by
    ext s hs
    rw [Measure.map_apply hF hs, Measure.toSphere_apply' _ (hF hs), Measure.toSphere_apply' _ hs,
      hset s, f.measurePreserving.measure_preimage_emb f.toHomeomorph.measurableEmbedding]
  rw [omega, Measure.map_smul, hmap]
  exact hF.aemeasurable

/-- A great subsphere `{u : ⟨u, v⟩ = 0}`, `v ≠ 0`, is `ω`-null (the overlaps of the normal
fan on the sphere are null). -/
theorem omega_hyperplane_null {d : ℕ} {v : E d} (hv : v ≠ 0) :
    omega d {u | ⟪(u : E d), v⟫ = 0} = 0 := by
  have hS : MeasurableSet {u : sphere (0 : E d) 1 | ⟪(u : E d), v⟫ = 0} :=
    (isClosed_eq (continuous_subtype_val.inner continuous_const) continuous_const).measurableSet
  rw [omega, Measure.smul_apply, Measure.toSphere_apply' _ hS]
  have h0 : volume (Ioo (0 : ℝ) 1 • ((Subtype.val : sphere (0 : E d) 1 → E d) '' {u : sphere (0 : E d) 1 | ⟪(u : E d), v⟫ = 0}))
      = 0 := by
    refine measure_mono_null ?_
      (Measure.addHaar_submodule volume (LinearMap.ker (innerₛₗ ℝ v)) ?_)
    · intro x hx
      obtain ⟨r, -, y, ⟨u, hu, rfl⟩, rfl⟩ := Set.mem_smul.1 hx
      simp only [SetLike.mem_coe, LinearMap.mem_ker, innerₛₗ_apply_apply]
      rw [inner_smul_right, real_inner_comm]
      simp only [mem_ofPred_eq] at hu
      simp [hu]
    · intro h
      have hm : v ∈ LinearMap.ker (innerₛₗ ℝ v) := h ▸ Submodule.mem_top
      simp only [LinearMap.mem_ker, innerₛₗ_apply_apply, inner_self_eq_zero] at hm
      exact hv hm
  rw [h0]
  simp

/-- A nonempty open subset of the sphere has positive `ω`-measure (`d ≥ 1`). -/
theorem omega_pos_of_isOpen {d : ℕ} (hd : 1 ≤ d) {s : Set (sphere (0 : E d) 1)}
    (hs : IsOpen s) (hne : s.Nonempty) : 0 < omega d s := by
  rw [omega, Measure.smul_apply, smul_eq_mul]
  exact ENNReal.mul_pos (ENNReal.inv_ne_zero.2 (measure_ne_top _ _)) (hs.measure_pos _ hne).ne'

/-- `θ_i`, the normalized solid angle of the normal cone: `ω{u ∈ S^{d−1} : u ∈ N_i}`. -/
def theta {d : ℕ} (C : Finset (E d)) (c : E d) : ℝ :=
  (omega d).real {u | (u : E d) ∈ normalCone C c}

/-- `μ_i := (2 − K_d) θ_i + V(D_i)/κ_{d−1} − 2`. -/
def mu {d : ℕ} (C : Finset (E d)) (c : E d) : ℝ :=
  (2 - K d) * theta C c + volume.real (cellPiece C c) / kappa (d - 1) - 2

/-! ### The two tiling facts and the cell identity -/

/-- Two distinct Voronoi cells of centres `b, c ∈ C` meet inside the perpendicular bisector of
`b` and `c`, an affine hyperplane, hence in a null set. (The membership hypotheses are needed:
for `C = ∅` every Voronoi cell is all of `ℝ^d`.) -/
private lemma aux_voronoi_inter_null {d : ℕ} (C : Finset (E d)) {b c : E d} (hb : b ∈ C)
    (hc : c ∈ C) (hbc : b ≠ c) : volume (voronoiCell C b ∩ voronoiCell C c) = 0 := by
  refine measure_mono_null (t := (AffineSubspace.perpBisector b c : Set (E d))) ?_
    (Measure.addHaar_affineSubspace _ _ ?_)
  · rintro x ⟨hxb, hxc⟩
    rw [SetLike.mem_coe, AffineSubspace.mem_perpBisector_iff_dist_eq]
    exact le_antisymm (hxb c hc) (hxc b hb)
  · rwa [Ne, AffineSubspace.perpBisector_eq_top]

/-- Two distinct Voronoi cells meet in a null set (they meet inside the bisector hyperplane,
`Measure.addHaar_affineSubspace`). -/
theorem volume_voronoiCell_inter_null {d : ℕ} (C : Finset (E d)) {b c : E d} (hb : b ∈ C)
    (hc : c ∈ C) (hbc : b ≠ c) :
    volume (voronoiCell C b ∩ voronoiCell C c) = 0 :=
  -- The hypotheses `b ∈ C`, `c ∈ C` are needed; without them the statement is
  -- False (`C = ∅`: every cell is `univ`; `C = {c}`, `b ∉ C`: the
  -- intersection is a half-space).
  aux_voronoi_inter_null C hb hc hbc

/-- The Voronoi cells of a nonempty finite `C` cover `ℝ^d` (a nearest centre exists). -/
theorem iUnion_voronoiCell {d : ℕ} (C : Finset (E d)) (hn : C.Nonempty) :
    ⋃ c ∈ C, voronoiCell C c = univ := by
  refine eq_univ_of_forall fun x => ?_
  obtain ⟨c, hc, hmin⟩ := C.exists_min_image (dist x) hn
  exact mem_biUnion hc fun b hb => hmin b hb

/-- The Voronoi pieces of the parallel body add up to it (closed cells overlap in a null set).
The cell identity's ingredient (ii). Stated for every finite `C` (empty `C` gives `0 = 0`). -/
theorem sum_volume_cellPiece {d : ℕ} (C : Finset (E d)) :
    ∑ c ∈ C, volume.real (cellPiece C c) = volume.real (hullBody C) := by
  rcases C.eq_empty_or_nonempty with rfl | hn
  · simp [hullBody]
  have hU : ⋃ c ∈ C, cellPiece C c = hullBody C := by
    simp only [cellPiece, ← iUnion₂_inter, iUnion_voronoiCell C hn, univ_inter]
  rw [← hU, measureReal_biUnion_finset₀ (f := cellPiece C)
    (fun b hb c hc hbc => measure_mono_null
      (inter_subset_inter inter_subset_left inter_subset_left)
      (aux_voronoi_inter_null C hb hc hbc))
    (fun b _ => (isCompact_cellPiece C b).isClosed.measurableSet.nullMeasurableSet)
    (fun b _ => (isCompact_cellPiece C b).measure_lt_top.ne)]

/-- Two distinct normal cones meet in a great subsphere, which is `ω`-null. -/
theorem omega_normalCone_inter_null {d : ℕ} (C : Finset (E d)) {b c : E d} (hb : b ∈ C)
    (hc : c ∈ C) (hbc : b ≠ c) :
    omega d {u | (u : E d) ∈ normalCone C b ∧ (u : E d) ∈ normalCone C c} = 0 := by
  refine measure_mono_null ?_ (omega_hyperplane_null (sub_ne_zero.2 hbc))
  rintro u ⟨hub, huc⟩
  have hub' : ∀ y ∈ convexHull ℝ (C : Set (E d)), ⟪(u : E d), y - b⟫ ≤ 0 := hub
  have huc' : ∀ y ∈ convexHull ℝ (C : Set (E d)), ⟪(u : E d), y - c⟫ ≤ 0 := huc
  have h1 := hub' c (subset_convexHull ℝ _ (by exact_mod_cast hc))
  have h2 := huc' b (subset_convexHull ℝ _ (by exact_mod_cast hb))
  have h3 : ⟪(u : E d), c - b⟫ = -⟪(u : E d), b - c⟫ := by rw [← inner_neg_right, neg_sub]
  show ⟪(u : E d), b - c⟫ = 0
  linarith

/-- Every direction lies in some normal cone (the linear functional `⟨u, ·⟩` attains its maximum
on the finite set `C`). -/
theorem exists_mem_normalCone {d : ℕ} (C : Finset (E d)) (hn : C.Nonempty) (u : E d) :
    ∃ c ∈ C, u ∈ normalCone C c := by
  obtain ⟨c, hc, hmax⟩ := C.exists_max_image (fun y => ⟪u, y⟫) hn
  refine ⟨c, hc, ?_⟩
  rw [normalCone_eq_of_generators]
  intro y hy
  rw [inner_sub_right]
  linarith [hmax y hy]

/-- The normal cones of `conv C` at the points of `C` have solid angles summing to 1 (the normal
fan of a polytope covers `S^{d−1}`, overlapping in a null set; non-vertex points contribute 0).
The cell identity's ingredient (i). -/
theorem sum_theta {d : ℕ} (hd : 1 ≤ d) (C : Finset (E d)) (hn : C.Nonempty) :
    ∑ c ∈ C, theta C c = 1 := by
  have hmeas : ∀ c, MeasurableSet {u : sphere (0 : E d) 1 | (u : E d) ∈ normalCone C c} := by
    intro c
    have hcl : IsClosed (normalCone C c) := by
      have : normalCone C c = ⋂ y ∈ C, {u : E d | ⟪u, y - c⟫ ≤ 0} := by
        rw [normalCone_eq_of_generators]; ext; simp
      rw [this]
      exact isClosed_biInter fun y _ =>
        isClosed_le (continuous_id.inner continuous_const) continuous_const
    exact (hcl.preimage continuous_subtype_val).measurableSet
  have hU : ⋃ c ∈ C, {u : sphere (0 : E d) 1 | (u : E d) ∈ normalCone C c} = univ :=
    eq_univ_of_forall fun u => by
      obtain ⟨c, hc, h⟩ := exists_mem_normalCone C hn u
      exact mem_biUnion hc h
  unfold theta
  rw [← measureReal_biUnion_finset₀ (μ := omega d) ?_ (fun c _ => (hmeas c).nullMeasurableSet)
    (fun c _ => measure_ne_top _ _), hU, measureReal_def, omega_univ hd, ENNReal.toReal_one]
  intro b hb c hc hbc
  exact omega_normalCone_inter_null C hb hc hbc

/-- **The cell identity.** `V(conv C ⊕ B) − [2(n−1)κ_{d−1} + κ_d] = κ_{d−1} Σ μ_i`.
No packing hypothesis is needed: the identity
holds for every nonempty finite set of distinct centres. This proof is complete modulo
`sum_volume_cellPiece` and `sum_theta`. -/
theorem cell_identity {d : ℕ} (hd : 1 ≤ d) (C : Finset (E d)) (hn : C.Nonempty) :
    volume.real (hullBody C) - sausageBound d C.card = kappa (d - 1) * ∑ c ∈ C, mu C c := by
  have hk : kappa (d - 1) ≠ 0 := (kappa_pos _).ne'
  have hK : kappa (d - 1) * K d = kappa d := by
    unfold K; field_simp
  simp only [mu, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_div, sum_volume_cellPiece, sum_theta hd C hn, Finset.sum_const, nsmul_eq_mul,
    sausageBound]
  field_simp
  linear_combination hK

/-- Step 0 of the argument: `μ_i ≥ 0` at every cell implies the sausage inequality. -/
theorem sausage_inequality_of_mu_nonneg {d : ℕ} (hd : 1 ≤ d) (C : Finset (E d))
    (hn : C.Nonempty) (hμ : ∀ c ∈ C, 0 ≤ mu C c) :
    sausageBound d C.card ≤ volume.real (hullBody C) := by
  have h := cell_identity hd C hn
  have : 0 ≤ kappa (d - 1) * ∑ c ∈ C, mu C c :=
    mul_nonneg (kappa_pos _).le (Finset.sum_nonneg hμ)
  linarith

/-- **Equality descends**, the half that needs only the identity: when
`μ_i ≥ 0` at every cell, equality in the sausage inequality holds iff every `μ_i = 0`. -/
theorem equality_iff_mu_eq_zero {d : ℕ} (hd : 1 ≤ d) (C : Finset (E d))
    (hn : C.Nonempty) (hμ : ∀ c ∈ C, 0 ≤ mu C c) :
    volume.real (hullBody C) = sausageBound d C.card ↔ ∀ c ∈ C, mu C c = 0 := by
  have h := cell_identity hd C hn
  have hk : 0 < kappa (d - 1) := kappa_pos _
  constructor
  · intro heq
    have hsum : ∑ c ∈ C, mu C c = 0 := by
      have : kappa (d - 1) * ∑ c ∈ C, mu C c = 0 := by linarith
      rcases mul_eq_zero.1 this with h0 | h0
      · exact absurd h0 hk.ne'
      · exact h0
    exact (Finset.sum_eq_zero_iff_of_nonneg hμ).1 hsum
  · intro hz
    have : ∑ c ∈ C, mu C c = 0 := Finset.sum_eq_zero hz
    rw [this] at h
    linarith

end Sausage
