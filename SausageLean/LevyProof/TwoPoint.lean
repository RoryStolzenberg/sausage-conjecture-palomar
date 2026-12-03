module

public import SausageLean.LevyProof.MeasureFacts

@[expose] public section

/-!
# Lévy's inequality, layer 3: two-point symmetrisation

For a unit vector `n` let `σ` be
the reflection of `ℝ^d` in the hyperplane `n^⊥` (Mathlib's `Submodule.reflection`), acting on
the sphere `X d`. The **two-point symmetrisation** of `B ⊆ X d` towards the side `{⟨·, n⟩ ≥ 0}`
is

  `symm n B := ((B ∪ σ⁻¹B) ∩ {⟨·, n⟩ ≥ 0}) ∪ ((B ∩ σ⁻¹B) ∩ {⟨·, n⟩ ≤ 0})`:

a point on the non-negative side is kept if it or its mirror image is in `B`; a point on the
non-positive side is kept only if both are. Proved here, for closed/measurable `B`:
closedness, `ω(symm n B) = ω B`, the two-point lemma `(symm n B)_ε ⊆ symm n (B_ε)`, and the
gain inequality `ω(B ∩ C) + ω(gain) ≤ ω(symm n B ∩ C)` for a set `C` that `σ` maps into
itself from the non-positive side (an open cap centred on the non-negative side). These are
the three properties FLM's Appendix needs of a symmetrisation (their Lemmas 8.2, 8.3), with
two-point symmetrisation in place of spherical symmetrisation.
-/

open MeasureTheory Metric Set InnerProductGeometry Filter Topology
open scoped RealInnerProductSpace Real ENNReal

noncomputable section

namespace Sausage

namespace LevyProof

variable {d : ℕ}

/-! ### The reflection in `n^⊥`, on `ℝ^d` -/

/-- Reflection of `ℝ^d` in the hyperplane `n^⊥`. -/
def reflE (n : E d) : E d ≃ₗᵢ[ℝ] E d := Submodule.reflection (ℝ ∙ n)ᗮ

lemma reflE_apply {n : E d} (hn : ‖n‖ = 1) (v : E d) :
    reflE n v = v - (2 * ⟪n, v⟫) • n := by
  unfold reflE
  rw [Submodule.reflection_apply, Submodule.starProjection_orthogonal',
    sub_apply, one_apply_eq_self,
    Submodule.starProjection_unit_singleton ℝ hn, two_nsmul, mul_smul, two_smul]
  abel

lemma reflE_reflE (n : E d) (v : E d) : reflE n (reflE n v) = v :=
  Submodule.reflection_reflection _ v

lemma norm_reflE (n : E d) (v : E d) : ‖reflE n v‖ = ‖v‖ := (reflE n).norm_map v

lemma angle_reflE_reflE (n : E d) (v w : E d) : angle (reflE n v) (reflE n w) = angle v w :=
  (reflE n).toLinearIsometry.angle_map v w

lemma inner_reflE_right {n : E d} (hn : ‖n‖ = 1) (v w : E d) :
    ⟪v, reflE n w⟫ = ⟪v, w⟫ - 2 * ⟪v, n⟫ * ⟪w, n⟫ := by
  rw [reflE_apply hn, inner_sub_right, real_inner_smul_right, real_inner_comm w n]
  ring

lemma inner_reflE_n {n : E d} (hn : ‖n‖ = 1) (v : E d) : ⟪reflE n v, n⟫ = -⟪v, n⟫ := by
  rw [reflE_apply hn, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn,
    real_inner_comm n v]
  ring

/-- Reflecting a point on the same (closed) side of `n^⊥` as `v` can only increase the angle
from `v`: `⟨v, σw⟩ = ⟨v, w⟩ − 2⟨v, n⟩⟨w, n⟩`. -/
lemma angle_le_angle_reflE {n : E d} (hn : ‖n‖ = 1) {v w : E d} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (h : 0 ≤ ⟪v, n⟫ * ⟪w, n⟫) : angle v w ≤ angle v (reflE n w) := by
  unfold angle
  rw [norm_reflE, hv, hw, mul_one, div_one, div_one]
  apply Real.arccos_le_arccos
  rw [inner_reflE_right hn]
  linarith

/-- The reflection in the bisector of two distinct unit vectors swaps them. -/
lemma reflE_eq_of_unit {x y : E d} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : x ≠ y) :
    reflE (‖x - y‖⁻¹ • (x - y)) x = y := by
  have hne : ‖x - y‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hxy)
  have hn : ‖‖x - y‖⁻¹ • (x - y)‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hne]
  have h2 : ‖x - y‖ ^ 2 = 2 * (1 - ⟪x, y⟫) := by
    rw [norm_sub_sq_real, hx, hy]
    ring
  rw [reflE_apply hn, real_inner_smul_left, inner_sub_left, real_inner_self_eq_norm_sq, hx,
    real_inner_comm x y, smul_smul]
  have hs : 2 * (‖x - y‖⁻¹ * (1 ^ 2 - ⟪x, y⟫)) * ‖x - y‖⁻¹ = 1 := by
    field_simp
    nlinarith [h2]
  rw [hs, one_smul]
  abel

lemma norm_unit_sub {x y : E d} (hxy : x ≠ y) : ‖‖x - y‖⁻¹ • (x - y)‖ = 1 := by
  have hne : ‖x - y‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hxy)
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hne]

/-! ### The reflection on the sphere -/

/-- The reflection in `n^⊥`, restricted to the sphere. -/
def refl (n : E d) (u : X d) : X d := ⟨reflE n u, by simp⟩

@[simp] lemma coe_refl (n : E d) (u : X d) : (refl n u : E d) = reflE n u := rfl

@[simp] lemma refl_refl (n : E d) (u : X d) : refl n (refl n u) = u :=
  Subtype.ext (reflE_reflE n u)

lemma mem_preimage_refl {n : E d} {S : Set (X d)} {u : X d} :
    u ∈ refl n ⁻¹' S ↔ refl n u ∈ S := Iff.rfl

@[simp] lemma refl_preimage_preimage (n : E d) (S : Set (X d)) :
    refl n ⁻¹' (refl n ⁻¹' S) = S := by
  ext u
  simp

lemma continuous_refl (n : E d) : Continuous (refl n) :=
  ((reflE n).continuous.comp continuous_subtype_val).subtype_mk _

lemma isClosed_preimage_refl (n : E d) {S : Set (X d)} (hS : IsClosed S) :
    IsClosed (refl n ⁻¹' S) :=
  hS.preimage (continuous_refl n)

lemma measurableSet_preimage_refl (n : E d) {S : Set (X d)} (hS : MeasurableSet S) :
    MeasurableSet (refl n ⁻¹' S) :=
  (continuous_refl n).measurable hS

/-- `ω` is reflection invariant. -/
lemma omega_preimage_refl (n : E d) {S : Set (X d)} (hS : MeasurableSet S) :
    omega d (refl n ⁻¹' S) = omega d S :=
  omega_preimage_isometry (reflE n) hS

lemma dist_refl_refl (n : E d) (u v : X d) : dist (refl n u) (refl n v) = dist u v := by
  rw [Subtype.dist_eq, Subtype.dist_eq, coe_refl, coe_refl]
  exact (reflE n).dist_map u v

lemma angle_refl_refl (n : E d) (u v : X d) :
    angle (refl n u : E d) (refl n v) = angle (u : E d) v :=
  angle_reflE_reflE n u v

lemma refl_preimage_ball (n : E d) (x : X d) (δ : ℝ) :
    refl n ⁻¹' ball (refl n x) δ = ball x δ := by
  ext u
  simp only [mem_preimage, mem_ball, dist_refl_refl]

lemma inner_refl_n {n : E d} (hn : ‖n‖ = 1) (u : X d) :
    ⟪(refl n u : E d), n⟫ = -⟪(u : E d), n⟫ :=
  inner_reflE_n hn u

lemma angle_le_angle_refl {n : E d} (hn : ‖n‖ = 1) (u w : X d)
    (h : 0 ≤ ⟪(u : E d), n⟫ * ⟪(w : E d), n⟫) :
    angle (u : E d) w ≤ angle (u : E d) (refl n w) :=
  angle_le_angle_reflE hn (norm_coe u) (norm_coe w) h

/-- Angles to a reflected point, with the reflection moved to the other argument. -/
lemma angle_refl_left (n : E d) (u w : X d) :
    angle (refl n u : E d) w = angle (u : E d) (refl n w) := by
  conv_lhs => rw [← refl_refl n w]
  exact angle_refl_refl n u (refl n w)

/-! ### Half-spaces -/

/-- The closed half-sphere `{⟨·, n⟩ ≥ 0}`. -/
def plusClosed (n : E d) : Set (X d) := {u | 0 ≤ ⟪(u : E d), n⟫}
/-- The closed half-sphere `{⟨·, n⟩ ≤ 0}`. -/
def minusClosed (n : E d) : Set (X d) := {u | ⟪(u : E d), n⟫ ≤ 0}
/-- The open half-sphere `{⟨·, n⟩ > 0}`. -/
def plusOpen (n : E d) : Set (X d) := {u | 0 < ⟪(u : E d), n⟫}
/-- The open half-sphere `{⟨·, n⟩ < 0}`. -/
def minusOpen (n : E d) : Set (X d) := {u | ⟪(u : E d), n⟫ < 0}
/-- The great subsphere `{⟨·, n⟩ = 0}`. -/
def wall (n : E d) : Set (X d) := {u | ⟪(u : E d), n⟫ = 0}

@[simp] lemma mem_plusClosed {n : E d} {u : X d} : u ∈ plusClosed n ↔ 0 ≤ ⟪(u : E d), n⟫ :=
  Iff.rfl
@[simp] lemma mem_minusClosed {n : E d} {u : X d} : u ∈ minusClosed n ↔ ⟪(u : E d), n⟫ ≤ 0 :=
  Iff.rfl
@[simp] lemma mem_plusOpen {n : E d} {u : X d} : u ∈ plusOpen n ↔ 0 < ⟪(u : E d), n⟫ :=
  Iff.rfl
@[simp] lemma mem_minusOpen {n : E d} {u : X d} : u ∈ minusOpen n ↔ ⟪(u : E d), n⟫ < 0 :=
  Iff.rfl
@[simp] lemma mem_wall {n : E d} {u : X d} : u ∈ wall n ↔ ⟪(u : E d), n⟫ = 0 := Iff.rfl

lemma continuous_inner_n (n : E d) : Continuous fun u : X d => ⟪(u : E d), n⟫ :=
  continuous_subtype_val.inner continuous_const

lemma isClosed_plusClosed (n : E d) : IsClosed (plusClosed n) :=
  isClosed_le continuous_const (continuous_inner_n n)
lemma isClosed_minusClosed (n : E d) : IsClosed (minusClosed n) :=
  isClosed_le (continuous_inner_n n) continuous_const
lemma isOpen_plusOpen (n : E d) : IsOpen (plusOpen n) :=
  isOpen_lt continuous_const (continuous_inner_n n)
lemma isOpen_minusOpen (n : E d) : IsOpen (minusOpen n) :=
  isOpen_lt (continuous_inner_n n) continuous_const
lemma measurableSet_plusClosed (n : E d) : MeasurableSet (plusClosed n) :=
  (isClosed_plusClosed n).measurableSet
lemma measurableSet_minusClosed (n : E d) : MeasurableSet (minusClosed n) :=
  (isClosed_minusClosed n).measurableSet
lemma measurableSet_plusOpen (n : E d) : MeasurableSet (plusOpen n) :=
  (isOpen_plusOpen n).measurableSet
lemma measurableSet_minusOpen (n : E d) : MeasurableSet (minusOpen n) :=
  (isOpen_minusOpen n).measurableSet

/-- The wall is `ω`-null. -/
lemma omega_wall {n : E d} (hn : ‖n‖ = 1) : omega d (wall n) = 0 :=
  omega_hyperplane_null (norm_ne_zero_iff.1 (by rw [hn]; exact one_ne_zero))

/-! ### Two measure helpers -/

lemma omega_le_add_of_subset_union {s t t' : Set (X d)} (h : s ⊆ t ∪ t') :
    omega d s ≤ omega d t + omega d t' :=
  (measure_mono h).trans (measure_union_le _ _)

lemma omega_eq_of_subset_union_null {s t z : Set (X d)} (h1 : s ⊆ t ∪ z) (h2 : t ⊆ s)
    (hz : omega d z = 0) : omega d s = omega d t := by
  apply le_antisymm
  · calc omega d s ≤ omega d t + omega d z := omega_le_add_of_subset_union h1
      _ = omega d t := by rw [hz, add_zero]
  · exact measure_mono h2

/-! ### The symmetrisation -/

/-- Two-point symmetrisation of `B` with respect to `n^⊥`, towards `{⟨·, n⟩ ≥ 0}`. -/
def symm (n : E d) (B : Set (X d)) : Set (X d) :=
  ((B ∪ refl n ⁻¹' B) ∩ plusClosed n) ∪ ((B ∩ refl n ⁻¹' B) ∩ minusClosed n)

lemma isClosed_symm (n : E d) {B : Set (X d)} (hB : IsClosed B) : IsClosed (symm n B) :=
  ((hB.union (isClosed_preimage_refl n hB)).inter (isClosed_plusClosed n)).union
    ((hB.inter (isClosed_preimage_refl n hB)).inter (isClosed_minusClosed n))

lemma measurableSet_symm (n : E d) {B : Set (X d)} (hB : MeasurableSet B) :
    MeasurableSet (symm n B) :=
  ((hB.union (measurableSet_preimage_refl n hB)).inter (measurableSet_plusClosed n)).union
    ((hB.inter (measurableSet_preimage_refl n hB)).inter (measurableSet_minusClosed n))

lemma nonempty_symm {n : E d} (hn : ‖n‖ = 1) {B : Set (X d)} (hB : B.Nonempty) :
    (symm n B).Nonempty := by
  obtain ⟨b, hb⟩ := hB
  rcases le_or_gt 0 ⟪(b : E d), n⟫ with h | h
  · exact ⟨b, Or.inl ⟨Or.inl hb, h⟩⟩
  · refine ⟨refl n b, Or.inl ⟨Or.inr ?_, ?_⟩⟩
    · rw [mem_preimage_refl, refl_refl]
      exact hb
    · rw [mem_plusClosed, inner_refl_n hn]
      linarith

/-- The symmetrisation preserves `ω`. -/
lemma omega_symm {n : E d} (hn : ‖n‖ = 1) {B : Set (X d)} (hB : MeasurableSet B) :
    omega d (symm n B) = omega d B := by
  set σB := refl n ⁻¹' B with hσB
  have hσBm : MeasurableSet σB := measurableSet_preimage_refl n hB
  set S1 := (B ∪ σB) ∩ plusOpen n with hS1
  set S2 := (B ∩ σB) ∩ minusOpen n with hS2
  -- (a) `symm n B` and `S1 ∪ S2` differ by a subset of the null wall
  have ha : omega d (symm n B) = omega d (S1 ∪ S2) := by
    refine omega_eq_of_subset_union_null ?_ ?_ (omega_wall hn)
    · rintro u (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · rcases lt_or_eq_of_le (mem_plusClosed.1 h2) with h3 | h3
        · exact Or.inl (Or.inl ⟨h1, h3⟩)
        · exact Or.inr h3.symm
      · rcases lt_or_eq_of_le (mem_minusClosed.1 h2) with h3 | h3
        · exact Or.inl (Or.inr ⟨h1, h3⟩)
        · exact Or.inr h3
    · rintro u (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inl ⟨h1, (mem_plusOpen.1 h2).le⟩
      · exact Or.inr ⟨h1, (mem_minusOpen.1 h2).le⟩
  -- (b) `S1`, `S2` are disjoint
  have hb : omega d (S1 ∪ S2) = omega d S1 + omega d S2 := by
    refine measure_union ?_ ((hB.inter hσBm).inter (measurableSet_minusOpen n))
    rw [Set.disjoint_left]
    rintro u ⟨-, h1⟩ ⟨-, h2⟩
    exact absurd (mem_plusOpen.1 h1) (not_lt.2 (mem_minusOpen.1 h2).le)
  -- (c) `S1 = (B ∩ P) ∪ ((σB \ B) ∩ P)`
  have hc : omega d S1 = omega d (B ∩ plusOpen n) + omega d ((σB \ B) ∩ plusOpen n) := by
    rw [← measure_union]
    · congr 1
      ext u
      simp only [hS1, mem_inter_iff, mem_union, Set.mem_sdiff]
      tauto
    · rw [Set.disjoint_left]
      rintro u ⟨h1, -⟩ ⟨⟨-, h2⟩, -⟩
      exact h2 h1
    · exact (hσBm.diff hB).inter (measurableSet_plusOpen n)
  -- (d) `B ∩ N = ((B ∩ σB) ∩ N) ∪ ((B \ σB) ∩ N)`
  have hd : omega d (B ∩ minusOpen n) = omega d S2 + omega d ((B \ σB) ∩ minusOpen n) := by
    rw [← measure_union]
    · congr 1
      ext u
      simp only [hS2, mem_inter_iff, mem_union, Set.mem_sdiff]
      tauto
    · rw [Set.disjoint_left]
      rintro u ⟨⟨-, h1⟩, -⟩ ⟨⟨-, h2⟩, -⟩
      exact h2 h1
    · exact (hB.diff hσBm).inter (measurableSet_minusOpen n)
  -- (e) `(B \ σB) ∩ N = σ⁻¹((σB \ B) ∩ P)`
  have he : omega d ((B \ σB) ∩ minusOpen n) = omega d ((σB \ B) ∩ plusOpen n) := by
    rw [← omega_preimage_refl n ((hσBm.diff hB).inter (measurableSet_plusOpen n))]
    congr 1
    ext u
    simp only [mem_inter_iff, Set.mem_sdiff, mem_minusOpen, mem_plusOpen, hσB,
      mem_preimage, refl_refl, inner_refl_n hn]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨h1, h2⟩, by linarith⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨h1, h2⟩, by linarith⟩
  -- (f) `B = (B ∩ P) ∪ (B ∩ N)` up to the wall
  have hf : omega d B = omega d (B ∩ plusOpen n) + omega d (B ∩ minusOpen n) := by
    rw [← measure_union]
    · refine omega_eq_of_subset_union_null ?_ ?_ (omega_wall hn)
      · intro u hu
        rcases lt_trichotomy 0 ⟪(u : E d), n⟫ with h | h | h
        · exact Or.inl (Or.inl ⟨hu, h⟩)
        · exact Or.inr h.symm
        · exact Or.inl (Or.inr ⟨hu, h⟩)
      · rintro u (⟨h, -⟩ | ⟨h, -⟩) <;> exact h
    · rw [Set.disjoint_left]
      rintro u ⟨-, h1⟩ ⟨-, h2⟩
      exact absurd (mem_plusOpen.1 h1) (not_lt.2 (mem_minusOpen.1 h2).le)
    · exact hB.inter (measurableSet_minusOpen n)
  rw [ha, hb, hc, hf, hd, he]
  ring

/-- **The two-point lemma**: `(symm n B)_ε ⊆ symm n (B_ε)`. -/
lemma thick_symm_subset {n : E d} (hn : ‖n‖ = 1) (B : Set (X d)) (ε : ℝ) :
    thick (symm n B) ε ⊆ symm n (thick B ε) := by
  rintro v ⟨b, hb, hvb⟩
  have hσ : ∀ u w : X d, angle (u : E d) w ≤ ε → angle (refl n u : E d) (refl n w) ≤ ε :=
    fun u w h => by rwa [angle_refl_refl]
  rcases le_or_gt 0 ⟪(v : E d), n⟫ with hv | hv
  · -- `v` on the non-negative side: `v ∈ B_ε` or `σv ∈ B_ε`
    left
    refine ⟨?_, hv⟩
    have hb' : b ∈ B ∨ refl n b ∈ B := by
      rcases hb with ⟨h | h, -⟩ | ⟨⟨h1, -⟩, -⟩
      exacts [Or.inl h, Or.inr h, Or.inl h1]
    rcases hb' with h | h
    · exact Or.inl ⟨b, h, hvb⟩
    · exact Or.inr ⟨refl n b, h, hσ v b hvb⟩
  · -- `v` strictly on the negative side: both `v ∈ B_ε` and `σv ∈ B_ε`
    right
    refine ⟨?_, hv.le⟩
    rcases hb with ⟨hb1, hbP⟩ | ⟨⟨hb1, hb2⟩, -⟩
    · -- `b` on the non-negative side, so `σb` is on `v`'s side: `∠(v, σb) ≤ ∠(v, b) ≤ ε`
      have hsame : 0 ≤ ⟪(v : E d), n⟫ * ⟪(refl n b : E d), n⟫ := by
        rw [inner_refl_n hn]
        have := mem_plusClosed.1 hbP
        nlinarith
      have hvσb : angle (v : E d) (refl n b) ≤ ε := by
        have h := angle_le_angle_refl hn v (refl n b) hsame
        rw [refl_refl] at h
        exact h.trans hvb
      rcases hb1 with h | h
      · -- `b ∈ B`: `v` via `b`, and `σv` via `b` since `∠(σv, b) = ∠(v, σb) ≤ ε`
        refine ⟨⟨b, h, hvb⟩, ⟨b, h, ?_⟩⟩
        rw [angle_refl_left]
        exact hvσb
      · -- `σb ∈ B`: `v` via `σb`, and `σv` via `σb` since `∠(σv, σb) = ∠(v, b) ≤ ε`
        exact ⟨⟨refl n b, h, hvσb⟩, ⟨refl n b, h, hσ v b hvb⟩⟩
    · exact ⟨⟨b, hb1, hvb⟩, ⟨refl n b, hb2, hσ v b hvb⟩⟩

/-- Consequence for the measure of neighbourhoods: `ω((symm n B)_ε) ≤ ω(B_ε)`. -/
lemma omega_thick_symm_le {n : E d} (hn : ‖n‖ = 1) {B : Set (X d)} (hB : IsClosed B) (ε : ℝ) :
    omega d (thick (symm n B) ε) ≤ omega d (thick B ε) := by
  calc omega d (thick (symm n B) ε) ≤ omega d (symm n (thick B ε)) :=
        measure_mono (thick_symm_subset hn B ε)
    _ = omega d (thick B ε) := omega_symm hn (measurableSet_thick hB ε)

/-- **The gain inequality.** If `σ` maps `C ∩ {⟨·, n⟩ ≤ 0}` into `C`, then
`ω(B ∩ C) + ω(G) ≤ ω(symm n B ∩ C)` with the gain set
`G = ((σ⁻¹B \ B) ∩ C ∩ {⟨·, n⟩ > 0}) \ σ⁻¹C`: points moved into `C` by the symmetrisation whose
mirror images were outside `C`. -/
lemma omega_symm_inter_ge {n : E d} (hn : ‖n‖ = 1) {B C : Set (X d)} (hB : MeasurableSet B)
    (hC : MeasurableSet C) (hCσ : ∀ u : X d, ⟪(u : E d), n⟫ ≤ 0 → u ∈ C → refl n u ∈ C) :
    omega d (B ∩ C) + omega d (((refl n ⁻¹' B \ B) ∩ C ∩ plusOpen n) \ refl n ⁻¹' C)
      ≤ omega d (symm n B ∩ C) := by
  set σB := refl n ⁻¹' B with hσB
  set σC := refl n ⁻¹' C with hσC
  have hσBm : MeasurableSet σB := measurableSet_preimage_refl n hB
  have hσCm : MeasurableSet σC := measurableSet_preimage_refl n hC
  set T1 := B ∩ C ∩ plusClosed n with hT1
  set T2 := (B ∩ σB) ∩ C ∩ minusOpen n with hT2
  set Q := (σB \ B) ∩ C ∩ plusOpen n with hQ
  have hT2m : MeasurableSet T2 := ((hB.inter hσBm).inter hC).inter (measurableSet_minusOpen n)
  have hQm : MeasurableSet Q := ((hσBm.diff hB).inter hC).inter (measurableSet_plusOpen n)
  -- the three pieces sit inside `symm n B ∩ C` and are pairwise disjoint
  have hsub : T1 ∪ T2 ∪ Q ⊆ symm n B ∩ C := by
    rintro u ((⟨⟨h1, h2⟩, h3⟩ | ⟨⟨⟨h1, h1'⟩, h2⟩, h3⟩) | ⟨⟨⟨h1, -⟩, h2⟩, h3⟩)
    · exact ⟨Or.inl ⟨Or.inl h1, h3⟩, h2⟩
    · exact ⟨Or.inr ⟨⟨h1, h1'⟩, (mem_minusOpen.1 h3).le⟩, h2⟩
    · exact ⟨Or.inl ⟨Or.inr h1, (mem_plusOpen.1 h3).le⟩, h2⟩
  have hd12 : Disjoint T1 T2 := by
    rw [Set.disjoint_left]
    rintro u ⟨-, h1⟩ ⟨-, h2⟩
    exact absurd (mem_plusClosed.1 h1) (not_le.2 (mem_minusOpen.1 h2))
  have hd3 : Disjoint (T1 ∪ T2) Q := by
    rw [Set.disjoint_left]
    rintro u (⟨⟨h1, -⟩, -⟩ | ⟨-, h2⟩) ⟨⟨⟨-, h3⟩, -⟩, h4⟩
    · exact h3 h1
    · exact absurd (mem_plusOpen.1 h4) (not_lt.2 (mem_minusOpen.1 h2).le)
  have hsum : omega d T1 + omega d T2 + omega d Q ≤ omega d (symm n B ∩ C) := by
    rw [← measure_union hd12 hT2m, ← measure_union hd3 hQm]
    exact measure_mono hsub
  -- `B ∩ C ⊆ T1 ∪ (B ∩ C ∩ N)`
  have h1 : omega d (B ∩ C) ≤ omega d T1 + omega d (B ∩ C ∩ minusOpen n) := by
    apply omega_le_add_of_subset_union
    intro u hu
    rcases le_or_gt 0 ⟪(u : E d), n⟫ with h | h
    · exact Or.inl ⟨hu, h⟩
    · exact Or.inr ⟨hu, h⟩
  -- `B ∩ C ∩ N ⊆ T2 ∪ ((B \ σB) ∩ C ∩ N)`
  have h2 : omega d (B ∩ C ∩ minusOpen n)
      ≤ omega d T2 + omega d ((B \ σB) ∩ C ∩ minusOpen n) := by
    apply omega_le_add_of_subset_union
    rintro u ⟨⟨hB1, hC1⟩, hN⟩
    by_cases hσ : u ∈ σB
    · exact Or.inl ⟨⟨⟨hB1, hσ⟩, hC1⟩, hN⟩
    · exact Or.inr ⟨⟨⟨hB1, hσ⟩, hC1⟩, hN⟩
  -- `(B \ σB) ∩ C ∩ N = σ⁻¹((σB \ B) ∩ σC ∩ P)`
  have h3 : omega d ((B \ σB) ∩ C ∩ minusOpen n) = omega d ((σB \ B) ∩ σC ∩ plusOpen n) := by
    rw [← omega_preimage_refl n (((hσBm.diff hB).inter hσCm).inter (measurableSet_plusOpen n))]
    congr 1
    ext u
    simp only [mem_inter_iff, Set.mem_sdiff, mem_minusOpen, mem_plusOpen, hσB, hσC,
      mem_preimage, refl_refl, inner_refl_n hn]
    constructor
    · rintro ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩
      exact ⟨⟨⟨a1, a2⟩, a3⟩, by linarith⟩
    · rintro ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩
      exact ⟨⟨⟨a1, a2⟩, a3⟩, by linarith⟩
  -- `(σB \ B) ∩ σC ∩ P ⊆ Q ∩ σC` (a point of `P` whose mirror image is in `C` is in `C`)
  have h4 : omega d ((σB \ B) ∩ σC ∩ plusOpen n) ≤ omega d (Q ∩ σC) := by
    apply measure_mono
    rintro u ⟨⟨h1, h2⟩, h3⟩
    have huC : u ∈ C := by
      have := hCσ (refl n u) (by rw [inner_refl_n hn]; linarith [mem_plusOpen.1 h3]) h2
      rwa [refl_refl] at this
    exact ⟨⟨⟨h1, huC⟩, h3⟩, h2⟩
  have h5 : omega d (Q ∩ σC) + omega d (Q \ σC) = omega d Q := measure_inter_add_sdiff Q hσCm
  calc omega d (B ∩ C) + omega d (Q \ σC)
      ≤ (omega d T1 + omega d (B ∩ C ∩ minusOpen n)) + omega d (Q \ σC) := by gcongr
    _ ≤ (omega d T1 + (omega d T2 + omega d ((B \ σB) ∩ C ∩ minusOpen n))) + omega d (Q \ σC) := by
        gcongr
    _ = (omega d T1 + (omega d T2 + omega d ((σB \ B) ∩ σC ∩ plusOpen n))) + omega d (Q \ σC) := by
        rw [h3]
    _ ≤ (omega d T1 + (omega d T2 + omega d (Q ∩ σC))) + omega d (Q \ σC) := by gcongr
    _ = omega d T1 + omega d T2 + omega d Q := by rw [← h5]; ring
    _ ≤ omega d (symm n B ∩ C) := hsum

end LevyProof

end Sausage
