module

public import SausageLean.LevyDefs

@[expose] public section

/-!
# Lévy's inequality, layer 1: the angular metric on the sphere subtype

Facts about `∠` on
`X d := sphere (0 : E d) 1` and about the angular neighbourhoods `thick A ε` of `Levy.lean`:
chord-vs-angle bounds, continuity of `∠`, closedness of `thick`, the attained infimum
`∠(x, A)`, the intersection identity `⋂_{η > ε} A_η = A_ε`, and the passage from the
Hausdorff (chordal) distance to angular neighbourhoods. Nothing here uses the measure.
-/

open Metric Set InnerProductGeometry Filter Topology
open scoped RealInnerProductSpace Real

noncomputable section

namespace Sausage

namespace LevyProof

variable {d : ℕ}

/-- The unit sphere `S^{d−1}` as a type (a compact metric space in the chordal metric). -/
abbrev X (d : ℕ) := sphere (0 : E d) 1

lemma norm_coe (u : X d) : ‖(u : E d)‖ = 1 := mem_sphere_zero_iff_norm.1 u.2

lemma coe_ne_zero (u : X d) : (u : E d) ≠ 0 := by
  intro h
  have := norm_coe u
  rw [h, norm_zero] at this
  exact zero_ne_one this

/-! ### Chord versus angle -/

/-- The chord: `dist(u, v)² = 2 − 2 cos ∠(u, v)` on the unit sphere (law of cosines). -/
lemma dist_sq_eq (u v : X d) : dist u v ^ 2 = 2 - 2 * Real.cos (angle (u : E d) v) := by
  rw [Subtype.dist_eq, dist_eq_norm, sq,
    norm_sub_sq_eq_norm_sq_add_norm_sq_sub_two_mul_norm_mul_norm_mul_cos_angle, norm_coe, norm_coe]
  ring

/-- The chord is at most the angle. -/
lemma dist_le_angle (u v : X d) : dist u v ≤ angle (u : E d) v := by
  have h := dist_sq_eq u v
  have hc := Real.one_sub_sq_div_two_le_cos (x := angle (u : E d) v)
  have h0 : 0 ≤ dist u v := dist_nonneg
  have h1 := angle_nonneg (u : E d) v
  have hsq : dist u v ^ 2 ≤ angle (u : E d) v ^ 2 := by nlinarith
  exact (pow_le_pow_iff_left₀ h0 h1 two_ne_zero).1 hsq

/-- The angle is at most `π/2` times the chord (Jordan's inequality `sin t ≥ 2t/π`). -/
lemma angle_le_mul_dist (u v : X d) : angle (u : E d) v ≤ π / 2 * dist u v := by
  set θ := angle (u : E d) v with hθ
  have hθ0 : 0 ≤ θ := angle_nonneg (u : E d) v
  have hθπ : θ ≤ π := angle_le_pi (u : E d) v
  have hπ := Real.pi_pos
  have hs : 2 / π * (θ / 2) ≤ Real.sin (θ / 2) := Real.mul_le_sin (by linarith) (by linarith)
  have hs0 : 0 ≤ Real.sin (θ / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have h2 := Real.cos_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h2
    rw [h2]
    linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  have hd : dist u v = 2 * Real.sin (θ / 2) := by
    have h := dist_sq_eq u v
    rw [← hθ, hcos] at h
    have h2 : dist u v ^ 2 = (2 * Real.sin (θ / 2)) ^ 2 := by rw [h]; ring
    exact (pow_left_inj₀ dist_nonneg (by linarith) two_ne_zero).1 h2
  rw [hd]
  have h3 : π * (2 / π * (θ / 2)) = θ := by field_simp
  nlinarith [mul_le_mul_of_nonneg_left hs hπ.le]

/-! ### Continuity of the angle on the sphere -/

lemma continuous_angle_prod :
    Continuous fun p : X d × X d => angle (p.1 : E d) (p.2 : E d) := by
  rw [continuous_iff_continuousAt]
  intro p
  have h : ContinuousAt (fun q : E d × E d => angle q.1 q.2) ((p.1 : E d), (p.2 : E d)) :=
    continuousAt_angle (coe_ne_zero p.1) (coe_ne_zero p.2)
  have hf : Continuous fun p : X d × X d => ((p.1 : E d), (p.2 : E d)) :=
    continuous_subtype_val.fst'.prodMk continuous_subtype_val.snd'
  exact ContinuousAt.comp (f := fun p : X d × X d => ((p.1 : E d), (p.2 : E d))) h hf.continuousAt

lemma continuous_angle_left (v : X d) : Continuous fun u : X d => angle (u : E d) v := by
  rw [continuous_iff_continuousAt]
  intro u
  have h : ContinuousAt (fun q : E d × E d => angle q.1 q.2) ((u : E d), (v : E d)) :=
    continuousAt_angle (coe_ne_zero u) (coe_ne_zero v)
  have hf : Continuous fun u : X d => ((u : E d), (v : E d)) :=
    continuous_subtype_val.prodMk continuous_const
  exact ContinuousAt.comp (f := fun u : X d => ((u : E d), (v : E d))) h hf.continuousAt

lemma continuous_angle_right (u : X d) : Continuous fun v : X d => angle (u : E d) v := by
  rw [continuous_iff_continuousAt]
  intro v
  have h : ContinuousAt (fun q : E d × E d => angle q.1 q.2) ((u : E d), (v : E d)) :=
    continuousAt_angle (coe_ne_zero u) (coe_ne_zero v)
  have hf : Continuous fun v : X d => ((u : E d), (v : E d)) :=
    continuous_const.prodMk continuous_subtype_val
  exact ContinuousAt.comp (f := fun v : X d => ((u : E d), (v : E d))) h hf.continuousAt

/-! ### Angular neighbourhoods `thick` -/

lemma thick_mono {A B : Set (X d)} (h : A ⊆ B) {ε η : ℝ} (hε : ε ≤ η) :
    thick A ε ⊆ thick B η :=
  fun _ ⟨a, ha, hx⟩ => ⟨a, h ha, hx.trans hε⟩

lemma subset_thick (A : Set (X d)) {ε : ℝ} (hε : 0 ≤ ε) : A ⊆ thick A ε :=
  fun a ha => ⟨a, ha, by rw [angle_self (coe_ne_zero a)]; exact hε⟩

/-- Iterated neighbourhoods: `(A_ε)_η ⊆ A_{ε+η}` (triangle inequality for `∠`). -/
lemma thick_thick_subset (A : Set (X d)) (ε η : ℝ) :
    thick (thick A ε) η ⊆ thick A (ε + η) := by
  rintro x ⟨y, ⟨a, ha, hya⟩, hxy⟩
  exact ⟨a, ha, (angle_le_angle_add_angle (x : E d) y a).trans (by linarith)⟩

/-- `A_0 = A` (two unit vectors at angle `0` coincide). -/
lemma thick_zero (A : Set (X d)) : thick A 0 = A := by
  apply Subset.antisymm
  · rintro x ⟨a, ha, h⟩
    have : dist x a ≤ 0 := (dist_le_angle x a).trans h
    rw [dist_le_zero.1 this]
    exact ha
  · exact subset_thick A le_rfl

@[simp] lemma thick_empty (ε : ℝ) : thick (∅ : Set (X d)) ε = ∅ := by
  ext x
  simp [thick]

lemma thick_nonempty {A : Set (X d)} (hne : A.Nonempty) {ε : ℝ} (hε : 0 ≤ ε) :
    (thick A ε).Nonempty :=
  hne.mono (subset_thick A hε)

/-- `A` closed ⟹ `A_ε` closed: it is the projection of a closed subset of the compact
`X × X`. -/
lemma isClosed_thick {A : Set (X d)} (hA : IsClosed A) (ε : ℝ) : IsClosed (thick A ε) := by
  have hK : IsClosed {p : X d × X d | p.2 ∈ A ∧ angle (p.1 : E d) p.2 ≤ ε} :=
    (hA.preimage continuous_snd).inter (isClosed_le continuous_angle_prod continuous_const)
  have himg : thick A ε = Prod.fst '' {p : X d × X d | p.2 ∈ A ∧ angle (p.1 : E d) p.2 ≤ ε} := by
    ext x
    constructor
    · rintro ⟨a, ha, h⟩
      exact ⟨(x, a), ⟨ha, h⟩, rfl⟩
    · rintro ⟨⟨y, a⟩, ⟨ha, h⟩, rfl⟩
      exact ⟨a, ha, h⟩
  rw [himg]
  exact (hK.isCompact.image continuous_fst).isClosed

/-- The angular distance to a closed nonempty set is attained. -/
lemma exists_angle_min {A : Set (X d)} (hA : IsClosed A) (hne : A.Nonempty) (x : X d) :
    ∃ a ∈ A, ∀ b ∈ A, angle (x : E d) a ≤ angle (x : E d) b := by
  obtain ⟨a, ha, h⟩ :=
    hA.isCompact.exists_isMinOn hne (continuous_angle_right x).continuousOn
  exact ⟨a, ha, fun b hb => h hb⟩

/-- `⋂_{η > ε} A_η = A_ε` for closed nonempty `A`. -/
lemma iInter_thick_gt {A : Set (X d)} (hA : IsClosed A) (hne : A.Nonempty) (ε : ℝ) :
    ⋂ η > ε, thick A η = thick A ε := by
  apply Subset.antisymm
  · intro x hx
    simp only [mem_iInter] at hx
    obtain ⟨a, ha, hmin⟩ := exists_angle_min hA hne x
    refine ⟨a, ha, le_of_forall_gt_imp_ge_of_dense fun η hη => ?_⟩
    obtain ⟨b, hb, hxb⟩ := hx η hη
    exact (hmin b hb).trans hxb
  · intro x hx
    simp only [mem_iInter]
    exact fun η hη => thick_mono Subset.rfl hη.le hx

/-- Hausdorff distance `< 2η/π` (chordal) gives the angular inclusion `B ⊆ B'_η`. -/
lemma subset_thick_of_hausdorffDist_lt {B B' : Set (X d)} (hB : B.Nonempty) (hB' : B'.Nonempty)
    {η : ℝ} (h : hausdorffDist B B' < 2 / π * η) : B ⊆ thick B' η := by
  intro x hx
  obtain ⟨y, hy, hxy⟩ := exists_dist_lt_of_hausdorffDist_lt hx h
    (hausdorffEDist_ne_top_of_nonempty_of_bounded hB hB' isBounded_of_compactSpace
      isBounded_of_compactSpace)
  refine ⟨y, hy, (angle_le_mul_dist x y).trans ?_⟩
  have hπ := Real.pi_pos
  calc π / 2 * dist x y ≤ π / 2 * (2 / π * η) := by gcongr
    _ = η := by field_simp

end LevyProof

end Sausage
