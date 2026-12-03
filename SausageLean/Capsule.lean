module

public import SausageLean.Basic

@[expose] public section

/-!
# The capsule: `segment ⊕ B^d`, Steiner on a segment, and the sausage's volume

Steiner's formula on a segment (the collinear case) and the equality-case anchor: the sausage
attains the bound exactly. `conv C ⊕ B` is a cylinder of length `s_n` and cross-section `κ_{d−1}`
capped by two half-balls; the gap bound is the packing condition for consecutive centres. Mathlib
has no Steiner formula; the capsule is the only case the paper uses.

The collinear lemma's "`C` lies on a line, `c_k = c_1 + s_k e`, `0 = s_1 < … < s_n`" is
rendered as `Collinear ℝ C`, with `s_n = diam C`; "every consecutive gap is 2" as `IsSausage`.
-/

open MeasureTheory Metric Set
open scoped Pointwise RealInnerProductSpace

noncomputable section

namespace Sausage

/-! ### Helpers (private) -/

/-- A finite set of reals with pairwise gaps `≥ 2` spans at least `2(n − 1)`, with equality iff
it is the arithmetic progression `min, min + 2, …, min + 2(n − 1)`. -/
private lemma aux_line_gaps (T : Finset ℝ) (hsep : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → 2 ≤ |x - y|)
    (hne : T.Nonempty) :
    2 * ((T.card : ℝ) - 1) ≤ T.max' hne - T.min' hne ∧
      (T.max' hne - T.min' hne = 2 * ((T.card : ℝ) - 1) →
        T = (Finset.range T.card).image (fun i : ℕ => T.min' hne + 2 * (i : ℝ))) := by
  induction T using Finset.induction_on_max with
  | empty => exact absurd hne (by simp)
  | insert a s hlt ih =>
    have has : a ∉ s := fun h => lt_irrefl a (hlt a h)
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    have hsep' : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 2 ≤ |x - y| := fun x hx y hy hxy =>
      hsep x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy
    obtain ⟨ih1, ih2⟩ := ih hsep' hs
    have hmax : (insert a s).max' hne = a := by
      rw [Finset.max'_insert a s hs]
      exact max_eq_left (hlt _ (s.max'_mem hs)).le
    have hmin : (insert a s).min' hne = s.min' hs := by
      rw [Finset.min'_insert a s hs]
      exact min_eq_right ((s.min'_le _ (s.max'_mem hs)).trans (hlt _ (s.max'_mem hs)).le)
    have hcard : ((insert a s).card : ℝ) = s.card + 1 := by
      rw [Finset.card_insert_of_notMem has]; push_cast; ring
    have hgap : 2 ≤ a - s.max' hs := by
      have h := hsep a (Finset.mem_insert_self a s) (s.max' hs)
        (Finset.mem_insert_of_mem (s.max'_mem hs)) (hlt _ (s.max'_mem hs)).ne'
      rwa [abs_of_pos (sub_pos.2 (hlt _ (s.max'_mem hs)))] at h
    rw [hmax, hmin, hcard]
    refine ⟨by linarith, fun heq => ?_⟩
    have h1 : s.max' hs - s.min' hs = 2 * ((s.card : ℝ) - 1) := by linarith
    have h2 := ih2 h1
    have ha : a = s.min' hs + 2 * (s.card : ℝ) := by linarith
    rw [Finset.card_insert_of_notMem has, Finset.range_add_one, Finset.image_insert, ← h2, ha]


/-- The coordinate of `p` along the unit direction `e`, measured from `p₀`. -/
private def aux_par {d : ℕ} (p₀ e p : E d) : ℝ := ⟪p - p₀, e⟫

/-- A collinear set with two distinct points lies on a line `p₀ + ℝ e` with `e` a unit vector,
each point being `p₀ + ⟪p − p₀, e⟫ e`. -/
private lemma aux_collinear_unit {d : ℕ} {s : Set (E d)} (h : Collinear ℝ s) {p₀ q : E d}
    (hp₀ : p₀ ∈ s) (hq : q ∈ s) (hqp : q ≠ p₀) :
    ∃ e : E d, ‖e‖ = 1 ∧ ∀ p ∈ s, p = p₀ + aux_par p₀ e p • e := by
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem hp₀).1 h
  have hv0 : v ≠ 0 := by
    rintro rfl
    obtain ⟨r, hr⟩ := hv q hq
    exact hqp (by simpa using hr)
  have hnv : 0 < ‖v‖ := norm_pos_iff.2 hv0
  refine ⟨‖v‖⁻¹ • v, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnv.ne'], ?_⟩
  intro p hp
  obtain ⟨r, hr⟩ := hv p hp
  rw [vadd_eq_add] at hr
  have hsub : p - p₀ = r • v := by rw [hr]; abel
  rw [aux_par, hsub, smul_smul, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hr]
  rw [add_comm]
  congr 2
  field_simp

section line

variable {d : ℕ} {C : Finset (E d)} {p₀ e : E d}

private lemma aux_sub_eq (hC : ∀ p ∈ C, p = p₀ + aux_par p₀ e p • e) {p q : E d} (hp : p ∈ C)
    (hq : q ∈ C) : p - q = (aux_par p₀ e p - aux_par p₀ e q) • e := by
  calc p - q = (p₀ + aux_par p₀ e p • e) - (p₀ + aux_par p₀ e q • e) := by
          rw [← hC p hp, ← hC q hq]
    _ = _ := by rw [sub_smul]; abel

private lemma aux_dist_par (he : ‖e‖ = 1) (hC : ∀ p ∈ C, p = p₀ + aux_par p₀ e p • e) {p q : E d}
    (hp : p ∈ C) (hq : q ∈ C) : dist p q = |aux_par p₀ e p - aux_par p₀ e q| := by
  rw [dist_eq_norm, aux_sub_eq hC hp hq, norm_smul, he, mul_one, Real.norm_eq_abs]

private lemma aux_par_injOn (hC : ∀ p ∈ C, p = p₀ + aux_par p₀ e p • e) :
    Set.InjOn (aux_par p₀ e) (C : Set (E d)) := by
  intro p hp q hq hpq
  rw [hC p hp, hC q hq, hpq]

private lemma aux_image_par (hC : ∀ p ∈ C, p = p₀ + aux_par p₀ e p • e) :
    C = (C.image (aux_par p₀ e)).image (fun t : ℝ => p₀ + t • e) := by
  rw [Finset.image_image]
  ext p
  constructor
  · intro hp; exact Finset.mem_image.2 ⟨p, hp, (hC p hp).symm⟩
  · intro hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
    simpa [← hC q hq] using hq

/-- On a line: `C` is the image of its parameter set `T`, and the extreme points are at
`T.min'`, `T.max'`. -/
private lemma aux_line_facts (he : ‖e‖ = 1) (hC : ∀ p ∈ C, p = p₀ + aux_par p₀ e p • e)
    (hne : (C.image (aux_par p₀ e)).Nonempty) :
    let T := C.image (aux_par p₀ e)
    p₀ + T.min' hne • e ∈ C ∧ p₀ + T.max' hne • e ∈ C ∧
      diam (C : Set (E d)) = T.max' hne - T.min' hne ∧
      dist (p₀ + T.min' hne • e) (p₀ + T.max' hne • e) = T.max' hne - T.min' hne ∧
      convexHull ℝ (C : Set (E d)) = segment ℝ (p₀ + T.min' hne • e) (p₀ + T.max' hne • e) := by
  intro T
  have hmemT : ∀ t ∈ T, p₀ + t • e ∈ C := by
    intro t ht
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 ht
    rwa [← hC p hp]
  have hlo := hmemT _ (T.min'_mem hne)
  have hhi := hmemT _ (T.max'_mem hne)
  have hle : T.min' hne ≤ T.max' hne := T.min'_le _ (T.max'_mem hne)
  have hab : dist (p₀ + T.min' hne • e) (p₀ + T.max' hne • e) = T.max' hne - T.min' hne := by
    rw [dist_eq_norm, show p₀ + T.min' hne • e - (p₀ + T.max' hne • e) =
      (T.min' hne - T.max' hne) • e by rw [sub_smul]; abel, norm_smul, he, mul_one,
      Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hle)]
  have hparT : ∀ p ∈ C, T.min' hne ≤ aux_par p₀ e p ∧ aux_par p₀ e p ≤ T.max' hne := fun p hp =>
    ⟨T.min'_le _ (Finset.mem_image_of_mem _ hp), T.le_max' _ (Finset.mem_image_of_mem _ hp)⟩
  refine ⟨hlo, hhi, ?_, hab, ?_⟩
  · apply le_antisymm
    · apply diam_le_of_forall_dist_le (sub_nonneg.2 hle)
      intro p hp q hq
      rw [aux_dist_par he hC hp hq, abs_le]
      have := hparT p hp; have := hparT q hq
      constructor <;> linarith
    · rw [← hab]
      exact dist_le_diam_of_mem C.finite_toSet.isBounded hlo hhi
  · apply Subset.antisymm
    · apply convexHull_min _ (convex_segment _ _)
      intro p hp
      have hp' : p ∈ C := hp
      set g : ℝ →ᵃ[ℝ] E d := AffineMap.lineMap p₀ (p₀ + e)
      have hg : ∀ t, g t = p₀ + t • e := fun t => by
        simp only [g, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_sub_cancel_left]
        abel
      rw [← hg, ← hg, ← image_segment, segment_eq_Icc hle, hC p hp', ← hg]
      exact mem_image_of_mem _ (hparT p hp')
    · exact segment_subset_convexHull hlo hhi

end line


private lemma aux_par_sep {d : ℕ} {C : Finset (E d)} {p₀ e : E d} (he : ‖e‖ = 1)
    (hC : ∀ p ∈ C, p = p₀ + aux_par p₀ e p • e) (hP : IsPacking C) :
    ∀ x ∈ C.image (aux_par p₀ e), ∀ y ∈ C.image (aux_par p₀ e), x ≠ y → 2 ≤ |x - y| := by
  intro x hx y hy hxy
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hy
  rw [← aux_dist_par he hC hp hq]
  exact hP p hp q hq (fun h => hxy (by rw [h]))

/-- A sausage is collinear with diameter `2(n − 1)` (stated before its use in the equality half;
`isSausage_collinear_diam` below is this lemma). -/
private lemma aux_isSausage_collinear_diam {d : ℕ} {C : Finset (E d)} (hn : C.Nonempty)
    (hS : IsSausage C) :
    Collinear ℝ (C : Set (E d)) ∧ diam (C : Set (E d)) = 2 * ((C.card : ℝ) - 1) := by
  obtain ⟨a, v, hv, hCeq⟩ := hS
  set n := C.card with hn'
  have hmem : ∀ p, p ∈ C ↔ ∃ i ∈ Finset.range n, a + (2 * (i : ℝ)) • v = p := fun p => by
    rw [Finset.ext_iff.1 hCeq p, Finset.mem_image]
  have hpos : 0 < n := Finset.card_pos.2 hn
  refine ⟨?_, ?_⟩
  · rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨a, v, fun p hp => ?_⟩
    obtain ⟨i, -, rfl⟩ := (hmem p).1 hp
    exact ⟨2 * i, by rw [vadd_eq_add, add_comm]⟩
  · have hd : ∀ i j : ℕ, dist (a + (2 * (i : ℝ)) • v) (a + (2 * (j : ℝ)) • v) =
        |2 * (i : ℝ) - 2 * j| := fun i j => by
      rw [dist_eq_norm, show a + (2 * (i : ℝ)) • v - (a + (2 * (j : ℝ)) • v) =
        (2 * (i : ℝ) - 2 * j) • v by rw [sub_smul]; abel, norm_smul, hv, mul_one,
        Real.norm_eq_abs]
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hpos
    apply le_antisymm
    · apply diam_le_of_forall_dist_le (by linarith)
      intro p hp q hq
      obtain ⟨i, hi, rfl⟩ := (hmem p).1 hp
      obtain ⟨j, hj, rfl⟩ := (hmem q).1 hq
      rw [hd, abs_le]
      have hi' : (i : ℝ) + 1 ≤ n := by exact_mod_cast Finset.mem_range.1 hi
      have hj' : (j : ℝ) + 1 ≤ n := by exact_mod_cast Finset.mem_range.1 hj
      have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      constructor <;> linarith
    · have h0 : a + (2 * ((0 : ℕ) : ℝ)) • v ∈ C := (hmem _).2 ⟨0, Finset.mem_range.2 hpos, rfl⟩
      have h1 : a + (2 * ((n - 1 : ℕ) : ℝ)) • v ∈ C :=
        (hmem _).2 ⟨n - 1, Finset.mem_range.2 (by omega), rfl⟩
      have := dist_le_diam_of_mem C.finite_toSet.isBounded h0 h1
      rw [hd, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_zero, Nat.cast_one, mul_zero, zero_sub,
        abs_neg, abs_of_nonneg (by linarith)] at this
      exact this


/-! ### The capsule volume, by slicing along the axis -/

/-- `E d = ℝ e ⊕ e^⊥` as a measure-preserving map (copied from `Caps.lean`, where it is
private). -/
private lemma aux_capsule_split {d : ℕ} {e : E d} (he : ‖e‖ = 1) :
    MeasurePreserving (fun q : ℝ × (ℝ ∙ e)ᗮ => q.1 • e + (q.2 : E d))
      ((volume : Measure ℝ).prod (volume : Measure (ℝ ∙ e)ᗮ)) volume := by
  set S := (ℝ ∙ e)
  have h1 : MeasurePreserving (Prod.map (LinearIsometryEquiv.toSpanUnitSingleton e he)
      (id : S ᗮ → Sᗮ)) ((volume : Measure ℝ).prod (volume : Measure Sᗮ))
      ((volume : Measure S).prod (volume : Measure Sᗮ)) :=
    (LinearIsometryEquiv.measurePreserving _).prod (MeasurePreserving.id _)
  have h2 := (WithLp.volume_preserving_toLp S Sᗮ)
  have h3 := (S.orthogonalDecomposition.symm).measurePreserving
  convert h3.comp (h2.comp h1) using 1
  funext q
  simp

/-- The real-variable core of the slice computation: a point at axial coordinate `s` and radial
distance `ρ` is within `1` of some `t ∈ [0, ℓ]` iff `ρ ≤ 1` and `s ∈ [−√(1−ρ²), ℓ + √(1−ρ²)]`. -/
private lemma aux_capsule_real {ℓ ρ s : ℝ} (hℓ : 0 ≤ ℓ) (hρ : 0 ≤ ρ) :
    (∃ t, 0 ≤ t ∧ t ≤ ℓ ∧ (s - t) ^ 2 + ρ ^ 2 ≤ 1) ↔
      ρ ≤ 1 ∧ -√(1 - ρ ^ 2) ≤ s ∧ s ≤ ℓ + √(1 - ρ ^ 2) := by
  constructor
  · rintro ⟨t, ht0, htℓ, h⟩
    have hR := Real.abs_le_sqrt (x := s - t) (y := 1 - ρ ^ 2) (by linarith)
    rw [abs_le] at hR
    refine ⟨by nlinarith [sq_nonneg (s - t)], by linarith, by linarith⟩
  · rintro ⟨hρ1, hlo, hhi⟩
    have h1 : 0 ≤ 1 - ρ ^ 2 := by nlinarith
    have hR2 := Real.sq_sqrt h1
    have hR0 := Real.sqrt_nonneg (1 - ρ ^ 2)
    refine ⟨max 0 (min s ℓ), le_max_left _ _, max_le hℓ (min_le_right _ _), ?_⟩
    rcases le_total s 0 with hs | hs
    · rw [min_eq_left (hs.trans hℓ), max_eq_left hs]; nlinarith
    rcases le_total s ℓ with hs' | hs'
    · rw [min_eq_left hs', max_eq_right hs]; nlinarith
    · rw [min_eq_right hs', max_eq_right hℓ]; nlinarith

private lemma aux_segment_eq_image {d : ℕ} (a e : E d) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    segment ℝ a (a + ℓ • e) = (fun t : ℝ => a + t • e) '' Icc 0 ℓ := by
  set g : ℝ →ᵃ[ℝ] E d := AffineMap.lineMap a (a + e)
  have hg : ∀ t, g t = a + t • e := fun t => by
    simp only [g, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_sub_cancel_left]
    abel
  have : (fun t : ℝ => a + t • e) = g := funext fun t => (hg t).symm
  rw [this, ← segment_eq_Icc hℓ, image_segment, hg, hg, zero_smul, add_zero]

private lemma aux_mem_capsule_iff {d : ℕ} {e : E d} (he : ‖e‖ = 1) (a : E d) {ℓ : ℝ}
    (hℓ : 0 ≤ ℓ) (s : ℝ) (w : (ℝ ∙ e)ᗮ) :
    a + (s • e + (w : E d)) ∈ segment ℝ a (a + ℓ • e) + closedBall (0 : E d) 1 ↔
      ‖w‖ ≤ 1 ∧ -√(1 - ‖w‖ ^ 2) ≤ s ∧ s ≤ ℓ + √(1 - ‖w‖ ^ 2) := by
  have hw0 : ⟪e, (w : E d)⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.1 w.2
  have hnorm : ∀ t : ℝ, ‖a + (s • e + (w : E d)) - (a + t • e)‖ ^ 2 = (s - t) ^ 2 + ‖w‖ ^ 2 := by
    intro t
    have hsub : a + (s • e + (w : E d)) - (a + t • e) = (s - t) • e + (w : E d) := by
      rw [sub_smul]; abel
    have hperp : ⟪(s - t) • e, (w : E d)⟫ = 0 := by rw [real_inner_smul_left, hw0, mul_zero]
    rw [hsub, norm_add_sq_real, hperp, norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs,
      Submodule.norm_coe]
    ring
  rw [← aux_capsule_real hℓ (norm_nonneg w), aux_segment_eq_image a e hℓ]
  constructor
  · rintro ⟨y, ⟨t, ⟨ht0, htℓ⟩, rfl⟩, z, hz, hyz⟩
    refine ⟨t, ht0, htℓ, ?_⟩
    rw [← hnorm t, ← hyz, add_sub_cancel_left]
    rw [mem_closedBall_zero_iff] at hz
    nlinarith [norm_nonneg z]
  · rintro ⟨t, ht0, htℓ, h⟩
    refine ⟨a + t • e, ⟨t, ⟨ht0, htℓ⟩, rfl⟩, a + (s • e + (w : E d)) - (a + t • e), ?_,
      add_sub_cancel _ _⟩
    rw [mem_closedBall_zero_iff]
    rw [← hnorm t] at h
    nlinarith [norm_nonneg (a + (s • e + (w : E d)) - (a + t • e))]


/-- The slice formula: `V([a, a + ℓe] ⊕ B^d) = ∫_{w ∈ e^⊥, |w| ≤ 1} (ℓ + 2√(1 − |w|²)) dw`. -/
private lemma aux_volume_capsule_slice {d : ℕ} {e : E d} (he : ‖e‖ = 1) (a : E d) {ℓ : ℝ}
    (hℓ : 0 ≤ ℓ) :
    volume (segment ℝ a (a + ℓ • e) + closedBall (0 : E d) 1) =
      ∫⁻ w : (ℝ ∙ e)ᗮ, (closedBall (0 : (ℝ ∙ e)ᗮ) 1).indicator
        (fun w => ENNReal.ofReal (ℓ + 2 * √(1 - ‖w‖ ^ 2))) w := by
  set S := segment ℝ a (a + ℓ • e) + closedBall (0 : E d) 1
  have hSc : IsCompact S := by
    refine IsCompact.add ?_ (isCompact_closedBall _ _)
    rw [segment_eq_image']
    exact isCompact_Icc.image (by fun_prop)
  have hSm : MeasurableSet S := hSc.isClosed.measurableSet
  have hφ : MeasurePreserving (fun q : ℝ × (ℝ ∙ e)ᗮ => a + (q.1 • e + (q.2 : E d)))
      ((volume : Measure ℝ).prod (volume : Measure (ℝ ∙ e)ᗮ)) volume :=
    (measurePreserving_add_left volume a).comp (aux_capsule_split he)
  rw [← hφ.measure_preimage hSm.nullMeasurableSet,
    Measure.prod_apply_symm (hφ.measurable hSm)]
  refine lintegral_congr fun w => ?_
  have hslice : (fun s : ℝ => (s, w)) ⁻¹'
      ((fun q : ℝ × (ℝ ∙ e)ᗮ => a + (q.1 • e + (q.2 : E d))) ⁻¹' S) =
      {s : ℝ | ‖w‖ ≤ 1 ∧ -√(1 - ‖w‖ ^ 2) ≤ s ∧ s ≤ ℓ + √(1 - ‖w‖ ^ 2)} := by
    ext s
    exact aux_mem_capsule_iff he a hℓ s w
  rw [hslice]
  by_cases hw : ‖w‖ ≤ 1
  · rw [indicator_of_mem (mem_closedBall_zero_iff.2 hw)]
    have : {s : ℝ | ‖w‖ ≤ 1 ∧ -√(1 - ‖w‖ ^ 2) ≤ s ∧ s ≤ ℓ + √(1 - ‖w‖ ^ 2)} =
        Icc (-√(1 - ‖w‖ ^ 2)) (ℓ + √(1 - ‖w‖ ^ 2)) := by
      ext s; simp only [mem_ofPred_eq, mem_Icc, hw, true_and]
    rw [this, Real.volume_Icc]
    congr 1; ring
  · rw [indicator_of_notMem (fun h => hw (mem_closedBall_zero_iff.1 h))]
    have : {s : ℝ | ‖w‖ ≤ 1 ∧ -√(1 - ‖w‖ ^ 2) ≤ s ∧ s ≤ ℓ + √(1 - ‖w‖ ^ 2)} = ∅ := by
      ext s; simp only [mem_ofPred_eq, hw, false_and, mem_empty_iff_false]
    rw [this, measure_empty]

/-- The unit ball of the hyperplane `e^⊥` has volume `κ_{d−1}` (`d ≥ 1`; at `d = 1` the
hyperplane is `{0}` and both sides are `1`). -/
private lemma aux_volume_closedBall_orthogonal {d : ℕ} (hd : 1 ≤ d) {e : E d} (he : ‖e‖ = 1) :
    volume (closedBall (0 : (ℝ ∙ e)ᗮ) 1) = ENNReal.ofReal (kappa (d - 1)) := by
  have hfr : Module.finrank ℝ (ℝ ∙ e)ᗮ = d - 1 := by
    have : Fact (Module.finrank ℝ (E d) = (d - 1) + 1) :=
      ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
    exact Submodule.finrank_orthogonal_span_singleton (by rintro rfl; simp at he)
  rcases Nat.lt_or_ge 1 d with h2 | h1
  · have : Nontrivial (ℝ ∙ e)ᗮ := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
    rw [InnerProductSpace.volume_closedBall, hfr, ENNReal.ofReal_one, one_pow, one_mul, kappa]
  · have hd1 : d = 1 := by omega
    have hfr0 : Module.finrank ℝ (ℝ ∙ e)ᗮ = 0 := by rw [hfr]; omega
    have : Subsingleton (ℝ ∙ e)ᗮ := Module.finrank_zero_iff.1 hfr0
    have hP := (stdOrthonormalBasis ℝ (ℝ ∙ e)ᗮ).volume_parallelepiped
    have h0 : (0 : (ℝ ∙ e)ᗮ) ∈ parallelepiped (stdOrthonormalBasis ℝ (ℝ ∙ e)ᗮ) :=
      (mem_parallelepiped_iff _ _).2 ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
    rw [Subsingleton.eq_univ_of_nonempty ⟨0, h0⟩] at hP
    rw [Subsingleton.eq_univ_of_nonempty ⟨0, mem_closedBall_self zero_le_one⟩, hP, hd1,
      Nat.sub_self, kappa_zero, ENNReal.ofReal_one]

/-! ### The collinear lemma and the capsule -/

/-- **The capsule volume**: `V([a, b] ⊕ B^d) = |b − a| κ_{d−1} + κ_d` (a cylinder of length
`|b − a|` with cross-section the unit `(d−1)`-ball, capped by two half-balls). -/
theorem volume_segment_add_closedBall {d : ℕ} (hd : 1 ≤ d) (a b : E d) :
    volume.real (segment ℝ a b + closedBall (0 : E d) 1) = dist a b * kappa (d - 1) + kappa d := by
  obtain ⟨ℓ, hℓ, e, he, rfl, hdist⟩ : ∃ ℓ : ℝ, 0 ≤ ℓ ∧ ∃ e : E d, ‖e‖ = 1 ∧
      b = a + ℓ • e ∧ dist a b = ℓ := by
    by_cases hab : a = b
    · exact ⟨0, le_rfl, EuclideanSpace.single ⟨0, hd⟩ 1, by simp, by simp [hab], by simp [hab]⟩
    · have hpos : 0 < dist a b := dist_pos.2 hab
      refine ⟨dist a b, hpos.le, (dist a b)⁻¹ • (b - a), ?_, ?_, rfl⟩
      · rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hpos, ← dist_eq_norm, dist_comm b a,
          inv_mul_cancel₀ hpos.ne']
      · rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]; abel
  rw [hdist]
  have h1 := aux_volume_capsule_slice he a hℓ
  have h0 := aux_volume_capsule_slice he a (le_refl (0 : ℝ))
  rw [zero_smul, add_zero, segment_same, singleton_add_closedBall_zero,
    volume_closedBall_eq_kappa hd] at h0
  have hsplit : ∀ w : (ℝ ∙ e)ᗮ, (closedBall (0 : (ℝ ∙ e)ᗮ) 1).indicator
      (fun w => ENNReal.ofReal (ℓ + 2 * √(1 - ‖w‖ ^ 2))) w =
      (closedBall (0 : (ℝ ∙ e)ᗮ) 1).indicator (fun _ => ENNReal.ofReal ℓ) w +
      (closedBall (0 : (ℝ ∙ e)ᗮ) 1).indicator
        (fun w => ENNReal.ofReal (0 + 2 * √(1 - ‖w‖ ^ 2))) w := by
    intro w
    by_cases hw : w ∈ closedBall (0 : (ℝ ∙ e)ᗮ) 1
    · rw [indicator_of_mem hw, indicator_of_mem hw, indicator_of_mem hw, zero_add,
        ENNReal.ofReal_add hℓ (by positivity)]
    · rw [indicator_of_notMem hw, indicator_of_notMem hw, indicator_of_notMem hw, add_zero]
  rw [Measure.real, h1, lintegral_congr hsplit,
    lintegral_add_left (measurable_const.indicator measurableSet_closedBall), ← h0,
    lintegral_indicator_const measurableSet_closedBall, aux_volume_closedBall_orthogonal hd he,
    ← ENNReal.ofReal_mul hℓ, ← ENNReal.ofReal_add (mul_nonneg hℓ (kappa_pos _).le)
    (kappa_pos d).le, ENNReal.toReal_ofReal (add_nonneg (mul_nonneg hℓ (kappa_pos _).le)
    (kappa_pos d).le)]

/-- The convex hull of a nonempty finite collinear set is the segment between two of its points
at maximal distance. -/
theorem convexHull_eq_segment_of_collinear {d : ℕ} (C : Finset (E d)) (hn : C.Nonempty)
    (h : Collinear ℝ (C : Set (E d))) :
    ∃ a ∈ C, ∃ b ∈ C, dist a b = diam (C : Set (E d)) ∧
      convexHull ℝ (C : Set (E d)) = segment ℝ a b := by
  classical
  obtain ⟨p₀, hp₀⟩ := hn
  by_cases hs : ∃ q ∈ C, q ≠ p₀
  · obtain ⟨q, hq, hqp⟩ := hs
    obtain ⟨e, he, hC⟩ := aux_collinear_unit h (Finset.mem_coe.2 hp₀) (Finset.mem_coe.2 hq) hqp
    have hC' : ∀ p ∈ C, p = p₀ + aux_par p₀ e p • e := fun p hp => hC p hp
    have hne : (C.image (aux_par p₀ e)).Nonempty := ⟨_, Finset.mem_image_of_mem _ hp₀⟩
    obtain ⟨hlo, hhi, hdiam, hab, hconv⟩ := aux_line_facts he hC' hne
    exact ⟨_, hlo, _, hhi, hab.trans hdiam.symm, hconv⟩
  · push Not at hs
    obtain rfl : C = {p₀} := Finset.eq_singleton_iff_unique_mem.2 ⟨hp₀, hs⟩
    exact ⟨p₀, Finset.mem_singleton_self _, p₀, Finset.mem_singleton_self _, by simp,
      by simp [segment_same]⟩

/-- **Steiner on a segment, volume half**: for collinear centres,
`V(conv C ⊕ B) = κ_d + diam(C) κ_{d−1}`. -/
theorem volume_hullBody_of_collinear {d : ℕ} (hd : 1 ≤ d) (C : Finset (E d)) (hn : C.Nonempty)
    (h : Collinear ℝ (C : Set (E d))) :
    volume.real (hullBody C) = kappa d + diam (C : Set (E d)) * kappa (d - 1) := by
  obtain ⟨a, _, b, _, hab, hconv⟩ := convexHull_eq_segment_of_collinear C hn h
  rw [hullBody, hconv, volume_segment_add_closedBall hd, hab]
  ring

/-- **Collinear lemma, gap half**: collinear centres of a packing span a diameter `≥ 2(n − 1)`
(consecutive gaps are `≥ 2`). -/
theorem two_mul_card_sub_one_le_diam_of_collinear {d : ℕ} {C : Finset (E d)} (hC : IsPacking C)
    (hn : C.Nonempty) (h : Collinear ℝ (C : Set (E d))) :
    2 * ((C.card : ℝ) - 1) ≤ diam (C : Set (E d)) := by
  classical
  obtain ⟨p₀, hp₀⟩ := hn
  by_cases hs : ∃ q ∈ C, q ≠ p₀
  · obtain ⟨q, hq, hqp⟩ := hs
    obtain ⟨e, he, hC₁⟩ := aux_collinear_unit h (Finset.mem_coe.2 hp₀) (Finset.mem_coe.2 hq) hqp
    have hC' : ∀ p ∈ C, p = p₀ + aux_par p₀ e p • e := fun p hp => hC₁ p hp
    have hne : (C.image (aux_par p₀ e)).Nonempty := ⟨_, Finset.mem_image_of_mem _ hp₀⟩
    obtain ⟨-, -, hdiam, -, -⟩ := aux_line_facts he hC' hne
    have hcard := Finset.card_image_of_injOn (aux_par_injOn hC')
    have := (aux_line_gaps _ (aux_par_sep he hC' hC) hne).1
    rw [hcard] at this
    rw [hdiam]; exact this
  · push Not at hs
    obtain rfl : C = {p₀} := Finset.eq_singleton_iff_unique_mem.2 ⟨hp₀, hs⟩
    simp

/-- **Collinear lemma, equality half**: for collinear centres of a packing, `diam C = 2(n − 1)` iff
every consecutive gap is exactly 2, i.e. iff `C` is a sausage. -/
theorem diam_eq_iff_isSausage_of_collinear {d : ℕ} (hd : 1 ≤ d) {C : Finset (E d)}
    (hC : IsPacking C) (hn : C.Nonempty) (h : Collinear ℝ (C : Set (E d))) :
    diam (C : Set (E d)) = 2 * ((C.card : ℝ) - 1) ↔ IsSausage C := by
  classical
  refine ⟨fun heq => ?_, fun hS => (aux_isSausage_collinear_diam hn hS).2⟩
  obtain ⟨p₀, hp₀⟩ := hn
  by_cases hs : ∃ q ∈ C, q ≠ p₀
  · obtain ⟨q, hq, hqp⟩ := hs
    obtain ⟨e, he, hC₁⟩ := aux_collinear_unit h (Finset.mem_coe.2 hp₀) (Finset.mem_coe.2 hq) hqp
    have hC' : ∀ p ∈ C, p = p₀ + aux_par p₀ e p • e := fun p hp => hC₁ p hp
    have hne : (C.image (aux_par p₀ e)).Nonempty := ⟨_, Finset.mem_image_of_mem _ hp₀⟩
    obtain ⟨-, -, hdiam, -, -⟩ := aux_line_facts he hC' hne
    have hcard := Finset.card_image_of_injOn (aux_par_injOn hC')
    have hT := (aux_line_gaps _ (aux_par_sep he hC' hC) hne).2 (by rw [hcard, ← hdiam]; exact heq)
    refine ⟨p₀ + (C.image (aux_par p₀ e)).min' hne • e, e, he, ?_⟩
    rw [← hcard]
    refine (aux_image_par hC').trans ((congrArg (Finset.image (fun t : ℝ => p₀ + t • e)) hT).trans ?_)
    rw [Finset.image_image]
    congr 1
    funext i
    simp only [Function.comp, add_smul, add_assoc]
  · push Not at hs
    obtain rfl : C = {p₀} := Finset.eq_singleton_iff_unique_mem.2 ⟨hp₀, hs⟩
    refine ⟨p₀, EuclideanSpace.single ⟨0, hd⟩ 1, by simp, by simp⟩

/-- A sausage is collinear with diameter `2(n − 1)`. -/
theorem isSausage_collinear_diam {d : ℕ} {C : Finset (E d)} (hn : C.Nonempty) (hS : IsSausage C) :
    Collinear ℝ (C : Set (E d)) ∧ diam (C : Set (E d)) = 2 * ((C.card : ℝ) - 1) :=
  aux_isSausage_collinear_diam hn hS

/-- **The equality case's anchor**: the sausage attains the bound exactly,
`V(S_n ⊕ B) = 2(n−1)κ_{d−1} + κ_d`. -/
theorem volume_hullBody_of_isSausage {d : ℕ} (hd : 1 ≤ d) {C : Finset (E d)} (hn : C.Nonempty)
    (hS : IsSausage C) : volume.real (hullBody C) = sausageBound d C.card := by
  obtain ⟨hcol, hdiam⟩ := isSausage_collinear_diam hn hS
  rw [volume_hullBody_of_collinear hd C hn hcol, hdiam, sausageBound]
  ring

/-- **Theorem I on collinear packings** (the case the collinear lemma settles outright, every `d ≥ 1`):
the inequality, with equality iff sausage. -/
theorem sausage_of_collinear {d : ℕ} (hd : 1 ≤ d) {C : Finset (E d)} (hC : IsPacking C)
    (hn : C.Nonempty) (h : Collinear ℝ (C : Set (E d))) :
    sausageBound d C.card ≤ volume.real (hullBody C) ∧
      (volume.real (hullBody C) = sausageBound d C.card ↔ IsSausage C) := by
  have hv := volume_hullBody_of_collinear hd C hn h
  have hgap := two_mul_card_sub_one_le_diam_of_collinear hC hn h
  have hk := kappa_pos (d - 1)
  refine ⟨?_, ?_⟩
  · rw [hv, sausageBound]; nlinarith
  · rw [← diam_eq_iff_isSausage_of_collinear hd hC hn h, hv, sausageBound]
    constructor
    · intro heq
      have : (diam (C : Set (E d)) - 2 * ((C.card : ℝ) - 1)) * kappa (d - 1) = 0 := by linarith
      rcases mul_eq_zero.1 this with h0 | h0
      · linarith
      · exact absurd h0 hk.ne'
    · intro heq; rw [heq]; ring

end Sausage
