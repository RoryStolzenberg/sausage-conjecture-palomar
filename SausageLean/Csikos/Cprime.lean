module

public import SausageLean.Csikos.GramWall
public import SausageLean.Csikos.GramPath

@[expose] public section

/-!
# The code-contraction lemma: contraction of codes, along the Gram path

The paper proves the code-contraction lemma from its first-variation formula for Boolean
combinations of caps, along the Gram path (the Gram-path lemma): if `⟨f_i, f_j⟩ ≥ ⟨η_i, η_j⟩` for
all `i < j`, the Gram matrix moves from that of `η` to that of `f` along the straight segment
`A(s) = (1 − s) H₀ + s H₁`, every entry non-decreasing, and the Boolean coefficient `Δ_ijΛ` of the
formula (its table of Boolean coefficients) has a sign: `−1[r = 0] ≤ 0` for the union,
`1[r = p − 2] ≥ 0` for the intersection. This file follows that proof. (The code-contraction lemma
also follows from Csikós 2001, Theorem 6.4.)

## The fixed statements

1. `abs_measureReal_capCombo_sub_le`, `abs_measureReal_capCombo_sub_le_norm`: the
   Lipschitz bound of the paper's first-variation formula, in set form,
   `|ω(S_Λ(Y, r)) − ω(S_Λ(Y', r'))| ≤ Σ_m ω(cap(y_m, r_m) △ cap(y'_m, r'_m))`, and for a common
   radius `≤ (2π/Z_d) Σ_m ‖y_m − y'_m‖` on unit centres.
2. `continuousOn_measureReal_capCombo`: `Y ↦ ω(S_Λ(Y))` is continuous on the unit
   configurations (the continuity the Gram-path skeleton asks of the measure).
   `continuousOn_measureReal_capCombo_radius`: `x ↦ ω(S_Λ(Y, x))` is continuous on `[0, π]`;
   `continuousOn_measureReal_capCombo_prod`: jointly, on unit configurations times `[0, π]`.
3. `le_on_Icc_of_le_on_Ioo_ne`: two functions continuous on `[a, b]` and ordered on
   `(a, b) ∖ {c}` are ordered on `[a, b]` (how the radii `0`, `π/2`, `π` are recovered).
4. `hasDerivAt_measureReal_capCombo_gramPath`: **The first-variation corollary along the Gram
   path.** For a path `X` through the segment between unit, injective configurations, at
   `0 < s₀ < 1`, the derivative of `s ↦ ω(S_Λ(X s))` is the wall formula with
   `g_ij′ = (H₁ − H₀)_ij`.
5. `measureReal_capCombo_le_of_secondDiff_nonpos`: if `σ Δ_ijΛ ≤ 0` for all `i < j`, then
   `σ ω(S_Λ(f)) ≤ σ ω(S_Λ(η))`, at a radius `x ∈ (0, π) ∖ {π/2}` (the common skeleton).
6. `cprime_union_gram`, `cprime_inter_gram`: **The code-contraction lemma**, both inequalities, for
   every `x ∈ [0, π]`. Their statements are those the code-contraction lemma was first stated with
   in Lean, citing Csikós 2001, Theorem 6.4; the hypothesis `1 ≤ p` is kept from that statement (the
   inequalities hold for `p = 0` as well).
-/

open MeasureTheory Metric Set Filter Topology InnerProductGeometry
open scoped RealInnerProductSpace Real

noncomputable section

namespace Sausage.Csikos

variable {d : ℕ}

/-! ### Continuity of `ω(S_Λ(Y))` in the centres and in the radius -/

/-- One half of the symmetric difference of two caps of the same radius:
`ω(cap(q, x) ∖ cap(p, x)) ≤ π‖p − q‖/Z_d`. -/
theorem measureReal_cap_diff_le (hd : 2 ≤ d) {p q : E d} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (x : ℝ) :
    (omega d).real (cap q x \ cap p x) ≤
      π / (∫ t in (0 : ℝ)..π, Real.sin t ^ (d - 2)) * ‖p - q‖ := by
  have h := abs_measureReal_inter_cap_sub_le_norm hd hp hq
    (isClosed_cap p x).measurableSet.compl x
  rw [compl_inter_self, measureReal_empty, sub_zero, inter_comm, ← sdiff_eq] at h
  exact (le_abs_self _).trans h

open Classical in
/-- A point of `S_Λ(Y, r) ∖ S_Λ(Y', r')` lies in the symmetric difference of some pair of
corresponding caps (its membership vectors for the two configurations differ). -/
theorem capCombo_diff_subset {k : ℕ} (Y Y' : Fin k → E d) (r r' : Fin k → ℝ)
    (Λ : (Fin k → Bool) → Bool) :
    capCombo Y r Λ \ capCombo Y' r' Λ ⊆
      ⋃ m, (cap (Y m) (r m) \ cap (Y' m) (r' m)) ∪ (cap (Y' m) (r' m) \ cap (Y m) (r m)) := by
  rintro u ⟨hu, hu'⟩
  by_contra hno
  apply hu'
  simp only [mem_iUnion, mem_union, Set.mem_sdiff, not_exists, not_or, not_and, not_not] at hno
  rw [mem_capCombo_iff] at hu ⊢
  have hv : (fun m => decide (u ∈ cap (Y' m) (r' m))) = fun m => decide (u ∈ cap (Y m) (r m)) :=
    funext fun m => decide_eq_decide.2 ⟨(hno m).2, (hno m).1⟩
  rw [hv]
  exact hu

/-- **The Lipschitz bound of the first-variation formula, in set form.**
`|ω(S_Λ(Y, r)) − ω(S_Λ(Y', r'))|` is at most the sum over `m` of the measures of the two halves of
`cap(y_m, r_m) △ cap(y'_m, r'_m)`. -/
theorem abs_measureReal_capCombo_sub_le {k : ℕ} (Y Y' : Fin k → E d) (r r' : Fin k → ℝ)
    (Λ : (Fin k → Bool) → Bool) :
    |(omega d).real (capCombo Y r Λ) - (omega d).real (capCombo Y' r' Λ)| ≤
      ∑ m, ((omega d).real (cap (Y m) (r m) \ cap (Y' m) (r' m)) +
        (omega d).real (cap (Y' m) (r' m) \ cap (Y m) (r m))) := by
  have key : ∀ (Z Z' : Fin k → E d) (s s' : Fin k → ℝ),
      (omega d).real (capCombo Z s Λ) - (omega d).real (capCombo Z' s' Λ) ≤
        ∑ m, ((omega d).real (cap (Z m) (s m) \ cap (Z' m) (s' m)) +
          (omega d).real (cap (Z' m) (s' m) \ cap (Z m) (s m))) := by
    intro Z Z' s s'
    have h1 : (omega d).real (capCombo Z s Λ) ≤
        (omega d).real (capCombo Z' s' Λ) + (omega d).real (capCombo Z s Λ \ capCombo Z' s' Λ) :=
      (measureReal_mono (fun u hu => by
        by_cases h : u ∈ capCombo Z' s' Λ
        · exact Or.inl h
        · exact Or.inr ⟨hu, h⟩)).trans (measureReal_union_le _ _)
    have h2 := (measureReal_mono (capCombo_diff_subset Z Z' s s' Λ)).trans
      (measureReal_iUnion_fintype_le (μ := omega d) fun m =>
        (cap (Z m) (s m) \ cap (Z' m) (s' m)) ∪ (cap (Z' m) (s' m) \ cap (Z m) (s m)))
    have h3 : ∑ m, (omega d).real
        ((cap (Z m) (s m) \ cap (Z' m) (s' m)) ∪ (cap (Z' m) (s' m) \ cap (Z m) (s m))) ≤
        ∑ m, ((omega d).real (cap (Z m) (s m) \ cap (Z' m) (s' m)) +
          (omega d).real (cap (Z' m) (s' m) \ cap (Z m) (s m))) :=
      Finset.sum_le_sum fun m _ => measureReal_union_le _ _
    linarith
  rw [abs_le]
  refine ⟨?_, key Y Y' r r'⟩
  have := key Y' Y r' r
  have hc : ∑ m, ((omega d).real (cap (Y' m) (r' m) \ cap (Y m) (r m)) +
      (omega d).real (cap (Y m) (r m) \ cap (Y' m) (r' m))) =
      ∑ m, ((omega d).real (cap (Y m) (r m) \ cap (Y' m) (r' m)) +
        (omega d).real (cap (Y' m) (r' m) \ cap (Y m) (r m))) :=
    Finset.sum_congr rfl fun m _ => add_comm _ _
  linarith

/-- **Continuity in the centres** (owed to the corollaries by the first-variation corollary's
consumers): for a common radius `x`, `Y ↦ ω(S_Λ(Y))` is continuous on the unit
configurations, with `|ω(S_Λ(Y)) − ω(S_Λ(Y'))| ≤ (2π/Z_d) Σ_m ‖y_m − y'_m‖`. -/
theorem abs_measureReal_capCombo_sub_le_norm (hd : 2 ≤ d) {k : ℕ} (Λ : (Fin k → Bool) → Bool)
    (x : ℝ) {Y Y' : Fin k → E d} (hY : ∀ m, ‖Y m‖ = 1) (hY' : ∀ m, ‖Y' m‖ = 1) :
    |(omega d).real (capCombo Y (fun _ => x) Λ) - (omega d).real (capCombo Y' (fun _ => x) Λ)| ≤
      2 * (π / (∫ t in (0 : ℝ)..π, Real.sin t ^ (d - 2))) * ∑ m, ‖Y m - Y' m‖ := by
  refine (abs_measureReal_capCombo_sub_le Y Y' _ _ Λ).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun m _ => ?_
  have h1 := measureReal_cap_diff_le hd (hY' m) (hY m) x
  have h2 := measureReal_cap_diff_le hd (hY m) (hY' m) x
  rw [norm_sub_rev (Y' m)] at h1
  linarith

theorem continuousOn_measureReal_capCombo (hd : 2 ≤ d) {k : ℕ} (Λ : (Fin k → Bool) → Bool)
    (x : ℝ) :
    ContinuousOn (fun Y : Fin k → E d => (omega d).real (capCombo Y (fun _ => x) Λ))
      {Y | ∀ i, ‖Y i‖ = 1} := by
  intro Y₀ hY₀
  set C := 2 * (π / (∫ t in (0 : ℝ)..π, Real.sin t ^ (d - 2)))
  rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
  have hg : Tendsto (fun Y : Fin k → E d => C * ∑ m, ‖Y m - Y₀ m‖) (𝓝[{Y | ∀ i, ‖Y i‖ = 1}] Y₀)
      (𝓝 0) := by
    have hc : Continuous (fun Y : Fin k → E d => C * ∑ m, ‖Y m - Y₀ m‖) := by fun_prop
    have := hc.continuousAt (x := Y₀) |>.tendsto
    simp only [sub_self, norm_zero, Finset.sum_const_zero, mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hg
  filter_upwards [self_mem_nhdsWithin] with Y hY
  rw [Real.dist_eq]
  exact abs_measureReal_capCombo_sub_le_norm hd Λ x hY hY₀

/-- One half of the symmetric difference of two concentric caps:
`ω(cap(y, a) ∖ cap(y, b)) ≤ |C_d(a) − C_d(b)|` for `a, b ∈ [0, π]`. -/
theorem measureReal_cap_diff_cap_le (hd : 2 ≤ d) {y : E d} (hy : ‖y‖ = 1) {a b : ℝ}
    (ha : a ∈ Icc 0 π) (hb : b ∈ Icc 0 π) :
    (omega d).real (cap y a \ cap y b) ≤ |capMeasure d a - capMeasure d b| := by
  rcases le_total a b with hab | hab
  · have : cap y a \ cap y b = ∅ :=
      sdiff_eq_empty.2 fun u (hu : angle (u : E d) y ≤ a) => show angle (u : E d) y ≤ b by linarith
    rw [this, measureReal_empty]
    exact abs_nonneg _
  · have hsub : cap y b ⊆ cap y a :=
      fun u (hu : angle (u : E d) y ≤ b) => show angle (u : E d) y ≤ a by linarith
    rw [measureReal_sdiff hsub (isClosed_cap y b).measurableSet, omega_cap hd hy ha.1 ha.2,
      omega_cap hd hy hb.1 hb.2]
    exact le_abs_self _

/-- **Continuity in the radius**: for unit centres, `x ↦ ω(S_Λ(Y, x))` (common radius `x`) is
continuous on `[0, π]`. -/
theorem continuousOn_measureReal_capCombo_radius (hd : 2 ≤ d) {k : ℕ}
    (Λ : (Fin k → Bool) → Bool) {Y : Fin k → E d} (hY : ∀ m, ‖Y m‖ = 1) :
    ContinuousOn (fun x => (omega d).real (capCombo Y (fun _ => x) Λ)) (Icc 0 π) := by
  intro x₀ hx₀
  rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
  have hg : Tendsto (fun x => (k : ℝ) * (2 * |capMeasure d x - capMeasure d x₀|))
      (𝓝[Icc 0 π] x₀) (𝓝 0) := by
    have hc : Continuous (fun x => (k : ℝ) * (2 * |capMeasure d x - capMeasure d x₀|)) :=
      continuous_const.mul (continuous_const.mul
        ((capMeasure_continuous hd).sub continuous_const).abs)
    have := hc.continuousAt (x := x₀) |>.tendsto
    simp only [sub_self, abs_zero, mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hg
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [Real.dist_eq]
  refine (abs_measureReal_capCombo_sub_le Y Y _ _ Λ).trans ?_
  have hb : ∀ m : Fin k, (omega d).real (cap (Y m) x \ cap (Y m) x₀) +
      (omega d).real (cap (Y m) x₀ \ cap (Y m) x) ≤ 2 * |capMeasure d x - capMeasure d x₀| := by
    intro m
    have h1 := measureReal_cap_diff_cap_le hd (hY m) hx hx₀
    have h2 := measureReal_cap_diff_cap_le hd (hY m) hx₀ hx
    rw [abs_sub_comm] at h2
    linarith
  refine (Finset.sum_le_sum fun m _ => hb m).trans ?_
  simp

/-- **Joint continuity in the centres and the radius** (for the layer variation along the Gram
path, the layer-variation lemma): `(Y, x) ↦ ω(S_Λ(Y, x))` is continuous on unit configurations times
`[0, π]`, being Lipschitz in `Y` uniformly in `x` and continuous in `x` for each `Y`. -/
theorem continuousOn_measureReal_capCombo_prod (hd : 2 ≤ d) {k : ℕ}
    (Λ : (Fin k → Bool) → Bool) :
    ContinuousOn (fun z : (Fin k → E d) × ℝ => (omega d).real (capCombo z.1 (fun _ => z.2) Λ))
      ({Y | ∀ i, ‖Y i‖ = 1} ×ˢ Icc 0 π) := by
  rintro ⟨Y₀, x₀⟩ ⟨hY₀, hx₀⟩
  set C := 2 * (π / (∫ t in (0 : ℝ)..π, Real.sin t ^ (d - 2)))
  rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
  have hx := (continuousOn_measureReal_capCombo_radius hd Λ hY₀) x₀ hx₀
  rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero] at hx
  have hg : Tendsto (fun z : (Fin k → E d) × ℝ => C * ∑ m, ‖z.1 m - Y₀ m‖ +
      dist ((omega d).real (capCombo Y₀ (fun _ => z.2) Λ))
        ((omega d).real (capCombo Y₀ (fun _ => x₀) Λ)))
      (𝓝[{Y | ∀ i, ‖Y i‖ = 1} ×ˢ Icc 0 π] (Y₀, x₀)) (𝓝 0) := by
    have h1 : Tendsto (fun z : (Fin k → E d) × ℝ => C * ∑ m, ‖z.1 m - Y₀ m‖)
        (𝓝[{Y | ∀ i, ‖Y i‖ = 1} ×ˢ Icc 0 π] (Y₀, x₀)) (𝓝 0) := by
      have hc : Continuous (fun z : (Fin k → E d) × ℝ => C * ∑ m, ‖z.1 m - Y₀ m‖) := by
        fun_prop
      have := hc.continuousAt (x := (Y₀, x₀)) |>.tendsto
      simp only [sub_self, norm_zero, Finset.sum_const_zero, mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun z : (Fin k → E d) × ℝ => z.2)
        (𝓝[{Y | ∀ i, ‖Y i‖ = 1} ×ˢ Icc 0 π] (Y₀, x₀)) (𝓝[Icc 0 π] x₀) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((continuous_snd.tendsto _).mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun z hz => hz.2)
    simpa using h1.add (hx.comp h2)
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hg
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [Real.dist_eq]
  calc |(omega d).real (capCombo z.1 (fun _ => z.2) Λ) -
        (omega d).real (capCombo Y₀ (fun _ => x₀) Λ)|
      ≤ |(omega d).real (capCombo z.1 (fun _ => z.2) Λ) -
          (omega d).real (capCombo Y₀ (fun _ => z.2) Λ)| +
        |(omega d).real (capCombo Y₀ (fun _ => z.2) Λ) -
          (omega d).real (capCombo Y₀ (fun _ => x₀) Λ)| := abs_sub_le _ _ _
    _ ≤ _ := by
      rw [Real.dist_eq]
      exact add_le_add (abs_measureReal_capCombo_sub_le_norm hd Λ z.2 hz.1 hY₀) le_rfl

/-- Two functions continuous on `[a, b]` and ordered on `(a, b) ∖ {c}` are ordered on `[a, b]`
(the radii excluded from the main argument are recovered by continuity). -/
theorem le_on_Icc_of_le_on_Ioo_ne {g h : ℝ → ℝ} {a b c : ℝ} (hac : a < c) (hcb : c < b)
    (hg : ContinuousOn g (Icc a b)) (hh : ContinuousOn h (Icc a b))
    (hle : ∀ x ∈ Ioo a b, x ≠ c → g x ≤ h x) : ∀ x ∈ Icc a b, g x ≤ h x := by
  have hS : IsClosed (Icc a b ∩ (fun x => h x - g x) ⁻¹' Ici 0) :=
    (hh.sub hg).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hsub : Ioo a c ∪ Ioo c b ⊆ Icc a b ∩ (fun x => h x - g x) ⁻¹' Ici 0 := by
    rintro x (hx | hx)
    · exact ⟨⟨hx.1.le, hx.2.le.trans hcb.le⟩,
        sub_nonneg.2 (hle x ⟨hx.1, hx.2.trans hcb⟩ hx.2.ne)⟩
    · exact ⟨⟨hac.le.trans hx.1.le, hx.2.le⟩,
        sub_nonneg.2 (hle x ⟨hac.trans hx.1, hx.2⟩ hx.1.ne')⟩
  have hcl := closure_minimal hsub hS
  rw [closure_union, closure_Ioo hac.ne, closure_Ioo hcb.ne, Icc_union_Icc_eq_Icc hac.le hcb.le]
    at hcl
  intro x hx
  exact sub_nonneg.1 (hcl hx).2

/-! ### The first-variation corollary along the Gram path -/

/-- **The first-variation corollary along the Gram path.** Let `X` be a path through the
straight Gram segment `A(s) = (1 − s) H₀ + s H₁` between unit, injective configurations `Y₀`,
`Y₁` (as from `exists_gramPath`), and `0 < s₀ < 1`. For a common radius `x ∈ (0, π)`, with no
antipodal pair at `s₀` and every three centres at `s₀` linearly independent when `x = π/2`,
`s ↦ ω(S_Λ(X s))` is differentiable at `s₀` with derivative
`(d κ_d)^{−1} Σ_{i<j, x_j ≠ −x_i} ((H₁ − H₀)_ij / √(1 − A(s₀)_ij²)) ∫_{W(x_i, x_j)} 1_B Δ_ijΛ`,
everything evaluated at `X s₀` (`g_ij′ = (H₁ − H₀)_ij` along the segment). -/
theorem hasDerivAt_measureReal_capCombo_gramPath (hd : 3 ≤ d) {k : ℕ}
    (Λ : (Fin k → Bool) → Bool) {x : ℝ} (hx0 : 0 < x) (hxπ : x < π) {Y₀ Y₁ : Fin k → E d}
    (hY₀ : ∀ i, ‖Y₀ i‖ = 1) (hY₁ : ∀ i, ‖Y₁ i‖ = 1) (hi₀ : Function.Injective Y₀)
    (hi₁ : Function.Injective Y₁) {X : ℝ → Fin k → E d}
    (hX : ∀ s ∈ Icc (0 : ℝ) 1, Matrix.gram ℝ (X s) =
      gramSeg (Matrix.gram ℝ Y₀) (Matrix.gram ℝ Y₁) s)
    {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1)
    (hanti : x = π / 2 → ∀ i j, i ≠ j → X s₀ i ≠ -X s₀ j)
    (hT : x = π / 2 → ∀ a b c : Fin k, a < b → b < c →
      LinearIndependent ℝ ![X s₀ a, X s₀ b, X s₀ c]) :
    HasDerivAt (fun s => (omega d).real (capCombo (X s) (fun _ => x) Λ))
      (((d : ℝ) * kappa d)⁻¹ * ∑ i, ∑ j, if i < j ∧ X s₀ j ≠ -X s₀ i then
        (Matrix.gram ℝ Y₁ i j - Matrix.gram ℝ Y₀ i j) / √(1 - ⟪X s₀ i, X s₀ j⟫ ^ 2) *
          ∫ u, (ball (0 : E d) 1).indicator (pairJump Λ (X s₀) x i j) u
            ∂planeMeasure (wallDir (X s₀ i) (X s₀ j))
              (wallCentre (X s₀ i) (X s₀ j) (Real.cos x) (Real.cos x))
        else 0) s₀ := by
  obtain ⟨δ, hδ, X', hX's, hX'c, hX'g, hX'u, hev⟩ :=
    eventuallyEq_local_realisation
      (F := fun Y : Fin k → E d => (omega d).real (capCombo Y (fun _ => x) Λ))
      (fun L Y => measureReal_capCombo_linearIsometryEquiv L Y _ Λ) hY₀ hY₁ hX hs₀
  have hball : IsOpen (ball s₀ δ) := isOpen_ball
  have hmem : s₀ ∈ ball s₀ δ := mem_ball_self hδ
  have hc1 : ContDiffOn ℝ 1 X' (ball s₀ δ) := hX'c.of_le le_top
  have hinj : ∀ i j, i ≠ j → X' s₀ i ≠ X' s₀ j := by
    intro i j hij
    rw [hX's]
    exact gramPath_ne hY₀ hY₁ (Ioo_subset_Icc_self hs₀) (hX s₀ (Ioo_subset_Icc_self hs₀))
      (hi₀.ne hij) (hi₁.ne hij)
  have h := hasDerivAt_measureReal_capCombo_wall_of_contDiffOn hd Λ hx0 hxπ hball hc1 hX'u hmem
    hinj (by rw [hX's]; exact hanti) (by rw [hX's]; exact hT)
  -- the numerator `g_ij′` is `(H₁ − H₀)_ij`
  have hnum : ∀ i j, ⟪deriv X' s₀ i, X' s₀ j⟫ + ⟪X' s₀ i, deriv X' s₀ j⟫ =
      Matrix.gram ℝ Y₁ i j - Matrix.gram ℝ Y₀ i j := by
    intro i j
    have hdX : HasDerivAt X' (deriv X' s₀) s₀ :=
      ((hc1.differentiableOn one_ne_zero s₀ hmem).differentiableAt
        (hball.mem_nhds hmem)).hasDerivAt
    have hdi := hasDerivAt_pi.1 hdX i
    have hdj := hasDerivAt_pi.1 hdX j
    have h1 := hdi.inner ℝ hdj
    have h2 : (fun s => ⟪X' s i, X' s j⟫) =ᶠ[𝓝 s₀]
        fun s => gramSeg (Matrix.gram ℝ Y₀) (Matrix.gram ℝ Y₁) s i j := by
      filter_upwards [hball.mem_nhds hmem] with s hs
      rw [← hX'g s hs, Matrix.gram_apply]
    have h3 := (h1.congr_of_eventuallyEq h2.symm).unique
      (hasDerivAt_gramSeg_apply (Matrix.gram ℝ Y₀) (Matrix.gram ℝ Y₁) i j s₀)
    rw [← h3]
    ring
  have h' := h.congr_of_eventuallyEq hev
  convert h' using 2
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hnum i j, hX's]

/-! ### The code-contraction lemma for radii other than `0`, `π/2`, `π` -/

theorem capCombo_any_eq_iUnion {k : ℕ} (Y : Fin k → E d) (x : ℝ) :
    capCombo Y (fun _ => x) (fun v => decide (∃ m, v m = true)) = ⋃ i, cap (Y i) x := by
  ext u
  simp [mem_capCombo_iff]

theorem capCombo_all_eq_iInter {k : ℕ} (Y : Fin k → E d) (x : ℝ) :
    capCombo Y (fun _ => x) (fun v => decide (∀ m, v m = true)) = ⋂ i, cap (Y i) x := by
  ext u
  simp [mem_capCombo_iff]

/-- The common skeleton of both inequalities of the code-contraction lemma: along the Gram path from
`η` to `f`, at a radius `x ∈ (0, π) ∖ {π/2}`, `s ↦ ω(S_Λ(X s))` is monotone on `[0, 1]` in the
direction of the sign of `Δ_ijΛ`: if every `Δ_ijΛ` (`i < j`) is `≤ 0` the function is antitone, so
`ω(S_Λ(f)) ≤ ω(S_Λ(η))`; the `≥ 0` case is the mirror image. -/
theorem measureReal_capCombo_le_of_secondDiff_nonpos (hd : 3 ≤ d) {p : ℕ}
    (hpd : p ≤ d) (Λ : (Fin p → Bool) → Bool) (η f : Fin p → E d)
    (hη : ∀ i, ‖η i‖ = 1) (hf : ∀ i, ‖f i‖ = 1) (hηi : Function.Injective η)
    (hfi : Function.Injective f) (hle : ∀ i j, i < j → ⟪η i, η j⟫ ≤ ⟪f i, f j⟫) {x : ℝ}
    (hx0 : 0 < x) (hxπ : x < π) (hx2 : x ≠ π / 2) (σ : ℝ)
    (hΔ : ∀ i j : Fin p, i < j → ∀ v, σ * secondDiff Λ i j v ≤ 0) :
    σ * (omega d).real (capCombo f (fun _ => x) Λ) ≤
      σ * (omega d).real (capCombo η (fun _ => x) Λ) := by
  have hk : Fintype.card (Fin p) ≤ Module.finrank ℝ (E d) := by
    rw [Fintype.card_fin, finrank_euclideanSpace_fin]; exact hpd
  obtain ⟨X, hX0, hX1, hX⟩ := exists_gramPath η f hk
  set F : (Fin p → E d) → ℝ := fun Y => σ * (omega d).real (capCombo Y (fun _ => x) Λ) with hF
  have hFc : ContinuousOn F {Y | ∀ i, ‖Y i‖ = 1} :=
    continuousOn_const.mul (continuousOn_measureReal_capCombo (by omega) Λ x)
  have hinv : ∀ (L : E d ≃ₗᵢ[ℝ] E d) (Y : Fin p → E d), F (fun i => L (Y i)) = F Y :=
    fun L Y => by simp only [hF, measureReal_capCombo_linearIsometryEquiv L Y _ Λ]
  have hcont : ContinuousOn (fun s => F (X s)) (Icc 0 1) :=
    continuousOn_comp_gramPath hFc hinv hη hf hX
  have hderiv : ∀ s ∈ Ioo (0 : ℝ) 1, ∃ D ≤ 0, HasDerivAt (fun s => F (X s)) D s := by
    intro s hs
    have h := (hasDerivAt_measureReal_capCombo_gramPath hd Λ hx0 hxπ hη hf hηi hfi hX hs
      (fun h => absurd h hx2) (fun h => absurd h hx2)).const_mul σ
    refine ⟨_, ?_, h⟩
    rw [← mul_assoc, mul_comm σ, mul_assoc]
    refine mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 (by have := kappa_pos d; positivity)) ?_
    rw [Finset.mul_sum]
    refine Finset.sum_nonpos fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_nonpos fun j _ => ?_
    split_ifs with hij
    · rw [← mul_assoc, mul_comm σ, mul_assoc]
      refine mul_nonpos_of_nonneg_of_nonpos (div_nonneg ?_ (Real.sqrt_nonneg _)) ?_
      · rw [Matrix.gram_apply, Matrix.gram_apply]; exact sub_nonneg.2 (hle i j hij.1)
      · rw [← integral_const_mul]
        refine integral_nonpos fun u => ?_
        by_cases hu : u ∈ ball (0 : E d) 1
        · rw [indicator_of_mem hu]; exact hΔ i j hij.1 _
        · rw [indicator_of_notMem hu]; simp
    · rw [mul_zero]
  have hanti : AntitoneOn (fun s => F (X s)) (Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hcont ?_ ?_
    · rw [interior_Icc]
      intro s hs
      obtain ⟨D, -, hD⟩ := hderiv s hs
      exact hD.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      obtain ⟨D, hD0, hD⟩ := hderiv s hs
      rw [hD.deriv]; exact hD0
  have := hanti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  simpa only [hF, hX0, hX1] using this

end Sausage.Csikos

namespace Sausage.Csikos

/-! ### The code-contraction lemma -/

set_option linter.unusedVariables false in
/-- **The code-contraction lemma, the union inequality**: "Let `1 ≤ p ≤ d`, and let
`E = (η_1, …, η_p)` and `F = (f_1, …, f_p)` be `p`-tuples of pairwise distinct points of `S^{d−1}`
with `⟨f_i, f_j⟩ ≥ ⟨η_i, η_j⟩` for all `i < j`. Then for every `x ∈ [0, π]`,
`ω(⋃ cap(η_i, x)) ≥ ω(⋃ cap(f_i, x))`." The paper's proof: along the Gram path the derivative of the
union is `≤ 0` by the first-variation corollary and its table of Boolean coefficients
(`Δ_ijΛ = −1[r = 0]`) for `x ≠ π/2`; the radii `0`, `π/2`, `π` follow by continuity in `x`. -/
theorem cprime_union_gram {d p : ℕ} (hd : 3 ≤ d) (hp : 1 ≤ p) (hpd : p ≤ d) (η f : Fin p → E d)
    (hη : ∀ i, ‖η i‖ = 1) (hf : ∀ i, ‖f i‖ = 1) (hηi : Function.Injective η)
    (hfi : Function.Injective f) (hle : ∀ i j, i < j → ⟪η i, η j⟫ ≤ ⟪f i, f j⟫) {x : ℝ}
    (hx0 : 0 ≤ x) (hx : x ≤ π) :
    (omega d).real (⋃ i, cap (f i) x) ≤ (omega d).real (⋃ i, cap (η i) x) := by
  have key := le_on_Icc_of_le_on_Ioo_ne (a := 0) (b := π) (c := π / 2)
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    (continuousOn_measureReal_capCombo_radius (by omega) _ hf)
    (continuousOn_measureReal_capCombo_radius (by omega) _ hη)
    (fun y hy hy2 => by
      have := measureReal_capCombo_le_of_secondDiff_nonpos hd hpd
        (fun v => decide (∃ m, v m = true)) η f hη hf hηi hfi hle hy.1 hy.2 hy2 1
        (fun i j hij v => by
          rw [secondDiff_any hij.ne, one_mul]; split_ifs <;> norm_num)
      simpa only [one_mul] using this)
    x ⟨hx0, hx⟩
  simpa only [capCombo_any_eq_iUnion] using key

set_option linter.unusedVariables false in
/-- **The code-contraction lemma, the intersection inequality**: under the same hypotheses,
`ω(⋂ cap(f_i, x)) ≥ ω(⋂ cap(η_i, x))`. Same proof, with `Δ_ijΛ = 1[r = p − 2] ≥ 0`. -/
theorem cprime_inter_gram {d p : ℕ} (hd : 3 ≤ d) (hp : 1 ≤ p) (hpd : p ≤ d) (η f : Fin p → E d)
    (hη : ∀ i, ‖η i‖ = 1) (hf : ∀ i, ‖f i‖ = 1) (hηi : Function.Injective η)
    (hfi : Function.Injective f) (hle : ∀ i j, i < j → ⟪η i, η j⟫ ≤ ⟪f i, f j⟫) {x : ℝ}
    (hx0 : 0 ≤ x) (hx : x ≤ π) :
    (omega d).real (⋂ i, cap (η i) x) ≤ (omega d).real (⋂ i, cap (f i) x) := by
  have key := le_on_Icc_of_le_on_Ioo_ne (a := 0) (b := π) (c := π / 2)
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    (continuousOn_measureReal_capCombo_radius (by omega) _ hη)
    (continuousOn_measureReal_capCombo_radius (by omega) _ hf)
    (fun y hy hy2 => by
      have := measureReal_capCombo_le_of_secondDiff_nonpos hd hpd
        (fun v => decide (∀ m, v m = true)) η f hη hf hηi hfi hle hy.1 hy.2 hy2 (-1)
        (fun i j hij v => by
          rw [secondDiff_all hij.ne]; split_ifs <;> norm_num)
      simp only [neg_mul, one_mul, neg_le_neg_iff] at this
      exact this)
    x ⟨hx0, hx⟩
  simpa only [capCombo_all_eq_iInter] using key

end Sausage.Csikos
