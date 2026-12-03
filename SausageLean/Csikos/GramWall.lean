module

public import SausageLean.Csikos.GramTelescope

@[expose] public section

/-!
# The first-variation corollary in wall form: the derivative as a sum over the walls of pairs

The wall form of the paper's first-variation corollary (behind Csikós 2001, Theorem 5.1; the one-cap
input is the one-cap first-variation lemma in wall form), with the Boolean coefficients of its
table: for unit centres `x_1(t), …, x_k(t)` moving differentiably near `t₀` (velocities continuous
at `t₀`), pairwise distinct at `t₀`, a common radius `x ∈ (0, π)`, and hypothesis (T) at `t₀`
(`x ≠ π/2`, or every three centres linearly independent),
`d/dt ω(S_{X(t)})|_{t₀} = |S^{d−1}|^{−1} Σ_{i<j, x_j ≠ −x_i} (g_ij′ / sin γ_ij)
  ∫_{W(x_i, x_j)} Δ_ijΛ dV_{d−2}`,
with `g_ij = ⟨x_i, x_j⟩`, `g_ij′ = ⟨x_i′, x_j⟩ + ⟨x_i, x_j′⟩`, `sin γ_ij = √(1 − g_ij²)`, the wall
`W(x_i, x_j) = Ĥ_{x_i} ∩ Ĥ_{x_j} ∩ B^d` (`planeMeasure (wallDir x_i x_j) (wallCentre x_i x_j
(cos x) (cos x))`, restricted to the open unit ball), and `Δ_ijΛ = Λ(1,1) − Λ(1,0) − Λ(0,1) +
Λ(0,0)` in entries `i, j`, the other entries read at the wall point by half-space membership.
An antipodal pair contributes nothing (for `x ≠ π/2` its two boundary spheres are disjoint).

## The fixed statements

1. `secondDiff Λ i j v`, `pairJump Λ Y x i j u` (defs): the second difference `Δ_ijΛ` at the
   membership vector `v`, resp. at the half-space vector of the point `u`;
   `secondDiff_comm` (symmetric in `i ≠ j`).
2. `indep3_of_sorted`: (T) in the form "every three centres with increasing indices are linearly
   independent" (the paper's GP₃) gives independence of every three distinct centres, in any
   order. `facetNormal_ne_of_indep3`: then the facet normals in `a^⊥` of the other two centres
   are not `±` each other, which is `FacetsDistinct` at `x = π/2` (every facet passes through
   `0` there).
3. `labelFlux_entryJump_eq_wall`: at the pole `y_i`, the signed flux `Q_i` of
   `entryJump Λ i` is `(sin^{d−2}x / Z_d)^{−1} (d κ_d)^{−1} Σ_{m ≠ i, y_m ≠ −y_i}
   ⟨w, ν(y_i, y_m)⟩ ∫_{W(y_i, y_m)} 1_B Δ_imΛ`, provided the facets of the other centres in
   `y_i^⊥` are pairwise distinct (`facetsDistinct_of_T`). The antipodal others are absorbed as
   constant entries (they are constant on the boundary circle when `cos x ≠ 0`).
4. `sum_labelFlux_entryJump_eq_pairs`: the pairing. With tangent velocities (`⟨w_i, y_i⟩ = 0`),
   `⟨w_i, ν(y_i, y_j)⟩ + ⟨w_j, ν(y_j, y_i)⟩ = (⟨w_i, y_j⟩ + ⟨y_i, w_j⟩) / √(1 − ⟨y_i, y_j⟩²)`,
   and the two walls of a pair are one wall with the same label.
5. `hasDerivAt_measureReal_capCombo_wall`: **The first-variation corollary in wall form**, as above.
6. `secondDiff_any`, `secondDiff_all`, `secondDiff_layer`: the Boolean coefficients
   (the table of the first-variation corollary)
   `Δ_ij = −1[r = 0]` (union), `1[all others]` (intersection), `1[r = j−2] − 1[r = j−1]`
   (the layer `{#caps ≥ j}`), `r` the number of other entries that are `true`.
7. `measureReal_capCombo_linearIsometryEquiv`: `ω(S_{L Y}) = ω(S_Y)` for every linear isometry
   `L` (the invariance the Gram-path skeleton of the corollaries needs).
-/

open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace Real

noncomputable section

namespace Sausage.Csikos

variable {d : ℕ}

/-! ### Statement 1: the second difference -/

/-- The second difference `Δ_imΛ = Λ(1,1) − Λ(1,0) − Λ(0,1) + Λ(0,0)` in entries `i, m`, the
other entries taken from `v`. -/
def secondDiff {k : ℕ} (Λ : (Fin k → Bool) → Bool) (i m : Fin k) (v : Fin k → Bool) : ℝ :=
  entryJump Λ i (Function.update v m true) - entryJump Λ i (Function.update v m false)

/-- `Δ_imΛ` at the half-space vector of the point `u`: the label of the wall of the pair
`(i, m)`. -/
def pairJump {k : ℕ} (Λ : (Fin k → Bool) → Bool) (Y : Fin k → E d) (x : ℝ) (i m : Fin k)
    (u : E d) : ℝ :=
  secondDiff Λ i m (capHalfVec Y (fun _ => x) u)

theorem secondDiff_comm {k : ℕ} (Λ : (Fin k → Bool) → Bool) {i m : Fin k} (h : i ≠ m)
    (v : Fin k → Bool) : secondDiff Λ i m v = secondDiff Λ m i v := by
  simp only [secondDiff, entryJump, Function.update_comm h]
  ring

theorem pairJump_comm {k : ℕ} (Λ : (Fin k → Bool) → Bool) (Y : Fin k → E d) (x : ℝ)
    {i m : Fin k} (h : i ≠ m) (u : E d) : pairJump Λ Y x i m u = pairJump Λ Y x m i u :=
  secondDiff_comm Λ h _

/-- `secondDiff Λ i m` does not read entry `i` (nor `m`). -/
theorem secondDiff_congr {k : ℕ} (Λ : (Fin k → Bool) → Bool) (i m : Fin k)
    {v v' : Fin k → Bool} (h : ∀ m', m' ≠ i → v m' = v' m') :
    secondDiff Λ i m v = secondDiff Λ i m v' := by
  have hb : ∀ b : Bool, ∀ m', m' ≠ i →
      Function.update v m b m' = Function.update v' m b m' := by
    intro b m' hm'
    by_cases hmm : m' = m
    · subst hmm; simp
    · simp [Function.update_of_ne hmm, h m' hm']
  simp only [secondDiff, entryJump_congr Λ i (hb true), entryJump_congr Λ i (hb false)]

/-! ### Statement 2: hypothesis (T) and distinct facets -/

/-- Three vectors are linearly independent, in a form symmetric in the three. -/
def Indep3 (u v w : E d) : Prop :=
  ∀ α β γ : ℝ, α • u + β • v + γ • w = 0 → α = 0 ∧ β = 0 ∧ γ = 0

theorem indep3_of_linearIndependent {u v w : E d} (h : LinearIndependent ℝ ![u, v, w]) :
    Indep3 u v w := by
  intro α β γ hs
  have := Fintype.linearIndependent_iff.1 h ![α, β, γ] (by simpa [Fin.sum_univ_three] using hs)
  exact ⟨this 0, this 1, this 2⟩

theorem Indep3.swap12 {u v w : E d} (h : Indep3 u v w) : Indep3 v u w := by
  intro α β γ hs
  obtain ⟨h1, h2, h3⟩ := h β α γ (by rw [← hs]; abel)
  exact ⟨h2, h1, h3⟩

theorem Indep3.swap23 {u v w : E d} (h : Indep3 u v w) : Indep3 u w v := by
  intro α β γ hs
  obtain ⟨h1, h2, h3⟩ := h α γ β (by rw [← hs]; abel)
  exact ⟨h1, h3, h2⟩

/-- **Statement 2 (first half).** Independence of every three centres with increasing indices
gives independence of every three distinct centres, in any order. -/
theorem indep3_of_sorted {k : ℕ} {Y : Fin k → E d}
    (hT : ∀ a b c : Fin k, a < b → b < c → LinearIndependent ℝ ![Y a, Y b, Y c])
    {p q r : Fin k} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) : Indep3 (Y p) (Y q) (Y r) := by
  have h := fun a b c (h1 : a < b) (h2 : b < c) => indep3_of_linearIndependent (hT a b c h1 h2)
  rcases lt_or_gt_of_ne hpq with h1 | h1 <;> rcases lt_or_gt_of_ne hpr with h2 | h2 <;>
    rcases lt_or_gt_of_ne hqr with h3 | h3
  · exact h p q r h1 h3
  · exact (h p r q h2 h3).swap23
  · exact absurd (h1.trans h3) (not_lt.2 h2.le)
  · exact (h r p q h2 h1).swap12.swap23
  · exact (h q p r h1 h2).swap12
  · exact absurd (h2.trans h3) (not_lt.2 h1.le)
  · exact (h q r p h3 h2).swap23.swap12
  · exact ((h r q p h3 h1).swap12.swap23).swap12

/-- **Statement 2 (second half).** If `a, y, y′` are linearly independent, the facet normals of
`y` and `y′` in `a^⊥` are not `±` each other (`s = ±1`). -/
theorem facetNormal_ne_of_indep3 {a y y' : E d} (ha : ‖a‖ = 1) (hy : ‖y‖ = 1)
    (hya : y ≠ a ∧ y ≠ -a) (hli : Indep3 a y y') (s : ℝ) :
    (facetNormal a y : E d) ≠ s • (facetNormal a y' : E d) := by
  intro h
  rw [coe_facetNormal_eq ha y, coe_facetNormal_eq ha y'] at h
  set α := ‖(ℝ ∙ a)ᗮ.orthogonalProjectionOnto y‖⁻¹
  set α' := ‖(ℝ ∙ a)ᗮ.orthogonalProjectionOnto y'‖⁻¹
  have hα : α ≠ 0 := inv_ne_zero (norm_ne_zero_iff.2 (orthogonalProjectionOnto_ne_zero ha hy hya))
  have hs : (-(α * ⟪a, y⟫) - s * -(α' * ⟪a, y'⟫)) • a + α • y + (-(s * α')) • y' = 0 := by
    have := sub_eq_zero.2 h
    rw [← this]
    module
  exact hα (hli _ _ _ hs).2.1

/-- At `x = π/2` every facet height vanishes. -/
theorem facetHeight_pi_div_two (a y : E d) : facetHeight a (π / 2) y (π / 2) = 0 := by
  simp [facetHeight, Real.cos_pi_div_two]

/-! ### Statement 3: the signed flux about one pole as wall integrals -/

section OnePole

/-- `‖cos x · a + sin x · p‖² = cos² x + sin² x ‖p‖²` for unit `a` and `p ⊥ a`. -/
theorem norm_sq_cos_smul_add_sin_smul_of_orth {a p : E d} (ha : ‖a‖ = 1) (hp : ⟪p, a⟫ = 0)
    (x : ℝ) :
    ‖Real.cos x • a + Real.sin x • p‖ ^ 2 = Real.cos x ^ 2 + Real.sin x ^ 2 * ‖p‖ ^ 2 := by
  have haa : ⟪a, a⟫ = 1 := by rw [real_inner_self_eq_norm_sq, ha, one_pow]
  have hap : ⟪a, p⟫ = 0 := by rw [real_inner_comm]; exact hp
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq p]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, haa,
    hp, hap]
  ring

/-- The other centres that carry a facet at the pole `y_i`: `m ≠ i` and `y_m ≠ −y_i`. -/
abbrev FacetIdx {k : ℕ} (Y : Fin k → E d) (i : Fin k) := {m : Fin k // m ≠ i ∧ Y m ≠ -Y i}

/-- A membership vector of the facet-carrying centres, extended to all `k` entries: an
antipodal centre gets the constant `1[cos x ≤ −cos x]`, its membership on the boundary circle of
`cap(y_i, x)`; entry `i` gets the same constant (no label here reads it). -/
def facetExtend {k : ℕ} (Y : Fin k → E d) (x : ℝ) (i : Fin k) (b : FacetIdx Y i → Bool) :
    Fin k → Bool :=
  fun m => if h : m ≠ i ∧ Y m ≠ -Y i then b ⟨m, h⟩ else decide (Real.cos x ≤ -Real.cos x)

theorem facetExtend_update {k : ℕ} (Y : Fin k → E d) (x : ℝ) (i : Fin k)
    (b : FacetIdx Y i → Bool) (q : FacetIdx Y i) (t : Bool) :
    facetExtend Y x i (Function.update b q t) = Function.update (facetExtend Y x i b) q.1 t := by
  funext m
  by_cases hmq : m = q.1
  · rw [hmq]
    simp [facetExtend, q.2]
  · rw [Function.update_of_ne hmq]
    simp only [facetExtend]
    split_ifs with h
    · exact Function.update_of_ne (fun h' => hmq (congrArg Subtype.val h')) _ _
    · rfl

/-- **Statement 3: the signed flux about the pole `y_i` as wall integrals.** For `d ≥ 3`,
`0 < x < π`, unit pairwise distinct centres, and pairwise distinct facets (in `y_i^⊥`) of the
facet-carrying others (`hdist`):
`(sin^{d−2}x / Z_d) · Q_i(Y, w) = (d κ_d)^{−1} Σ_{m ≠ i, y_m ≠ −y_i} ⟨w, ν(y_i, y_m)⟩
  ∫_{W(y_i, y_m)} 1_B Δ_imΛ dV`.
The antipodal others are constant on the boundary circle (`facetExtend`); the flux is the
line-jump flux identity `integral_halfVec_mul_inner` in `y_i^⊥`, and each facet integral is a
wall integral (`integral_facet_subtype_eq_wall`, `wall_constant_toSphere`). -/
theorem labelFlux_entryJump_eq_wall (hd : 3 ≤ d) {k : ℕ} (Λ : (Fin k → Bool) → Bool) {x : ℝ}
    (hx0 : 0 < x) (hxπ : x < π) {Y : Fin k → E d} (hY : ∀ m, ‖Y m‖ = 1)
    (hinj : ∀ m m', m ≠ m' → Y m ≠ Y m') (i : Fin k)
    (hdist : ∀ m m', m ≠ i → m' ≠ i → Y m ≠ -Y i → Y m' ≠ -Y i → m ≠ m' →
      ¬ (facetNormal (Y i) (Y m) = facetNormal (Y i) (Y m') ∧
          facetHeight (Y i) x (Y m) x = facetHeight (Y i) x (Y m') x) ∧
      ¬ (facetNormal (Y i) (Y m) = -facetNormal (Y i) (Y m') ∧
          facetHeight (Y i) x (Y m) x = -facetHeight (Y i) x (Y m') x))
    (w : E d) :
    Real.sin x ^ (d - 2) / (∫ t in (0 : ℝ)..π, Real.sin t ^ (d - 2)) *
        labelFlux (entryJump Λ i) Y x (Y i) w =
      ((d : ℝ) * kappa d)⁻¹ * ∑ m, if m ≠ i ∧ Y m ≠ -Y i then
        ⟪w, (facetNormal (Y i) (Y m) : E d)⟫ *
          ∫ u, (ball (0 : E d) 1).indicator (pairJump Λ Y x i m) u
            ∂planeMeasure (wallDir (Y i) (Y m)) (wallCentre (Y i) (Y m) (Real.cos x) (Real.cos x))
        else 0 := by
  set a := Y i with ha_def
  have ha : ‖a‖ = 1 := hY i
  have ha0 : a ≠ 0 := fun h => by rw [h, norm_zero] at ha; exact zero_ne_one ha
  have hsx : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx0 hxπ
  have hW : Module.finrank ℝ (ℝ ∙ a)ᗮ = d - 1 := by
    have : Fact (Module.finrank ℝ (E d) = (d - 1) + 1) :=
      ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
    exact Submodule.finrank_orthogonal_span_singleton ha0
  have : Nontrivial (ℝ ∙ a)ᗮ := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hyaJ : ∀ q : FacetIdx Y i, Y q.1 ≠ a ∧ Y q.1 ≠ -a := fun q => ⟨hinj q.1 i q.2.1, q.2.2⟩
  set ν : FacetIdx Y i → (ℝ ∙ a)ᗮ := fun q => facetNormal a (Y q.1) with hν
  set c : FacetIdx Y i → ℝ := fun q => facetHeight a x (Y q.1) x with hc
  set ΛJ : (FacetIdx Y i → Bool) → ℝ := fun b => entryJump Λ i (facetExtend Y x i b) with hΛJ
  -- the half-space vector in `a`'s chart, extended, is the `capHalfVec` of the chart point
  have hext : ∀ p : (ℝ ∙ a)ᗮ, ∀ m, m ≠ i → facetExtend Y x i (halfVec ν c p) m =
      capHalfVec Y (fun _ => x) (Real.cos x • a + Real.sin x • (p : E d)) m := by
    intro p m hm
    by_cases hJ : m ≠ i ∧ Y m ≠ -Y i
    · simp only [facetExtend, hJ, ne_eq, not_false_eq_true, and_self, ↓reduceDIte, halfVec,
        capHalfVec, hν, hc]
      exact decide_eq_decide.2
        (le_inner_facetNormal_iff ha (hY m) ⟨hinj m i hm, hJ.2⟩ hx0 hxπ x p)
    · have hYm : Y m = -a := by
        by_contra h'
        exact hJ ⟨hm, h'⟩
      have hpa : ⟪(p : E d), a⟫ = 0 :=
        (Submodule.mem_orthogonal_singleton_iff_inner_left).1 p.2
      simp only [facetExtend, hJ, ↓reduceDIte, capHalfVec]
      rw [hYm]
      refine decide_eq_decide.2 ?_
      rw [inner_neg_right, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, ha, hpa]
      simp
  -- the integrand of `labelFlux` in the chart
  have hint : ∀ ξ : sphere (0 : (ℝ ∙ a)ᗮ) 1,
      entryJump Λ i (capHalfVec Y (fun _ => x) (geod a ((ξ : (ℝ ∙ a)ᗮ) : E d) x)) *
        ⟪((ξ : (ℝ ∙ a)ᗮ) : E d), w⟫ =
      ΛJ (halfVec ν c (ξ : (ℝ ∙ a)ᗮ)) *
        ⟪(ξ : (ℝ ∙ a)ᗮ), (ℝ ∙ a)ᗮ.orthogonalProjectionOnto w⟫ := by
    intro ξ
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
    congr 1
    exact entryJump_congr Λ i (fun m hm => (hext _ m hm).symm)
  have hdistJ : ∀ q q' : FacetIdx Y i, q ≠ q' →
      ¬ (ν q = ν q' ∧ c q = c q') ∧ ¬ (ν q = -ν q' ∧ c q = -c q') :=
    fun q q' h => hdist q.1 q'.1 q.2.1 q'.2.1 q.2.2 q'.2.2 (fun h' => h (Subtype.ext h'))
  have hflux := integral_halfVec_mul_inner (by rw [hW]; omega) ν
    (fun q => norm_facetNormal ha (hY q.1) (hyaJ q)) c hdistJ ΛJ
    ((ℝ ∙ a)ᗮ.orthogonalProjectionOnto w)
  unfold labelFlux
  simp_rw [hint]
  rw [hflux, ← toSphere_univ_toReal_eq_sphereAreaDim]
  -- each facet integral is a wall integral
  have hfacet : ∀ q : FacetIdx Y i,
      ∫ l : (ℝ ∙ ν q)ᗮ, (ball (0 : (ℝ ∙ a)ᗮ) 1).indicator (facetJump ΛJ ν c q) (c q • ν q + l) =
        (Real.sin x ^ (d - 2))⁻¹ • ∫ u, (ball (0 : E d) 1).indicator (pairJump Λ Y x i q.1) u
          ∂planeMeasure (wallDir a (Y q.1)) (wallCentre a (Y q.1) (Real.cos x) (Real.cos x)) := by
    intro q
    have hpos : ‖(ℝ ∙ a)ᗮ.orthogonalProjectionOnto (Y q.1)‖⁻¹ ≠ 0 :=
      inv_ne_zero (norm_ne_zero_iff.2 (orthogonalProjectionOnto_ne_zero ha (hY q.1) (hyaJ q)))
    rw [← integral_facet_subtype_eq_wall ha (hY q.1)
      (abs_inner_lt_one_of_ne ha (hY q.1) (hyaJ q).1 (hyaJ q).2) (ν q) hpos
      (coe_facetNormal_eq ha (Y q.1)) hsx (c q • ν q)
      (facetHeight_smul_facetNormal_inner ha (hY q.1) (hyaJ q) hx0 hxπ x)]
    refine integral_congr_ae (Eventually.of_forall fun l => ?_)
    dsimp only
    set p : (ℝ ∙ a)ᗮ := c q • ν q + l
    have hpa : ⟪(p : E d), a⟫ = 0 := (Submodule.mem_orthogonal_singleton_iff_inner_left).1 p.2
    have hiff : p ∈ ball (0 : (ℝ ∙ a)ᗮ) 1 ↔
        Real.cos x • a + Real.sin x • (p : E d) ∈ ball (0 : E d) 1 := by
      rw [mem_ball_zero_iff, mem_ball_zero_iff, ← Submodule.norm_coe,
        ← sq_lt_one_iff₀ (norm_nonneg _), ← sq_lt_one_iff₀ (norm_nonneg _),
        norm_sq_cos_smul_add_sin_smul_of_orth ha hpa]
      have hcs := Real.sin_sq_add_cos_sq x
      constructor <;> intro h <;> nlinarith [sq_nonneg (Real.sin x), sq_pos_of_pos hsx]
    have hjump : facetJump ΛJ ν c q p =
        pairJump Λ Y x i q.1 (Real.cos x • a + Real.sin x • (p : E d)) := by
      simp only [facetJump, hΛJ, facetExtend_update, pairJump]
      exact secondDiff_congr Λ i q.1 (hext p)
    by_cases hp : p ∈ ball (0 : (ℝ ∙ a)ᗮ) 1
    · rw [indicator_of_mem hp, indicator_of_mem (hiff.1 hp), hjump]
    · rw [indicator_of_notMem hp, indicator_of_notMem (fun h => hp (hiff.2 h))]
  simp_rw [hfacet, smul_eq_mul]
  rw [← wall_constant_toSphere (by omega) ha0 hsx.ne']
  -- the sum over the facet-carrying others is the sum over all others with an indicator
  have hsum : (∑ m, if m ≠ i ∧ Y m ≠ -a then
        ⟪w, (facetNormal a (Y m) : E d)⟫ *
          ∫ u, (ball (0 : E d) 1).indicator (pairJump Λ Y x i m) u
            ∂planeMeasure (wallDir a (Y m)) (wallCentre a (Y m) (Real.cos x) (Real.cos x))
        else 0) =
      ∑ q : FacetIdx Y i, ⟪w, (facetNormal a (Y q.1) : E d)⟫ *
          ∫ u, (ball (0 : E d) 1).indicator (pairJump Λ Y x i q.1) u
            ∂planeMeasure (wallDir a (Y q.1)) (wallCentre a (Y q.1) (Real.cos x) (Real.cos x)) := by
    rw [← Finset.sum_filter,
      Finset.sum_subtype (p := fun m : Fin k => m ≠ i ∧ Y m ≠ -a) _ (fun m => by simp)]
  rw [hsum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [real_inner_comm, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, real_inner_comm]
  ring

end OnePole

/-! ### Statement 2, continued: (T) gives distinct facets at every pole -/

/-- **Hypothesis (T) at the pole `y_i` gives distinct facets.** For unit, pairwise distinct
centres and `0 < x < π`: if `x ≠ π/2` (`facetsDistinct_of_eq_radius`), or if every three centres
`y_i, y_m, y_m′` are independent (`x = π/2`, where every facet passes through `0`), then the
facets in `y_i^⊥` of any two facet-carrying others are distinct. -/
theorem facetsDistinct_of_T {k : ℕ} {x : ℝ} (hx0 : 0 < x) (hxπ : x < π) {Y : Fin k → E d}
    (hY : ∀ m, ‖Y m‖ = 1) (hinj : ∀ m m', m ≠ m' → Y m ≠ Y m') (i : Fin k)
    (hT : x = π / 2 → ∀ m m', m ≠ i → m' ≠ i → m ≠ m' → Indep3 (Y i) (Y m) (Y m')) :
    ∀ m m', m ≠ i → m' ≠ i → Y m ≠ -Y i → Y m' ≠ -Y i → m ≠ m' →
      ¬ (facetNormal (Y i) (Y m) = facetNormal (Y i) (Y m') ∧
          facetHeight (Y i) x (Y m) x = facetHeight (Y i) x (Y m') x) ∧
      ¬ (facetNormal (Y i) (Y m) = -facetNormal (Y i) (Y m') ∧
          facetHeight (Y i) x (Y m) x = -facetHeight (Y i) x (Y m') x) := by
  intro m m' hm hm' ham ham' hmm
  have hya : Y m ≠ Y i ∧ Y m ≠ -Y i := ⟨hinj m i hm, ham⟩
  by_cases hx2 : x = π / 2
  · have hli := hT hx2 m m' hm hm' hmm
    refine ⟨fun h => ?_, fun h => ?_⟩
    · refine facetNormal_ne_of_indep3 (hY i) (hY m) hya hli 1 ?_
      rw [one_smul, h.1]
    · refine facetNormal_ne_of_indep3 (hY i) (hY m) hya hli (-1) ?_
      rw [neg_one_smul, h.1, Submodule.coe_neg]
  · have h2 := facetsDistinct_of_eq_radius (hY i) hx0 hxπ hx2 (y := ![Y m, Y m'])
      (fun j => by fin_cases j <;> simp [hY]) (fun j => by
        fin_cases j
        · exact hya
        · exact ⟨hinj m' i hm', ham'⟩)
      (by
        intro j j' hjj
        fin_cases j <;> fin_cases j'
        · rfl
        · exact absurd hjj (hinj m m' hmm)
        · exact absurd hjj (hinj m' m (Ne.symm hmm))
        · rfl)
      0 1 (by decide)
    simpa using h2

/-! ### Statement 4: pairing the two walls of each pair -/

/-- Splitting a symmetric, irreflexive double sum into pairs `i < j`. -/
theorem sum_sum_ite_eq_sum_pairs {k : ℕ} (p : Fin k → Fin k → Prop) [DecidableRel p]
    (hp : ∀ i j, p i j → p j i) (hirr : ∀ i, ¬ p i i) (g : Fin k → Fin k → ℝ) :
    ∑ i, ∑ j, (if p i j then g i j else 0) =
      ∑ i, ∑ j, if i < j ∧ p i j then g i j + g j i else 0 := by
  have h1 : ∀ i j, (if p i j then g i j else 0) =
      (if i < j ∧ p i j then g i j else 0) + (if j < i ∧ p i j then g i j else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · simp [h, not_lt.2 h.le]
    · subst h; simp [hirr]
    · simp [h, not_lt.2 h.le]
  simp_rw [h1, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => if j < i ∧ p i j then g i j else 0), ←
    Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i < j ∧ p i j
  · have h' : i < j ∧ p j i := ⟨h.1, hp i j h.2⟩
    simp [h, h']
  · have h' : ¬ (i < j ∧ p j i) := fun h' => h ⟨h'.1, hp j i h'.2⟩
    simp [h, h']

/-- With `⟨w, a⟩ = 0`: `⟨w, ν(a, y)⟩ = ⟨w, y⟩ / √(1 − ⟨a, y⟩²)`. -/
theorem inner_facetNormal_of_orth {a y w : E d} (ha : ‖a‖ = 1) (hy : ‖y‖ = 1)
    (hw : ⟪w, a⟫ = 0) : ⟪w, (facetNormal a y : E d)⟫ = ⟪w, y⟫ / √(1 - ⟪a, y⟫ ^ 2) := by
  have hn : ‖(ℝ ∙ a)ᗮ.orthogonalProjectionOnto y‖ = √(1 - ⟪a, y⟫ ^ 2) := by
    rw [← norm_sq_orthogonalProjectionOnto ha hy, Real.sqrt_sq (norm_nonneg _)]
  rw [coe_facetNormal_eq ha y, inner_add_right, real_inner_smul_right, real_inner_smul_right, hw,
    mul_zero, add_zero, hn, div_eq_inv_mul]

theorem wallDir_comm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (a y : V) :
    wallDir a y = wallDir y a := by
  unfold wallDir; rw [Set.pair_comm]

theorem wallCentre_comm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (a y : V)
    (c : ℝ) : wallCentre a y c c = wallCentre y a c c := by
  unfold wallCentre; rw [real_inner_comm a y]; abel

/-- **Statement 4: the pairing.** For unit, pairwise distinct centres with no antipodal pair if
`x = π/2`, hypothesis (T), and tangent velocities `⟨w_i, y_i⟩ = 0`:
`Σ_i (sin^{d−2}x / Z_d) Q_i(Y, w_i) = (d κ_d)^{−1} Σ_{i<j, y_j ≠ −y_i}
  ((⟨w_i, y_j⟩ + ⟨y_i, w_j⟩) / √(1 − ⟨y_i, y_j⟩²)) ∫_{W(y_i, y_j)} 1_B Δ_ijΛ dV`. -/
theorem sum_labelFlux_entryJump_eq_pairs (hd : 3 ≤ d) {k : ℕ} (Λ : (Fin k → Bool) → Bool)
    {x : ℝ} (hx0 : 0 < x) (hxπ : x < π) {Y : Fin k → E d} (hY : ∀ m, ‖Y m‖ = 1)
    (hinj : ∀ m m', m ≠ m' → Y m ≠ Y m')
    (hT : x = π / 2 → ∀ a b c : Fin k, a < b → b < c → LinearIndependent ℝ ![Y a, Y b, Y c])
    {w : Fin k → E d} (hw : ∀ i, ⟪w i, Y i⟫ = 0) :
    ∑ i, Real.sin x ^ (d - 2) / (∫ t in (0 : ℝ)..π, Real.sin t ^ (d - 2)) *
        labelFlux (entryJump Λ i) Y x (Y i) (w i) =
      ((d : ℝ) * kappa d)⁻¹ * ∑ i, ∑ j, if i < j ∧ Y j ≠ -Y i then
        (⟪w i, Y j⟫ + ⟪Y i, w j⟫) / √(1 - ⟪Y i, Y j⟫ ^ 2) *
          ∫ u, (ball (0 : E d) 1).indicator (pairJump Λ Y x i j) u
            ∂planeMeasure (wallDir (Y i) (Y j)) (wallCentre (Y i) (Y j) (Real.cos x) (Real.cos x))
        else 0 := by
  classical
  have hT' : ∀ i, x = π / 2 → ∀ m m', m ≠ i → m' ≠ i → m ≠ m' → Indep3 (Y i) (Y m) (Y m') :=
    fun i hx m m' hm hm' hmm => indep3_of_sorted (hT hx) (Ne.symm hm) (Ne.symm hm') hmm
  rw [Finset.sum_congr rfl fun i _ => labelFlux_entryJump_eq_wall hd Λ hx0 hxπ hY hinj i
    (facetsDistinct_of_T hx0 hxπ hY hinj i (hT' i)) (w i), ← Finset.mul_sum]
  congr 1
  set I : Fin k → Fin k → ℝ := fun i j => ∫ u, (ball (0 : E d) 1).indicator (pairJump Λ Y x i j) u
    ∂planeMeasure (wallDir (Y i) (Y j)) (wallCentre (Y i) (Y j) (Real.cos x) (Real.cos x))
    with hI
  have hIsymm : ∀ i j, i ≠ j → I j i = I i j := by
    intro i j hij
    have hpj : pairJump Λ Y x j i = pairJump Λ Y x i j :=
      funext fun u => pairJump_comm Λ Y x (Ne.symm hij) u
    simp only [hI, wallDir_comm (Y j), wallCentre_comm (Y j), hpj]
  have hsplit := sum_sum_ite_eq_sum_pairs (fun i j : Fin k => j ≠ i ∧ Y j ≠ -Y i)
    (fun i j h => ⟨Ne.symm h.1, fun h' => h.2 (by rw [h', neg_neg])⟩) (fun i h => h.1 rfl)
    (fun i j => ⟪w i, (facetNormal (Y i) (Y j) : E d)⟫ * I i j)
  rw [hsplit]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i < j
  · by_cases ha : Y j ≠ -Y i
    · have hne : j ≠ i := ne_of_gt hij
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hij, hne, ha⟩),
        ite_eq_left_of_eq_true _ _ (eq_true ⟨hij, ha⟩), hIsymm i j (Ne.symm hne),
        inner_facetNormal_of_orth (hY i) (hY j) (hw i),
        inner_facetNormal_of_orth (hY j) (hY i) (hw j), real_inner_comm (Y j) (Y i),
        real_inner_comm (w j) (Y i), ← add_mul, add_div]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => ha h.2.2),
        ite_eq_right_of_eq_false _ _ (eq_false fun h => ha h.2)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => hij h.1),
      ite_eq_right_of_eq_false _ _ (eq_false fun h => hij h.1)]

/-! ### Statement 5: the first-variation corollary in wall form -/

/-- **Statement 5: the first-variation corollary, derivative in wall form.**
`d ≥ 3`, `0 < x < π`, any Boolean `Λ` of any number
`k` of caps of the common radius `x`. Let the centres `X(t)_i` be unit and differentiable near `t₀`
with derivative `V(t)_i` continuous at `t₀`; at `t₀` let them be pairwise distinct, not antipodal
if `x = π/2`, and (hypothesis (T)) if `x = π/2` let every three of them be linearly independent.
Then `t ↦ ω(S_{X(t)})` is differentiable at `t₀` with derivative
`(d κ_d)^{−1} Σ_{i<j, x_j ≠ −x_i} (g_ij′ / √(1 − g_ij²)) ∫_{W(x_i, x_j)} 1_B Δ_ijΛ dV_{d−2}`,
where `g_ij = ⟨x_i, x_j⟩` and `g_ij′ = ⟨x_i′, x_j⟩ + ⟨x_i, x_j′⟩`, all at `t₀`. -/
theorem hasDerivAt_measureReal_capCombo_wall (hd : 3 ≤ d) {k : ℕ} (Λ : (Fin k → Bool) → Bool)
    {x : ℝ} (hx0 : 0 < x) (hxπ : x < π) {X V : ℝ → Fin k → E d} {t₀ : ℝ}
    (hunit : ∀ᶠ t in 𝓝 t₀, ∀ i, ‖X t i‖ = 1)
    (hderiv : ∀ᶠ t in 𝓝 t₀, ∀ i, HasDerivAt (fun s => X s i) (V t i) t)
    (hV : ContinuousAt V t₀) (hinj : ∀ i j, i ≠ j → X t₀ i ≠ X t₀ j)
    (hanti : x = π / 2 → ∀ i j, i ≠ j → X t₀ i ≠ -X t₀ j)
    (hT : x = π / 2 → ∀ a b c : Fin k, a < b → b < c →
      LinearIndependent ℝ ![X t₀ a, X t₀ b, X t₀ c]) :
    HasDerivAt (fun t => (omega d).real (capCombo (X t) (fun _ => x) Λ))
      (((d : ℝ) * kappa d)⁻¹ * ∑ i, ∑ j, if i < j ∧ X t₀ j ≠ -X t₀ i then
        (⟪V t₀ i, X t₀ j⟫ + ⟪X t₀ i, V t₀ j⟫) / √(1 - ⟪X t₀ i, X t₀ j⟫ ^ 2) *
          ∫ u, (ball (0 : E d) 1).indicator (pairJump Λ (X t₀) x i j) u
            ∂planeMeasure (wallDir (X t₀ i) (X t₀ j))
              (wallCentre (X t₀ i) (X t₀ j) (Real.cos x) (Real.cos x))
        else 0) t₀ := by
  have hX₀ : ∀ i, ‖X t₀ i‖ = 1 := hunit.self_of_nhds
  -- the velocities are tangent
  have htan : ∀ i, ⟪V t₀ i, X t₀ i⟫ = 0 := by
    intro i
    have hdi := hderiv.self_of_nhds i
    have h1 := hdi.inner ℝ hdi
    have h2 : (fun t => ⟪X t i, X t i⟫) =ᶠ[𝓝 t₀] fun _ => (1 : ℝ) :=
      hunit.mono fun t ht => by
        change ⟪X t i, X t i⟫ = 1
        rw [real_inner_self_eq_norm_sq, ht i, one_pow]
    have h3 := (h1.congr_of_eventuallyEq h2.symm).unique (hasDerivAt_const t₀ (1 : ℝ))
    have hc : ⟪V t₀ i, X t₀ i⟫ = ⟪X t₀ i, V t₀ i⟫ := real_inner_comm _ _
    linarith
  have h := hasDerivAt_measureReal_capCombo_flux hd Λ hx0 hxπ hunit hderiv hV hinj hanti
  rwa [sum_labelFlux_entryJump_eq_pairs hd Λ hx0 hxπ hX₀ hinj hT htan] at h

/-- **The first-variation corollary for a `C¹` motion on an open set** (the form the Gram path of
the corollaries supplies through a local realisation): `X` is `C¹` on an open `U ∋ t₀` and unit on
`U`; the velocities are `deriv X`. -/
theorem hasDerivAt_measureReal_capCombo_wall_of_contDiffOn (hd : 3 ≤ d) {k : ℕ}
    (Λ : (Fin k → Bool) → Bool) {x : ℝ} (hx0 : 0 < x) (hxπ : x < π) {X : ℝ → Fin k → E d}
    {U : Set ℝ} (hU : IsOpen U) (hXU : ContDiffOn ℝ 1 X U) (hunit : ∀ t ∈ U, ∀ i, ‖X t i‖ = 1)
    {t₀ : ℝ} (ht₀ : t₀ ∈ U) (hinj : ∀ i j, i ≠ j → X t₀ i ≠ X t₀ j)
    (hanti : x = π / 2 → ∀ i j, i ≠ j → X t₀ i ≠ -X t₀ j)
    (hT : x = π / 2 → ∀ a b c : Fin k, a < b → b < c →
      LinearIndependent ℝ ![X t₀ a, X t₀ b, X t₀ c]) :
    HasDerivAt (fun t => (omega d).real (capCombo (X t) (fun _ => x) Λ))
      (((d : ℝ) * kappa d)⁻¹ * ∑ i, ∑ j, if i < j ∧ X t₀ j ≠ -X t₀ i then
        (⟪deriv X t₀ i, X t₀ j⟫ + ⟪X t₀ i, deriv X t₀ j⟫) / √(1 - ⟪X t₀ i, X t₀ j⟫ ^ 2) *
          ∫ u, (ball (0 : E d) 1).indicator (pairJump Λ (X t₀) x i j) u
            ∂planeMeasure (wallDir (X t₀ i) (X t₀ j))
              (wallCentre (X t₀ i) (X t₀ j) (Real.cos x) (Real.cos x))
        else 0) t₀ := by
  have hev : ∀ᶠ t in 𝓝 t₀, t ∈ U := hU.mem_nhds ht₀
  have hderX : ∀ t ∈ U, HasDerivAt X (deriv X t) t := fun t ht =>
    ((hXU.differentiableOn one_ne_zero t ht).differentiableAt (hU.mem_nhds ht)).hasDerivAt
  refine hasDerivAt_measureReal_capCombo_wall hd Λ hx0 hxπ (hev.mono hunit)
    (hev.mono fun t ht i => hasDerivAt_pi.1 (hderX t ht) i) ?_ hinj hanti hT
  exact ((hXU.continuousOn_deriv_of_isOpen hU le_rfl).continuousAt (hU.mem_nhds ht₀))

/-! ### Statement 6: the Boolean coefficients -/

section Coefficients

variable {k : ℕ}

/-- The entries of `update (update v m b) i b'` other than `i, m` are those of `v`. -/
theorem update_update_apply_of_ne (v : Fin k → Bool) {i m m' : Fin k} (b b' : Bool)
    (hi : m' ≠ i) (hm : m' ≠ m) :
    Function.update (Function.update v m b) i b' m' = v m' := by
  rw [Function.update_of_ne hi, Function.update_of_ne hm]

/-- The value of `entryJump` in terms of the two values of `Λ`. -/
theorem secondDiff_eq {Λ : (Fin k → Bool) → Bool} {i m : Fin k} (v : Fin k → Bool) :
    secondDiff Λ i m v =
      ((if Λ (Function.update (Function.update v m true) i true) then 1 else 0) -
        (if Λ (Function.update (Function.update v m true) i false) then 1 else 0)) -
      ((if Λ (Function.update (Function.update v m false) i true) then 1 else 0) -
        (if Λ (Function.update (Function.update v m false) i false) then 1 else 0)) := rfl

/-- **Union.** For `Λ = any`: `Δ_imΛ = −1[no other entry is true]`. -/
theorem secondDiff_any {i m : Fin k} (h : i ≠ m) (v : Fin k → Bool) :
    secondDiff (fun v => decide (∃ m', v m' = true)) i m v =
      -(if ∀ m', m' ≠ i → m' ≠ m → v m' = false then 1 else 0) := by
  have key : ∀ b b' : Bool, (∃ m', Function.update (Function.update v m b) i b' m' = true) ↔
      (b' = true ∨ b = true ∨ ∃ m', m' ≠ i ∧ m' ≠ m ∧ v m' = true) := by
    intro b b'
    constructor
    · rintro ⟨m', hm'⟩
      by_cases hi : m' = i
      · subst hi; left; simpa using hm'
      · by_cases hm : m' = m
        · subst hm; right; left; simpa [Function.update_of_ne hi] using hm'
        · right; right
          exact ⟨m', hi, hm, by rwa [update_update_apply_of_ne v b b' hi hm] at hm'⟩
    · rintro (hb | hb | ⟨m', hi, hm, hv⟩)
      · exact ⟨i, by simpa using hb⟩
      · exact ⟨m, by simpa [Function.update_of_ne (Ne.symm h)] using hb⟩
      · exact ⟨m', by rwa [update_update_apply_of_ne v b b' hi hm]⟩
  rw [secondDiff_eq]
  by_cases hR : ∃ m', m' ≠ i ∧ m' ≠ m ∧ v m' = true
  · have hR' : ¬ ∀ m', m' ≠ i → m' ≠ m → v m' = false := by
      obtain ⟨m', hi, hm, hv⟩ := hR
      intro hall; have := hall m' hi hm; rw [hv] at this; exact Bool.noConfusion this
    simp [key, hR]
  · simp [key, hR]

/-- **Intersection.** For `Λ = all`: `Δ_imΛ = 1[every other entry is true]`. -/
theorem secondDiff_all {i m : Fin k} (h : i ≠ m) (v : Fin k → Bool) :
    secondDiff (fun v => decide (∀ m', v m' = true)) i m v =
      if ∀ m', m' ≠ i → m' ≠ m → v m' = true then 1 else 0 := by
  have key : ∀ b b' : Bool, (∀ m', Function.update (Function.update v m b) i b' m' = true) ↔
      (b' = true ∧ b = true ∧ ∀ m', m' ≠ i → m' ≠ m → v m' = true) := by
    intro b b'
    constructor
    · intro hall
      refine ⟨by simpa using hall i, by simpa [Function.update_of_ne (Ne.symm h)] using hall m,
        fun m' hi hm => ?_⟩
      have := hall m'
      rwa [update_update_apply_of_ne v b b' hi hm] at this
    · rintro ⟨hb', hb, hall⟩ m'
      by_cases hi : m' = i
      · subst hi; simpa using hb'
      · by_cases hm : m' = m
        · subst hm; simpa [Function.update_of_ne hi] using hb
        · rw [update_update_apply_of_ne v b b' hi hm]; exact hall m' hi hm
  rw [secondDiff_eq]
  by_cases hA : ∀ m', m' ≠ i → m' ≠ m → v m' = true <;> simp [key, hA]

/-- The number of `true` entries of `update (update v m b) i b'`. -/
theorem card_filter_update_update {i m : Fin k} (h : i ≠ m) (v : Fin k → Bool) (b b' : Bool) :
    (Finset.univ.filter fun m' => Function.update (Function.update v m b) i b' m' = true).card =
      (if b' then 1 else 0) + (if b then 1 else 0) +
        (Finset.univ.filter fun m' => m' ≠ i ∧ m' ≠ m ∧ v m' = true).card := by
  simp only [Finset.card_filter]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨Ne.symm h, Finset.mem_univ m⟩),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨Ne.symm h, Finset.mem_univ m⟩)]
  have hrest : ∀ m' ∈ ((Finset.univ.erase i).erase m),
      (if Function.update (Function.update v m b) i b' m' = true then 1 else 0) =
        (if m' ≠ i ∧ m' ≠ m ∧ v m' = true then 1 else 0) := by
    intro m' hm'
    obtain ⟨hm, hi⟩ : m' ≠ m ∧ m' ≠ i := by
      simp only [Finset.mem_erase] at hm'; exact ⟨hm'.1, hm'.2.1⟩
    rw [update_update_apply_of_ne v b b' hi hm]
    simp [hi, hm]
  rw [Finset.sum_congr rfl hrest]
  simp only [Function.update_self, Function.update_of_ne (Ne.symm h)]
  cases b <;> cases b' <;> simp [Ne.symm h]
  omega

/-- **Layers.** For `Λ = (#true entries ≥ j)`: `Δ_imΛ = 1[r + 2 = j] − 1[r + 1 = j]`, where `r` is
the number of other entries that are `true`; for `j ≥ 2` this is `1[r = j − 2] − 1[r = j − 1]`. -/
theorem secondDiff_layer {i m : Fin k} (h : i ≠ m) (j : ℕ) (v : Fin k → Bool) :
    secondDiff (fun v => decide (j ≤ (Finset.univ.filter fun m' => v m' = true).card)) i m v =
      (if (Finset.univ.filter fun m' => m' ≠ i ∧ m' ≠ m ∧ v m' = true).card + 2 = j then 1 else 0) -
        (if (Finset.univ.filter fun m' => m' ≠ i ∧ m' ≠ m ∧ v m' = true).card + 1 = j
          then 1 else 0) := by
  rw [secondDiff_eq]
  simp only [card_filter_update_update h, ite_true, ite_false, Bool.false_eq_true,
    decide_eq_true_eq]
  split_ifs <;> first | (exfalso; omega) | norm_num

end Coefficients

/-! ### Statement 7: invariance under linear isometries -/

open Classical in
/-- **Statement 7.** `ω(S_{L Y}) = ω(S_Y)` for every linear isometry `L` of `ℝ^d`, reflections
included: the invariance the Gram-path skeleton of the corollaries asks of `ω(S_Y)`. -/
theorem measureReal_capCombo_linearIsometryEquiv {k : ℕ} (L : E d ≃ₗᵢ[ℝ] E d)
    (Y : Fin k → E d) (r : Fin k → ℝ) (Λ : (Fin k → Bool) → Bool) :
    (omega d).real (capCombo (fun m => L (Y m)) r Λ) = (omega d).real (capCombo Y r Λ) := by
  set T : sphere (0 : E d) 1 → sphere (0 : E d) 1 := fun u => ⟨L.symm u, by simp⟩ with hT
  have hcap : ∀ (u : sphere (0 : E d) 1) (y : E d) (x : ℝ), u ∈ cap (L y) x ↔ T u ∈ cap y x := by
    intro u y x
    change InnerProductGeometry.angle (u : E d) (L y) ≤ x ↔
      InnerProductGeometry.angle (L.symm (u : E d)) y ≤ x
    rw [← L.toLinearIsometry.angle_map (L.symm (u : E d)) y]
    simp
  have hpre : capCombo (fun m => L (Y m)) r Λ = T ⁻¹' capCombo Y r Λ := by
    ext u
    rw [mem_preimage, mem_capCombo_iff, mem_capCombo_iff]
    have : (fun m => decide (u ∈ cap (L (Y m)) (r m))) = fun m => decide (T u ∈ cap (Y m) (r m)) :=
      funext fun m => decide_eq_decide.2 (hcap u (Y m) (r m))
    rw [this]
  rw [measureReal_def, measureReal_def, omega_eq_omegaOf, hpre]
  congr 1
  exact omegaOf_preimage_linearIsometryEquiv L.symm (measurableSet_capCombo Y r Λ)

end Sausage.Csikos
