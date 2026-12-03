module

public import SausageLean.Basic

@[expose] public section

/-!
# The flat walls of two caps (the wall half of the master lemma for Csikós's wall formula)

Csikós 2001, Theorem 5.1, writes the derivative of the volume of a flower as a sum over pairs of
centres of the `(n − 2)`-volumes of flat walls: pieces of `Ĥ_i ∩ Ĥ_j ∩ B^n`, where
`Ĥ_y = {v : ⟨v, y⟩ = cos r}` is the hyperplane of the boundary of `cap(y, r)` and `B^n` the unit
ball. The paper uses that formula through the code-contraction lemma, the profile-rate lemma, the
layer-variation lemma and the wall-parts lemma, and its census bridge (the Csikós-type union
theorem) in dimension `d + 2`. This file supplies the walls themselves: the volume on an affine
plane, the geometry of the plane of two caps, the traces of the other caps on it, the two-cap wall
ball, and the change of variables from the facets in `a^⊥` (where the section term of the moving-cap
derivative is integrated along lines) to the walls. Everything is stated in an arbitrary
finite-dimensional real inner product space `V` of dimension `n`, so it applies to `E d` and to
`E (d + 2)` alike.

## The fixed statements

1. `planeMeasure K o` (def): Lebesgue measure of the subspace `K` (the Haar measure of the inner
   product space `K`, which gives an orthonormal parallelepiped volume 1) pushed forward by
   `k ↦ o + k`; the `(dim K)`-volume of the plane `o + K` as a measure on `V`. It depends only on
   the plane (`planeMeasure_eq_of_sub_mem`) and lives on it (`planeMeasure_compl_plane`);
   integrals against it are integrals over `K` (`integral_planeMeasure`).
2. `map_homothety_planeMeasure`, `planeMeasure_homothety_apply`,
   `integral_comp_homothety_planeMeasure`: under `v ↦ p + c v` (`c ≠ 0`) the plane measure of
   `o + K` becomes `|c|^{−dim K}` times that of `(p + c o) + K`. Consumed by 8 below (`c = sin x`)
   and by the homogeneity lemma of the census bridge (`c = μ`, all cosines scaled by `μ`).
3. `map_linearIsometry_planeMeasure`: a linear isometry `f` carries the plane measure of `o + K`
   to that of `f o + f(K)`. Transports a plane measure computed on the subtype `a^⊥` to the
   ambient space, and moves walls by rotations.
4. `planeMeasure_closedBall`, `planeMeasure_closedBall_toReal` (`dim K ≥ 1`, `o ⊥ K`,
   `ρ ≥ 0`): the plane meets `B(0, ρ)` in a ball of radius `√(ρ² − ‖o‖²)`, of volume
   `√(ρ² − ‖o‖²)^{dim K} κ_{dim K}`.
5. The plane of two caps (unit `a`, `y`, `|⟨a, y⟩| < 1`, which `abs_inner_lt_one_of_ne` gives for
   `y ≠ ±a`): `wallDir a y = {a, y}^⊥` (dimension `n − 2`, `finrank_wallDir`) and the centre
   `wallCentre a y c_a c_y ∈ span{a, y}` with `⟨centre, a⟩ = c_a`, `⟨centre, y⟩ = c_y`.
   `mem_wallPlane_iff`: `{v : ⟨v, a⟩ = c_a, ⟨v, y⟩ = c_y} = centre + {a, y}^⊥`;
   `planeMeasure_wallDir_eq`: any base point of the plane gives the same measure, so the facet
   `{ξ ⊥ a, ⟨ξ, ν⟩ = h}` for any normal `ν = α y + β a` (`wallDir_smul_add`) is covered;
   `norm_sq_wallCentre`: `‖centre‖² = (c_a² − 2g c_a c_y + c_y²)/(1 − g²)`, `g = ⟨a, y⟩`.
   Consumed by the wall form of the one-moving-cap derivative and of its all-pairs corollary.
6. The other caps on the wall (the wall-parts lemma): `inner_add_of_mem_wallDir`
   (`⟨o + k, z⟩ = ⟨o, z⟩ + ⟨k, P z⟩` for `k` in the wall's direction, so `cap(z, r)` cuts the wall
   in a half-space), with `starProjection_wallDir` (`P z = z − centre(⟨z, a⟩, ⟨z, y⟩)`),
   `norm_sq_starProjection_wallDir` (the paper's `c_m²`) and `inner_starProjection_wallDir`
   (the paper's `g_{mm′} − π_{mm′}`); with equal radii `inner_wallCentre_same`
   (`⟨centre, z⟩ = c (⟨a, z⟩ + ⟨y, z⟩)/(1 + g)`, the paper's cut `τ_m cos x` after division by
   `c_m`). Consumed by the identification of the exact wall parts `V^{(r)}` at `d = 5`.
7. The two-cap wall ball, equal radii: `wallBall_toReal` (radius `√(1 − 2c²/(1 + g))`, the
   paper's `ρ`) and `wallBall_div_sphereArea`
   (`V_{n−2}(Ĥ_a ∩ Ĥ_y ∩ B^n)/(n κ_n) = (1/2π)(1 − cos²x/cos²(γ/2))₊^{(n−2)/2}`, the `v_d(x, γ)`
   of the profile-rate lemma, `γ = ∠(a, y) < π` by `angle_lt_pi_of_abs_inner_lt_one`). Consumed by
   the profile-rate lemma (each wall part is at most the wall ball).
8. `integral_facet_eq_wall` (`sin x > 0`): the map `ξ ↦ cos x · a + sin x · ξ` sends the facet
   `centre(0, h) + {a, y}^⊥` of `a^⊥` onto the wall plane with cosines `cos x`,
   `cos x ⟨a, y⟩ + sin x · h`, and
   `∫ g(cos x · a + sin x · ξ) dV(ξ) = sin^{−(n−2)}x ∫_wall g dV`. With the facet height of
   `cap(y, r)` (`facet_height_wall_cosine`) the second cosine is `cos r`; the unit ball of `a^⊥`
   goes to `B^n` (`norm_cos_smul_add_sin_smul_le_one_iff`).
9. `integral_sin_pow_mul_sphereArea` (`n ≥ 2`): `(∫_0^π sin^{n−2}) · (n − 1) κ_{n−1} = n κ_n`,
   i.e. `Z_n |S^{n−2}| = |S^{n−1}|`, and `wall_constant`, the assembled constant
   `(sin^{n−2}x / Z_n) · |S^{n−2}|^{−1} · sin^{−(n−2)}x = 1/(n κ_n)` of the wall formula.

No Dirichlet–Voronoi cell, general-position hypothesis or perturbation of the radii appears: a
wall part is a Boolean combination of half-spaces of a ball in a plane, which 5–6 describe.
-/

open MeasureTheory Metric Set Module
open scoped RealInnerProductSpace Real ENNReal

noncomputable section

namespace Sausage

namespace Csikos

/-! ### The plane of two caps -/

section Geometry

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The direction `{a, y}^⊥` of the wall plane `{v : ⟨v, a⟩ = c_a, ⟨v, y⟩ = c_y}`. -/
def wallDir (a y : V) : Submodule ℝ V := (Submodule.span ℝ {a, y})ᗮ

/-- The point of the wall plane `{v : ⟨v, a⟩ = c_a, ⟨v, y⟩ = c_y}` in `span{a, y}`, i.e. the
point nearest the origin: `α a + β y` with `α = (c_a − g c_y)/(1 − g²)`,
`β = (c_y − g c_a)/(1 − g²)`, `g = ⟨a, y⟩`. -/
def wallCentre (a y : V) (ca cy : ℝ) : V :=
  ((ca - ⟪a, y⟫ * cy) / (1 - ⟪a, y⟫ ^ 2)) • a + ((cy - ⟪a, y⟫ * ca) / (1 - ⟪a, y⟫ ^ 2)) • y

theorem mem_wallDir_iff {a y k : V} : k ∈ wallDir a y ↔ ⟪a, k⟫ = 0 ∧ ⟪y, k⟫ = 0 := by
  rw [wallDir, Submodule.mem_orthogonal]
  constructor
  · intro h
    exact ⟨h a (Submodule.subset_span (by simp)), h y (Submodule.subset_span (by simp))⟩
  · rintro ⟨ha, hy⟩ u hu
    obtain ⟨s, t, rfl⟩ := Submodule.mem_span_pair.1 hu
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, ha, hy]
    ring

theorem one_sub_inner_sq_pos {a y : V} (hg : |⟪a, y⟫| < 1) : 0 < 1 - ⟪a, y⟫ ^ 2 := by
  have := abs_lt.1 hg
  nlinarith

/-- Unit vectors `y ≠ ±a` satisfy `|⟨a, y⟩| < 1`, the hypothesis of the wall lemmas. -/
theorem abs_inner_lt_one_of_ne {a y : V} (ha : ‖a‖ = 1) (hy : ‖y‖ = 1) (h1 : y ≠ a)
    (h2 : y ≠ -a) : |⟪a, y⟫| < 1 := by
  refine lt_of_le_of_ne ?_ fun h => ?_
  · simpa [ha, hy] using abs_real_inner_le_norm a y
  · rcases abs_eq (zero_le_one' ℝ) |>.1 h with h | h
    · exact h1 ((inner_eq_one_iff_of_norm_eq_one ha hy).1 h).symm
    · have : ⟪a, -y⟫ = 1 := by rw [inner_neg_right, h, neg_neg]
      have := (inner_eq_one_iff_of_norm_eq_one ha (by rw [norm_neg, hy])).1 this
      exact h2 (by rw [this, neg_neg])

theorem linearIndependent_pair_of_abs_inner_lt_one {a y : V} (ha : ‖a‖ = 1) (hy : ‖y‖ = 1)
    (hg : |⟪a, y⟫| < 1) : LinearIndependent ℝ ![a, y] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have h1 : ⟪s • a + t • y, a⟫ = 0 := by rw [hst, inner_zero_left]
  have h2 : ⟪s • a + t • y, y⟫ = 0 := by rw [hst, inner_zero_left]
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq, ha,
    real_inner_comm] at h1
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    hy] at h2
  have hpos := one_sub_inner_sq_pos hg
  have ht : t * (1 - ⟪a, y⟫ ^ 2) = 0 := by linear_combination h2 - ⟪a, y⟫ * h1
  have ht0 : t = 0 := (mul_eq_zero.1 ht).resolve_right hpos.ne'
  refine ⟨?_, ht0⟩
  rw [ht0] at h1
  linarith

theorem angle_lt_pi_of_abs_inner_lt_one {a y : V} (ha : ‖a‖ = 1) (hy : ‖y‖ = 1)
    (hg : |⟪a, y⟫| < 1) : InnerProductGeometry.angle a y < π := by
  refine lt_of_le_of_ne (InnerProductGeometry.angle_le_pi a y) fun h => ?_
  have := InnerProductGeometry.cos_angle a y
  rw [h, Real.cos_pi, ha, hy, mul_one, div_one] at this
  rw [← this] at hg
  norm_num at hg

theorem inner_wallCentre (a y z : V) (ca cy : ℝ) :
    ⟪wallCentre a y ca cy, z⟫ =
      ((ca - ⟪a, y⟫ * cy) * ⟪a, z⟫ + (cy - ⟪a, y⟫ * ca) * ⟪y, z⟫) / (1 - ⟪a, y⟫ ^ 2) := by
  rw [wallCentre, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  ring

theorem inner_wallCentre_left {a y : V} (ha : ‖a‖ = 1) (hg : |⟪a, y⟫| < 1) (ca cy : ℝ) :
    ⟪wallCentre a y ca cy, a⟫ = ca := by
  have h1 := (one_sub_inner_sq_pos hg).ne'
  rw [inner_wallCentre, real_inner_self_eq_norm_sq, ha, real_inner_comm a y]
  field_simp
  ring

theorem inner_wallCentre_right {a y : V} (hy : ‖y‖ = 1) (hg : |⟪a, y⟫| < 1) (ca cy : ℝ) :
    ⟪wallCentre a y ca cy, y⟫ = cy := by
  have h1 := (one_sub_inner_sq_pos hg).ne'
  rw [inner_wallCentre, real_inner_self_eq_norm_sq, hy]
  field_simp
  ring

theorem wallCentre_mem_span (a y : V) (ca cy : ℝ) :
    wallCentre a y ca cy ∈ Submodule.span ℝ {a, y} :=
  Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

/-- The centre is orthogonal to the wall's direction, so it is the plane's point nearest `0`. -/
theorem inner_wallCentre_of_mem_wallDir {a y k : V} (hk : k ∈ wallDir a y) (ca cy : ℝ) :
    ⟪wallCentre a y ca cy, k⟫ = 0 :=
  Submodule.inner_right_of_mem_orthogonal (wallCentre_mem_span a y ca cy) hk

theorem norm_sq_wallCentre {a y : V} (ha : ‖a‖ = 1) (hy : ‖y‖ = 1) (hg : |⟪a, y⟫| < 1)
    (ca cy : ℝ) :
    ‖wallCentre a y ca cy‖ ^ 2 =
      (ca ^ 2 - 2 * ⟪a, y⟫ * ca * cy + cy ^ 2) / (1 - ⟪a, y⟫ ^ 2) := by
  have h1 := (one_sub_inner_sq_pos hg).ne'
  rw [← real_inner_self_eq_norm_sq]
  nth_rewrite 2 [wallCentre]
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, inner_wallCentre_left ha hg,
    inner_wallCentre_right hy hg]
  field_simp
  ring

/-- **Affine images of the centre.** `p a + s · centre(c_a, c_y) = centre(p + s c_a, p g + s c_y)`:
the map `ξ ↦ cos x · a + sin x · ξ` sends the facet centre to the wall centre, and `p = 0` is
the homothety. -/
theorem smul_add_smul_wallCentre {a y : V} (hg : |⟪a, y⟫| < 1) (p s ca cy : ℝ) :
    p • a + s • wallCentre a y ca cy = wallCentre a y (p + s * ca) (p * ⟪a, y⟫ + s * cy) := by
  have h1 := (one_sub_inner_sq_pos hg).ne'
  simp only [wallCentre, smul_add, smul_smul]
  match_scalars <;> field_simp <;> ring

/-- The centre is linear in the cosines: `centre(s c_a, s c_y) = s · centre(c_a, c_y)`. -/
theorem wallCentre_smul (a y : V) (s ca cy : ℝ) :
    wallCentre a y (s * ca) (s * cy) = s • wallCentre a y ca cy := by
  simp only [wallCentre, smul_add, smul_smul]
  congr 2 <;> ring

/-- The plane `{v : ⟨v, a⟩ = c_a, ⟨v, y⟩ = c_y}` is `centre + {a, y}^⊥`. -/
theorem mem_wallPlane_iff {a y : V} (ha : ‖a‖ = 1) (hy : ‖y‖ = 1) (hg : |⟪a, y⟫| < 1)
    (ca cy : ℝ) (v : V) :
    (⟪v, a⟫ = ca ∧ ⟪v, y⟫ = cy) ↔ v - wallCentre a y ca cy ∈ wallDir a y := by
  rw [mem_wallDir_iff, inner_sub_right, inner_sub_right, real_inner_comm v a, real_inner_comm v y,
    real_inner_comm (wallCentre a y ca cy) a, real_inner_comm (wallCentre a y ca cy) y,
    inner_wallCentre_left ha hg, inner_wallCentre_right hy hg, sub_eq_zero, sub_eq_zero]

/-- Replacing `y` by `α y + β a` (`α ≠ 0`, e.g. the unit normal `(y − ⟨a,y⟩a)/|·|`) does not
change the wall's direction. -/
theorem wallDir_smul_add {a y : V} {α : ℝ} (hα : α ≠ 0) (β : ℝ) :
    wallDir a (α • y + β • a) = wallDir a y := by
  ext k
  rw [mem_wallDir_iff, mem_wallDir_iff, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rw [h1, mul_zero, add_zero] at h2
    exact (mul_eq_zero.1 h2).resolve_left hα
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by rw [h1, h2]; ring⟩

/-- An antipodal pair has no wall off the equator: `⟨v, a⟩ = c` and `⟨v, −a⟩ = c` force
`c = 0`. -/
theorem eq_zero_of_inner_eq_of_inner_neg_eq {a v : V} {c : ℝ} (h1 : ⟪v, a⟫ = c)
    (h2 : ⟪v, -a⟫ = c) : c = 0 := by
  rw [inner_neg_right, h1] at h2
  linarith

theorem inner_wallCentre_same {a y : V} (hg : |⟪a, y⟫| < 1) (c : ℝ) (z : V) :
    ⟪wallCentre a y c c, z⟫ = c * (⟪a, z⟫ + ⟪y, z⟫) / (1 + ⟪a, y⟫) := by
  have h := abs_lt.1 hg
  have h1 : 1 + ⟪a, y⟫ ≠ 0 := by linarith
  have h2 : 1 - ⟪a, y⟫ ≠ 0 := by linarith
  rw [inner_wallCentre, show 1 - ⟪a, y⟫ ^ 2 = (1 - ⟪a, y⟫) * (1 + ⟪a, y⟫) by ring]
  field_simp

theorem norm_sq_wallCentre_same {a y : V} (ha : ‖a‖ = 1) (hy : ‖y‖ = 1) (hg : |⟪a, y⟫| < 1)
    (c : ℝ) : ‖wallCentre a y c c‖ ^ 2 = 2 * c ^ 2 / (1 + ⟪a, y⟫) := by
  have h := abs_lt.1 hg
  have h1 : 1 + ⟪a, y⟫ ≠ 0 := by linarith
  have h2 : 1 - ⟪a, y⟫ ≠ 0 := by linarith
  rw [norm_sq_wallCentre ha hy hg, show 1 - ⟪a, y⟫ ^ 2 = (1 - ⟪a, y⟫) * (1 + ⟪a, y⟫) by ring]
  field_simp
  ring

/-- Points of `a^⊥` and the map `ξ ↦ cos x · a + sin x · ξ`: `‖·‖² = cos²x + sin²x ‖ξ‖²`. -/
theorem norm_sq_cos_smul_add_sin_smul {a ξ : V} (ha : ‖a‖ = 1) (hξ : ⟪a, ξ⟫ = 0) (x : ℝ) :
    ‖Real.cos x • a + Real.sin x • ξ‖ ^ 2 = Real.cos x ^ 2 + Real.sin x ^ 2 * ‖ξ‖ ^ 2 := by
  have h0 : ⟪Real.cos x • a, Real.sin x • ξ⟫ = 0 := by
    rw [real_inner_smul_left, real_inner_smul_right, hξ, mul_zero, mul_zero]
  have := norm_add_sq_eq_norm_sq_add_norm_sq_real h0
  rw [sq, sq, sq, this, norm_smul, norm_smul, ha, Real.norm_eq_abs, Real.norm_eq_abs]
  nlinarith [sq_abs (Real.cos x), sq_abs (Real.sin x)]

/-- So for `sin x ≠ 0` the map carries the unit ball of `a^⊥` onto `Ĥ_a ∩ B^n`:
`‖cos x · a + sin x · ξ‖ ≤ 1 ↔ ‖ξ‖ ≤ 1`. -/
theorem norm_cos_smul_add_sin_smul_le_one_iff {a ξ : V} (ha : ‖a‖ = 1) (hξ : ⟪a, ξ⟫ = 0)
    {x : ℝ} (hx : Real.sin x ≠ 0) : ‖Real.cos x • a + Real.sin x • ξ‖ ≤ 1 ↔ ‖ξ‖ ≤ 1 := by
  have h := norm_sq_cos_smul_add_sin_smul ha hξ x
  have hs : 0 < Real.sin x ^ 2 := by positivity
  rw [← sq_le_one_iff₀ (norm_nonneg _), h, ← sq_le_one_iff₀ (norm_nonneg ξ)]
  constructor <;> intro h' <;> nlinarith [Real.sin_sq_add_cos_sq x]

/-- The facet height of `cap(y, r)` makes the wall's second cosine `cos r`. -/
theorem facet_height_wall_cosine {x : ℝ} (hx : Real.sin x ≠ 0) (g cr : ℝ) :
    Real.cos x * g + Real.sin x * ((cr - Real.cos x * g) / Real.sin x) = cr := by
  field_simp
  ring

/-! ### The other caps on the wall -/

variable [FiniteDimensional ℝ V]

/-- The wall plane has dimension `n − 2`. -/
theorem finrank_wallDir {a y : V} (ha : ‖a‖ = 1) (hy : ‖y‖ = 1) (hg : |⟪a, y⟫| < 1) :
    finrank ℝ (wallDir a y) = finrank ℝ V - 2 := by
  have hli := linearIndependent_pair_of_abs_inner_lt_one ha hy hg
  have h2 : finrank ℝ (Submodule.span ℝ {a, y}) = 2 := by
    have := finrank_span_eq_card hli
    rwa [Matrix.range_cons_cons_empty, Fintype.card_fin] at this
  have := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {a, y})
  rw [wallDir]
  omega

/-- The projection of `z` onto the wall's direction is `z` minus its projection onto
`span{a, y}`, and the latter is the wall centre with cosines `⟨z, a⟩`, `⟨z, y⟩`. -/
theorem starProjection_wallDir {a y : V} (ha : ‖a‖ = 1) (hy : ‖y‖ = 1) (hg : |⟪a, y⟫| < 1)
    (z : V) :
    (wallDir a y).starProjection z = z - wallCentre a y ⟪z, a⟫ ⟪z, y⟫ := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (K := wallDir a y) ?_ ?_
  · rw [← mem_wallPlane_iff ha hy hg]
    exact ⟨rfl, rfl⟩
  · intro w hw
    rw [sub_sub_cancel]
    exact inner_wallCentre_of_mem_wallDir hw _ _

theorem starProjection_wallDir_mem {a y : V} (ha : ‖a‖ = 1) (hy : ‖y‖ = 1)
    (hg : |⟪a, y⟫| < 1) (z : V) : (wallDir a y).starProjection z ∈ wallDir a y := by
  rw [starProjection_wallDir ha hy hg, ← mem_wallPlane_iff ha hy hg]
  exact ⟨rfl, rfl⟩

/-- On the wall, `⟨o + k, z⟩ = ⟨o, z⟩ + ⟨k, P z⟩`, `P` the projection onto `{a, y}^⊥`: the cap
`{⟨·, z⟩ ≥ c}` cuts the wall `o + {a, y}^⊥` in the half-space `⟨k, P z⟩ ≥ c − ⟨o, z⟩`. -/
theorem inner_add_of_mem_wallDir {a y : V} (o z : V) {k : V} (hk : k ∈ wallDir a y) :
    ⟪o + k, z⟫ = ⟪o, z⟫ + ⟪k, (wallDir a y).starProjection z⟫ := by
  rw [inner_add_left, ← Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.2 hk]

/-- `‖P z‖² = ‖z‖² − ‖proj_{span{a,y}} z‖²`; for unit `z` this is the paper's
`c_m² = (1 − g² − g_am² − g_ym² + 2g g_am g_ym)/(1 − g²)`. -/
theorem norm_sq_starProjection_wallDir {a y : V} (ha : ‖a‖ = 1) (hy : ‖y‖ = 1)
    (hg : |⟪a, y⟫| < 1) (z : V) :
    ‖(wallDir a y).starProjection z‖ ^ 2 =
      ‖z‖ ^ 2 - (⟪a, z⟫ ^ 2 - 2 * ⟪a, y⟫ * ⟪a, z⟫ * ⟪y, z⟫ + ⟪y, z⟫ ^ 2) / (1 - ⟪a, y⟫ ^ 2) := by
  have hP := starProjection_wallDir_mem ha hy hg z
  have h0 : ⟪(wallDir a y).starProjection z, wallCentre a y ⟪z, a⟫ ⟪z, y⟫⟫ = 0 := by
    rw [real_inner_comm]; exact inner_wallCentre_of_mem_wallDir hP _ _
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_real h0
  rw [starProjection_wallDir ha hy hg, sub_add_cancel] at h
  rw [starProjection_wallDir ha hy hg]
  have hn := norm_sq_wallCentre ha hy hg ⟪z, a⟫ ⟪z, y⟫
  rw [real_inner_comm a z, real_inner_comm y z] at hn h ⊢
  simp only [sq] at h hn ⊢
  linarith

/-- The inner product of two projected normals:
`⟨P z, P z′⟩ = ⟨z, z′⟩ − π_{zz′}`, `π_{zz′} = [g_az g_az′ + g_yz g_yz′ − g(g_az g_yz′ + g_yz g_az′)]/(1 − g²)`
the inner product of their projections onto `span{a, y}` (the paper's wall-parts lemma,
`cos θ = (g_{mm′} − π_{mm′})/(c_m c_{m′})`). -/
theorem inner_starProjection_wallDir {a y : V} (ha : ‖a‖ = 1) (hy : ‖y‖ = 1)
    (hg : |⟪a, y⟫| < 1) (z z' : V) :
    ⟪(wallDir a y).starProjection z, (wallDir a y).starProjection z'⟫ =
      ⟪z, z'⟫ - (⟪a, z⟫ * ⟪a, z'⟫ + ⟪y, z⟫ * ⟪y, z'⟫ -
        ⟪a, y⟫ * (⟪a, z⟫ * ⟪y, z'⟫ + ⟪y, z⟫ * ⟪a, z'⟫)) / (1 - ⟪a, y⟫ ^ 2) := by
  have h1 := (one_sub_inner_sq_pos hg).ne'
  rw [← Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.2 (starProjection_wallDir_mem ha hy hg z),
    starProjection_wallDir ha hy hg, inner_sub_left, inner_wallCentre, real_inner_comm z a,
    real_inner_comm z y]
  field_simp
  ring

end Geometry

/-! ### The volume of an affine plane -/

section Plane

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The `(dim K)`-dimensional volume of the affine plane `o + K`, as a measure on the ambient
space: Lebesgue measure of the inner product space `K`, pushed forward by `k ↦ o + k`. -/
def planeMeasure (K : Submodule ℝ V) (o : V) : Measure V :=
  Measure.map (fun k : K => o + (k : V)) volume

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem isometry_add_coe (K : Submodule ℝ V) (o : V) : Isometry (fun k : K => o + (k : V)) :=
  Isometry.of_dist_eq fun k k' => by simp [dist_eq_norm]

theorem measurableEmbedding_add_coe (K : Submodule ℝ V) (o : V) :
    MeasurableEmbedding (fun k : K => o + (k : V)) :=
  (isometry_add_coe K o).isClosedEmbedding.measurableEmbedding

theorem planeMeasure_apply (K : Submodule ℝ V) (o : V) (s : Set V) :
    planeMeasure K o s = volume ((fun k : K => o + (k : V)) ⁻¹' s) :=
  (measurableEmbedding_add_coe K o).map_apply _ s

theorem integral_planeMeasure {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K : Submodule ℝ V) (o : V) (g : V → F) :
    ∫ v, g v ∂planeMeasure K o = ∫ k : K, g (o + k) :=
  (measurableEmbedding_add_coe K o).integral_map g

theorem lintegral_planeMeasure (K : Submodule ℝ V) (o : V) (g : V → ℝ≥0∞) :
    ∫⁻ v, g v ∂planeMeasure K o = ∫⁻ k : K, g (o + k) :=
  (measurableEmbedding_add_coe K o).lintegral_map g

/-- The measure depends only on the plane: any base point of `o + K` gives the same measure. -/
theorem planeMeasure_eq_of_sub_mem {K : Submodule ℝ V} {o o' : V} (h : o' - o ∈ K) :
    planeMeasure K o' = planeMeasure K o := by
  have hmeas : Measurable (fun k : K => o + (k : V)) := (isometry_add_coe K o).continuous.measurable
  have hu : Measurable (fun k : K => (⟨o' - o, h⟩ : K) + k) := measurable_const_add _
  rw [planeMeasure, planeMeasure]
  conv_rhs => rw [← map_add_left_eq_self (volume : Measure K) ⟨o' - o, h⟩]
  rw [Measure.map_map hmeas hu]
  congr 1
  funext k
  simp only [Function.comp_apply, Submodule.coe_add]
  abel

/-- A support statement: `planeMeasure K o` lives on the plane `o + K`. -/
theorem planeMeasure_compl_plane (K : Submodule ℝ V) (o : V) :
    planeMeasure K o {v | v - o ∈ K}ᶜ = 0 := by
  rw [planeMeasure_apply]
  convert measure_empty (μ := (volume : Measure K))
  ext k
  simp

/-- **Homotheties.** The image of `planeMeasure K o` under `v ↦ p + c • v` (`c ≠ 0`) is
`|c|^{−dim K}` times the plane measure of the image plane `(p + c • o) + K`. -/
theorem map_homothety_planeMeasure (K : Submodule ℝ V) (o p : V) {c : ℝ} (hc : c ≠ 0) :
    (planeMeasure K o).map (fun v => p + c • v) =
      ENNReal.ofReal |(c ^ finrank ℝ K)⁻¹| • planeMeasure K (p + c • o) := by
  have hmeas : Measurable (fun k : K => o + (k : V)) := (isometry_add_coe K o).continuous.measurable
  have hT : Measurable (fun v : V => p + c • v) := (continuous_const.add (continuous_const_smul c)).measurable
  have hmeas' : Measurable (fun k : K => (p + c • o) + (k : V)) :=
    (isometry_add_coe K _).continuous.measurable
  rw [planeMeasure, Measure.map_map hT hmeas, planeMeasure, ← Measure.map_smul,
    ← Measure.map_addHaar_smul (volume : Measure K) hc, Measure.map_map hmeas' (measurable_const_smul c)]
  · congr 1
    funext k
    simp only [Function.comp_apply, Submodule.coe_smul, smul_add]
    abel
  · exact hmeas'.aemeasurable

/-- The set form of `map_homothety_planeMeasure`, with the scale on the other side:
`V(T⁻¹' s) · |c|^{dim K} = V(s)` for the image plane. -/
theorem planeMeasure_homothety_apply (K : Submodule ℝ V) (o p : V) {c : ℝ} (hc : c ≠ 0)
    (s : Set V) :
    planeMeasure K (p + c • o) s =
      ENNReal.ofReal |c ^ finrank ℝ K| * planeMeasure K o ((fun v => p + c • v) ⁻¹' s) := by
  have hci : c⁻¹ ≠ 0 := inv_ne_zero hc
  rw [planeMeasure_apply, planeMeasure_apply, ← Set.preimage_comp]
  have hpre : ((fun k : K => (p + c • o) + (k : V)) ⁻¹' s) =
      (fun k : K => c⁻¹ • k) ⁻¹' ((fun v => p + c • v) ∘ (fun k : K => o + (k : V)) ⁻¹' s) := by
    ext k
    simp only [mem_preimage, Function.comp_apply, Submodule.coe_smul, smul_add, smul_smul,
      mul_inv_cancel₀ hc, one_smul]
    rw [add_assoc]
  rw [hpre, Measure.addHaar_preimage_smul _ hci, inv_pow, inv_inv]

/-- The integral form of `map_homothety_planeMeasure`. -/
theorem integral_comp_homothety_planeMeasure {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (K : Submodule ℝ V) (o p : V) {c : ℝ} (hc : c ≠ 0) (g : V → F) :
    ∫ v, g (p + c • v) ∂planeMeasure K o =
      (|c| ^ finrank ℝ K)⁻¹ • ∫ v, g v ∂planeMeasure K (p + c • o) := by
  have hT : MeasurableEmbedding (fun v : V => p + c • v) :=
    ((Homeomorph.smulOfNeZero c hc).trans (Homeomorph.addLeft p)).measurableEmbedding
  rw [← hT.integral_map, map_homothety_planeMeasure K o p hc, integral_smul_measure,
    ENNReal.toReal_ofReal (abs_nonneg _), abs_inv, abs_pow]

/-- **Linear isometries** carry plane measures to plane measures: the image of
`planeMeasure K o` under `f` is the plane measure of `f o + f(K)`. With `f` the inclusion of a
subspace this transports a plane measure computed inside `a^⊥` to the ambient space. -/
theorem map_linearIsometry_planeMeasure {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] (f : V →ₗᵢ[ℝ] W)
    (K : Submodule ℝ V) (o : V) :
    (planeMeasure K o).map f = planeMeasure (K.map f.toLinearMap) (f o) := by
  let e₀ : K ≃ₗ[ℝ] K.map f.toLinearMap := Submodule.equivMapOfInjective _ f.injective K
  have he₀ : ∀ k, ((e₀ k : K.map f.toLinearMap) : W) = f k := fun _ => rfl
  let e : K ≃ₗᵢ[ℝ] K.map f.toLinearMap :=
    e₀.isometryOfInner fun k k' => by
      rw [Submodule.coe_inner, Submodule.coe_inner, he₀, he₀, f.inner_map_map]
  have hmeas : Measurable (fun k : K => o + (k : V)) := (isometry_add_coe K o).continuous.measurable
  have hmeas' : Measurable (fun k : K.map f.toLinearMap => f o + (k : W)) :=
    (isometry_add_coe _ _).continuous.measurable
  rw [planeMeasure, Measure.map_map f.continuous.measurable hmeas, planeMeasure,
    ← e.measurePreserving.map_eq, Measure.map_map hmeas' e.continuous.measurable]
  congr 1
  funext k
  simp only [Function.comp_apply, map_add]
  rfl

/-- **The plane's ball.** If the base point `o` is orthogonal to `K` (it is then the point of
the plane nearest the origin) and `dim K ≥ 1`, the plane meets the ball `B(0, ρ)` in a
`(dim K)`-ball of radius `√(ρ² − ‖o‖²)` (empty when `‖o‖ > ρ`), whose volume is Mathlib's
`r^m π^{m/2}/Γ(m/2 + 1)`. -/
theorem planeMeasure_closedBall {K : Submodule ℝ V} (hK : 0 < finrank ℝ K) {o : V}
    (ho : ∀ k ∈ K, ⟪o, k⟫ = 0) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    planeMeasure K o (closedBall 0 ρ) =
      ENNReal.ofReal √(ρ ^ 2 - ‖o‖ ^ 2) ^ finrank ℝ K *
        ENNReal.ofReal (√π ^ finrank ℝ K / Real.Gamma (finrank ℝ K / 2 + 1)) := by
  have : Nontrivial K := Module.nontrivial_of_finrank_pos hK
  have hsq : ∀ k : K, ‖o + (k : V)‖ ^ 2 = ‖o‖ ^ 2 + ‖(k : K)‖ ^ 2 := fun k => by
    have := norm_add_sq_eq_norm_sq_add_norm_sq_real (ho k k.2)
    simp only [sq]
    rw [this]
    rfl
  rw [planeMeasure_apply]
  rcases le_or_gt (‖o‖ ^ 2) (ρ ^ 2) with h | h
  · have hpre : (fun k : K => o + (k : V)) ⁻¹' closedBall 0 ρ =
        closedBall (0 : K) √(ρ ^ 2 - ‖o‖ ^ 2) := by
      ext k
      simp only [mem_preimage, mem_closedBall, dist_zero_right]
      rw [Real.le_sqrt (norm_nonneg _) (by linarith), ← sq_le_sq₀ (norm_nonneg _) hρ, hsq k]
      constructor <;> intro h' <;> linarith
    rw [hpre, InnerProductSpace.volume_closedBall]
  · have hpre : (fun k : K => o + (k : V)) ⁻¹' closedBall 0 ρ = ∅ := by
      ext k
      simp only [mem_preimage, mem_closedBall, dist_zero_right, mem_empty_iff_false, iff_false,
        not_le]
      rw [← sq_lt_sq₀ hρ (norm_nonneg _), hsq k]
      nlinarith [sq_nonneg ‖(k : K)‖]
    rw [hpre, measure_empty, Real.sqrt_eq_zero'.2 (by linarith), ENNReal.ofReal_zero,
      zero_pow hK.ne', zero_mul]

/-- `planeMeasure_closedBall` in real form, with the project's `κ_m`. -/
theorem planeMeasure_closedBall_toReal {K : Submodule ℝ V} (hK : 0 < finrank ℝ K) {o : V}
    (ho : ∀ k ∈ K, ⟪o, k⟫ = 0) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (planeMeasure K o (closedBall 0 ρ)).toReal =
      √(ρ ^ 2 - ‖o‖ ^ 2) ^ finrank ℝ K * kappa (finrank ℝ K) := by
  rw [planeMeasure_closedBall hK ho hρ, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
    show (√π ^ finrank ℝ K / Real.Gamma (finrank ℝ K / 2 + 1) : ℝ) = kappa (finrank ℝ K) from rfl,
    ENNReal.toReal_ofReal (kappa_pos _).le]

/-! ### Walls -/

/-- Any base point of the wall plane gives the wall's measure. -/
theorem planeMeasure_wallDir_eq {a y : V} (ha : ‖a‖ = 1) (hy : ‖y‖ = 1) (hg : |⟪a, y⟫| < 1)
    {o : V} {ca cy : ℝ} (hoa : ⟪o, a⟫ = ca) (hoy : ⟪o, y⟫ = cy) :
    planeMeasure (wallDir a y) o = planeMeasure (wallDir a y) (wallCentre a y ca cy) :=
  planeMeasure_eq_of_sub_mem ((mem_wallPlane_iff ha hy hg ca cy o).1 ⟨hoa, hoy⟩)

/-- **The two-cap wall ball.** For two caps of the same cosine `c` about unit `a ≠ ±y`, the
wall `Ĥ_a ∩ Ĥ_y ∩ B^n` is an `(n − 2)`-ball of radius `√(1 − 2c²/(1 + ⟨a, y⟩))` (the paper's
`ρ` of the wall-parts lemma), of volume `ρ^{n−2} κ_{n−2}`. -/
theorem wallBall_toReal {a y : V} (ha : ‖a‖ = 1) (hy : ‖y‖ = 1) (hg : |⟪a, y⟫| < 1)
    (hn : 3 ≤ finrank ℝ V) (c : ℝ) :
    (planeMeasure (wallDir a y) (wallCentre a y c c) (closedBall 0 1)).toReal =
      √(1 - 2 * c ^ 2 / (1 + ⟪a, y⟫)) ^ (finrank ℝ V - 2) * kappa (finrank ℝ V - 2) := by
  have hK : 0 < finrank ℝ (wallDir a y) := by rw [finrank_wallDir ha hy hg]; omega
  rw [planeMeasure_closedBall_toReal hK (fun k hk => inner_wallCentre_of_mem_wallDir hk c c)
    zero_le_one, norm_sq_wallCentre_same ha hy hg, finrank_wallDir ha hy hg, one_pow]

/-- **The wall ball over the sphere's area is `v_n(x, γ)`.** With cap radius `x` (cosine
`cos x`) and `γ = ∠(a, y) < π`:
`V_{n−2}(Ĥ_a ∩ Ĥ_y ∩ B^n) / (n κ_n) = (1/2π) (1 − cos²x / cos²(γ/2))₊^{(n−2)/2}`, the
`v_d(x, γ)` of the profile-rate lemma (the constant is `κ_{n−2}/(n κ_n) = 1/2π`). -/
theorem wallBall_div_sphereArea {a y : V} (ha : ‖a‖ = 1) (hy : ‖y‖ = 1) (hg : |⟪a, y⟫| < 1)
    (hn : 3 ≤ finrank ℝ V) (x : ℝ) :
    (planeMeasure (wallDir a y) (wallCentre a y (Real.cos x) (Real.cos x)) (closedBall 0 1)).toReal /
        (finrank ℝ V * kappa (finrank ℝ V)) =
      (max 0 (1 - Real.cos x ^ 2 / Real.cos (InnerProductGeometry.angle a y / 2) ^ 2)) ^
        (((finrank ℝ V : ℝ) - 2) / 2) / (2 * π) := by
  obtain ⟨m, hm⟩ : ∃ m, finrank ℝ V = m + 2 := ⟨finrank ℝ V - 2, by omega⟩
  have hm1 : 1 ≤ m := by omega
  have hcos : Real.cos (InnerProductGeometry.angle a y / 2) ^ 2 = (1 + ⟪a, y⟫) / 2 := by
    rw [Real.cos_sq, show 2 * (InnerProductGeometry.angle a y / 2) =
      InnerProductGeometry.angle a y by ring, InnerProductGeometry.cos_angle, ha, hy]
    ring
  have h1 : 0 < 1 + ⟪a, y⟫ := by linarith [(abs_lt.1 hg).1]
  have ht : 1 - Real.cos x ^ 2 / Real.cos (InnerProductGeometry.angle a y / 2) ^ 2 =
      1 - 2 * Real.cos x ^ 2 / (1 + ⟪a, y⟫) := by
    rw [hcos]; field_simp
  rw [wallBall_toReal ha hy hg hn, ht, hm, Nat.add_sub_cancel, kappa_add_two]
  set t := 1 - 2 * Real.cos x ^ 2 / (1 + ⟪a, y⟫)
  have hpow : √t ^ m = (max 0 t) ^ ((((m + 2 : ℕ) : ℝ) - 2) / 2) := by
    have hexp : (((m + 2 : ℕ) : ℝ) - 2) / 2 = (1 / 2) * (m : ℝ) := by push_cast; ring
    rw [hexp]
    rcases le_or_gt 0 t with h | h
    · rw [max_eq_right h, Real.rpow_mul h, Real.rpow_natCast, ← Real.sqrt_eq_rpow]
    · rw [max_eq_left h.le, Real.sqrt_eq_zero'.2 h.le, zero_pow (by omega),
        Real.zero_rpow (by positivity)]
  rw [hpow]
  have hk := kappa_pos m
  push_cast
  field_simp

/-- **Facets to walls.** The facet of `a^⊥` cut out by `⟨ξ, y⟩ = h` is the plane
`centre(0, h) + {a, y}^⊥`; the map `ξ ↦ cos x · a + sin x · ξ` (`sin x > 0`) sends it onto the
wall plane `{⟨v, a⟩ = cos x, ⟨v, y⟩ = cos x ⟨a, y⟩ + sin x · h}`, and `(n − 2)`-volume scales by
`sin^{n−2} x`. For the cap `cap(y, r)` the facet height is `h = (cos r − cos x ⟨a, y⟩)/sin x`
(G1's `mem_cap_geodPolar_iff`), and the wall is `Ĥ_a ∩ Ĥ_y` with cosines `cos x`, `cos r`. -/
theorem integral_facet_eq_wall {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {a y : V}
    (ha : ‖a‖ = 1) (hy : ‖y‖ = 1) (hg : |⟪a, y⟫| < 1) {x : ℝ} (hx : 0 < Real.sin x) (h : ℝ)
    (g : V → F) :
    ∫ ξ, g (Real.cos x • a + Real.sin x • ξ) ∂planeMeasure (wallDir a y) (wallCentre a y 0 h) =
      (Real.sin x ^ (finrank ℝ V - 2))⁻¹ •
        ∫ v, g v ∂planeMeasure (wallDir a y)
          (wallCentre a y (Real.cos x) (Real.cos x * ⟪a, y⟫ + Real.sin x * h)) := by
  rw [integral_comp_homothety_planeMeasure _ _ _ hx.ne', smul_add_smul_wallCentre hg, mul_zero,
    add_zero, abs_of_pos hx, finrank_wallDir ha hy hg]

end Plane

/-! ### The constant -/

private theorem aux_wl_integral_sin_pow_mul (m : ℕ) :
    (∫ t in (0 : ℝ)..π, Real.sin t ^ m) * ((m + 1) * kappa (m + 1)) = (m + 2) * kappa (m + 2) := by
  induction m using Nat.twoStepInduction with
  | zero =>
    rw [show (2 : ℕ) = 0 + 2 from rfl, kappa_add_two, kappa_zero, zero_add, kappa_one]
    simp
    ring
  | one =>
    simp only [pow_one, integral_sin, Real.cos_zero, Real.cos_pi, Nat.cast_one]
    rw [show (1 + 2 : ℕ) = 1 + 2 from rfl, kappa_add_two 1, show (1 + 1 : ℕ) = 0 + 2 from rfl,
      kappa_add_two 0, kappa_one, kappa_zero]
    push_cast
    field_simp
    ring
  | more m ih _ =>
    have hW : (∫ t in (0 : ℝ)..π, Real.sin t ^ (m + 2)) =
        ((m : ℝ) + 1) / ((m : ℝ) + 2) * ∫ t in (0 : ℝ)..π, Real.sin t ^ m := by
      rw [integral_sin_pow]; simp
    rw [hW, show m + 2 + 1 = (m + 1) + 2 by ring, kappa_add_two (m + 1),
      show m + 2 + 2 = (m + 2) + 2 by ring, kappa_add_two (m + 2)]
    have h2 : ((m : ℝ) + 2) ≠ 0 := by positivity
    push_cast at ih ⊢
    have hm3 : ((m : ℝ) + 1 + 2) ≠ 0 := by positivity
    have hm4 : ((m : ℝ) + 2 + 2) ≠ 0 := by positivity
    set Z := ∫ t in (0 : ℝ)..π, Real.sin t ^ m
    have hL : (((m : ℝ) + 1) / ((m : ℝ) + 2) * Z) *
        (((m : ℝ) + 2 + 1) * (2 * π / ((m : ℝ) + 1 + 2) * kappa (m + 1))) =
        2 * π / ((m : ℝ) + 2) * (Z * (((m : ℝ) + 1) * kappa (m + 1))) := by
      field_simp
      ring
    rw [hL, ih]
    field_simp

/-- **`Z_n |S^{n−2}| = |S^{n−1}|`**: `(∫_0^π sin^{n−2}) · (n − 1) κ_{n−1} = n κ_n`. It turns
the moving-cap constant `sin^{n−2}x / Z_n` and the hemisphere-law constant `1/|S^{n−2}|` of the
section term into the wall formula's `1/|S^{n−1}| = 1/(n κ_n)`, after the `sin^{n−2} x` of
`integral_facet_eq_wall`. -/
theorem integral_sin_pow_mul_sphereArea {n : ℕ} (hn : 2 ≤ n) :
    (∫ t in (0 : ℝ)..π, Real.sin t ^ (n - 2)) * (((n - 1 : ℕ) : ℝ) * kappa (n - 1)) =
      n * kappa n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have := aux_wl_integral_sin_pow_mul m
  rw [Nat.add_sub_cancel, show m + 2 - 1 = m + 1 by omega]
  push_cast
  exact this

/-- The assembled constant of the wall formula: the moving-cap factor `sin^{n−2}x / Z_n`, the
hemisphere-law factor `1/|S^{n−2}| = 1/((n − 1) κ_{n−1})` and the facet-to-wall factor
`sin^{−(n−2)}x` multiply to `1/|S^{n−1}| = 1/(n κ_n)`. -/
theorem wall_constant {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : Real.sin x ≠ 0) :
    Real.sin x ^ (n - 2) / (∫ t in (0 : ℝ)..π, Real.sin t ^ (n - 2)) *
        ((((n - 1 : ℕ) : ℝ) * kappa (n - 1))⁻¹ * (Real.sin x ^ (n - 2))⁻¹) =
      ((n : ℝ) * kappa n)⁻¹ := by
  have h := integral_sin_pow_mul_sphereArea hn
  have hpos : (0 : ℝ) < n * kappa n := mul_pos (by exact_mod_cast (by omega : 0 < n)) (kappa_pos n)
  have hZ : (∫ t in (0 : ℝ)..π, Real.sin t ^ (n - 2)) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at h; exact hpos.ne' h.symm
  have hA : (((n - 1 : ℕ) : ℝ) * kappa (n - 1)) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at h; exact hpos.ne' h.symm
  have hs : Real.sin x ^ (n - 2) ≠ 0 := pow_ne_zero _ hx
  rw [← h]
  field_simp

end Csikos

end Sausage
