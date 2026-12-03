module

public import SausageLean.Csikos.LineFlux
public import SausageLean.Csikos.WallsFacet

@[expose] public section

/-!
# The one-moving-cap lemma in wall form: the moving-cap derivative as a sum of flat-wall integrals

The composition of the three halves of the one-moving-cap lemma behind Csikós 2001, Theorem 5.1
(used by the paper through the code-contraction lemma, the profile-rate lemma and the
layer-variation lemma): the moving-cap derivative (`hasDerivAt_measureReal_capCombo_inter_cap`), the
line-jump flux identity (`sectionFlux_capCombo_eq`), and the change of variables from the facets in
`a^⊥` to the flat walls (`integral_facet_subtype_eq_wall`, `wall_constant_toSphere`).

## The fixed statement

`hasDerivAt_measureReal_capCombo_inter_cap_wall`: for `d ≥ 3`, any differentiable motion `c` of a
unit centre with `c′(t₀) = v`, a radius `x ∈ (0, π)`, other caps `cap(y_m, r_m)` with unit centres
`y_m ≠ ±c(t₀)`, radii in `[0, π]` and pairwise distinct facets (`FacetsDistinct`), and any
Boolean `Λ`,
`d/dt ω(capCombo y r Λ ∩ cap(c t, x))|_{t₀}
  = (d κ_d)^{−1} Σ_m ⟨v, ν_m⟩ ∫_{W_m} 1_B · (Λ|_{m = in} − Λ|_{m = out}) dV_{d−2}`,
where `ν_m = facetNormal (c t₀) y_m` is the unit direction of `y_m − ⟨y_m, c t₀⟩ c t₀`, the wall
plane is `Ĥ_{c t₀} ∩ Ĥ_{y_m} = wallCentre (c t₀) y_m (cos x) (cos r_m) + {c t₀, y_m}^⊥` with its
`(d − 2)`-volume `planeMeasure`, `B` is the open unit ball and the other entries of `Λ` are the
half-space memberships of the wall point (`capJump`). This is the one-moving-cap lemma in wall form,
with `1/|S^{d−1}| = 1/(d κ_d)`. Consumed by the all-pairs corollary (telescoping over the moving
points and pairing the two walls of each pair).
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace Real ENNReal

noncomputable section

namespace Sausage.Csikos

variable {d : ℕ}

/-- The facet normal is a combination `α y + β a` with `α ≠ 0`, the shape the facet-to-wall
change of variables takes. -/
theorem coe_facetNormal_eq {a : E d} (ha : ‖a‖ = 1) (y : E d) :
    (facetNormal a y : E d) =
      ‖(ℝ ∙ a)ᗮ.orthogonalProjectionOnto y‖⁻¹ • y +
        (-(‖(ℝ ∙ a)ᗮ.orthogonalProjectionOnto y‖⁻¹ * ⟪a, y⟫)) • a := by
  rw [facetNormal, Submodule.coe_smul, coe_orthogonalProjectionOnto_orthogonal_span ha, smul_sub,
    smul_smul, neg_smul, sub_eq_add_neg]

/-- The facet base point `facetHeight • facetNormal` lies on the facet of `cap(y, r)`:
`cos x ⟨a, y⟩ + sin x ⟨q, y⟩ = cos r`. -/
theorem facetHeight_smul_facetNormal_inner {a y : E d} (ha : ‖a‖ = 1) (hy : ‖y‖ = 1)
    (hya : y ≠ a ∧ y ≠ -a) {x : ℝ} (hx0 : 0 < x) (hxπ : x < π) (r : ℝ) :
    Real.cos x * ⟪a, y⟫ +
        Real.sin x * ⟪((facetHeight a x y r • facetNormal a y : (ℝ ∙ a)ᗮ) : E d), y⟫ =
      Real.cos r := by
  rw [Submodule.coe_smul, real_inner_smul_left, facetNormal, Submodule.coe_smul,
    real_inner_smul_left, facetHeight]
  set w := (ℝ ∙ a)ᗮ.orthogonalProjectionOnto y
  have hw : 0 < ‖w‖ := norm_pos_iff.2 (orthogonalProjectionOnto_ne_zero ha hy hya)
  have hsx : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx0 hxπ
  have hwy : ⟪(w : E d), y⟫ = ‖w‖ ^ 2 := by
    rw [← Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left w y,
      real_inner_self_eq_norm_sq]
  rw [hwy]
  field_simp
  ring

/-- **The one-moving-cap lemma in wall form** (the fixed statement of the module docstring). -/
theorem hasDerivAt_measureReal_capCombo_inter_cap_wall (hd : 3 ≤ d) {c : ℝ → E d} {v : E d}
    {t₀ : ℝ} (hc : ∀ t, ‖c t‖ = 1) (hcv : HasDerivAt c v t₀) {x : ℝ} (hx0 : 0 < x) (hxπ : x < π)
    {k : ℕ} {y : Fin k → E d} (hy : ∀ m, ‖y m‖ = 1) (hya : ∀ m, y m ≠ c t₀ ∧ y m ≠ -c t₀)
    {r : Fin k → ℝ} (hr0 : ∀ m, 0 ≤ r m) (hrπ : ∀ m, r m ≤ π)
    (hdist : FacetsDistinct (c t₀) x y r) (Λ : (Fin k → Bool) → Bool) :
    HasDerivAt (fun t => (omega d).real (capCombo y r Λ ∩ cap (c t) x))
      (((d : ℝ) * kappa d)⁻¹ * ∑ m, ⟪v, (facetNormal (c t₀) (y m) : E d)⟫ *
        ∫ u, (ball (0 : E d) 1).indicator (capJump Λ y r m) u
          ∂planeMeasure (wallDir (c t₀) (y m))
            (wallCentre (c t₀) (y m) (Real.cos x) (Real.cos (r m)))) t₀ := by
  set a := c t₀ with ha_def
  have ha : ‖a‖ = 1 := hc t₀
  have ha0 : a ≠ 0 := fun h => by simp [h] at ha
  have hsx : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx0 hxπ
  have h1 := hasDerivAt_measureReal_capCombo_inter_cap hd hc hcv hx0 hxπ hy hya r Λ
  rw [sectionFlux_capCombo_eq hd ha hx0 hxπ hy hya hr0 hrπ hdist Λ v] at h1
  convert h1 using 1
  -- each facet integral is a wall integral
  have hfacet : ∀ m, ∫ l : (ℝ ∙ facetNormal a (y m))ᗮ, (ball (0 : E d) 1).indicator
        (capJump Λ y r m) (Real.cos x • a + Real.sin x •
          (((facetHeight a x (y m) (r m) • facetNormal a (y m) + l : (ℝ ∙ a)ᗮ)) : E d)) =
      (Real.sin x ^ (d - 2))⁻¹ • ∫ u, (ball (0 : E d) 1).indicator (capJump Λ y r m) u
        ∂planeMeasure (wallDir a (y m)) (wallCentre a (y m) (Real.cos x) (Real.cos (r m))) := by
    intro m
    have hpos : ‖(ℝ ∙ a)ᗮ.orthogonalProjectionOnto (y m)‖⁻¹ ≠ 0 :=
      inv_ne_zero (norm_ne_zero_iff.2 (orthogonalProjectionOnto_ne_zero ha (hy m) (hya m)))
    exact integral_facet_subtype_eq_wall ha (hy m) (abs_inner_lt_one_of_ne ha (hy m) (hya m).1
      (hya m).2) (facetNormal a (y m)) hpos (coe_facetNormal_eq ha (y m)) hsx _
      (facetHeight_smul_facetNormal_inner ha (hy m) (hya m) hx0 hxπ (r m)) _
  simp_rw [hfacet, smul_eq_mul]
  rw [← wall_constant_toSphere (by omega) ha0 hsx.ne', Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  ring

end Sausage.Csikos
