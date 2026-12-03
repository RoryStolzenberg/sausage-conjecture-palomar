module

public import SausageLean.Csikos.Walls

@[expose] public section

/-!
# Facets in `a^⊥` as walls, in the parametrisation of the line-jump flux

The line-jump flux identity writes the section term of the moving-cap derivative as a sum over
the other caps of integrals over facets of the unit ball of `W = a^⊥`: the facet of `cap(y, r)` is
parametrised by Lebesgue measure on the subspace `ν^⊥ ⊆ W` (`ν ∈ W` a normal of the facet),
translated by a point `q ∈ W` of the facet, and its normalising constant is the area
`|S(W)| = (volume W).toSphere univ`. This file turns that form into Csikós's flat wall
`Ĥ_a ∩ Ĥ_y ∩ B^d` with its `(d − 2)`-volume (`planeMeasure`), and assembles the constant.

## The fixed statements

1. `map_subtype_orthogonal_span_singleton` (`ν = α y + β a`, `α ≠ 0`): the subspace `ν^⊥` of
   `W`, viewed in `E d`, is the wall direction `{a, y}^⊥`.
2. `integral_facet_subtype_eq_wall` (`sin x > 0`, `q ∈ W` with
   `cos x ⟨a, y⟩ + sin x ⟨q, y⟩ = cos r`, i.e. `cos x · a + sin x · q ∈ Ĥ_y`):
   `∫_{l ∈ ν^⊥} g(cos x · a + sin x · (q + l)) dl = sin^{−(d−2)} x ∫_{wall} g dV_{d−2}`, the wall
   being `planeMeasure (wallDir a y) (wallCentre a y (cos x) (cos r))`. Consumed by the wall form
   of the one-moving-cap derivative (with `g` the indicator of the unit ball times the Boolean
   jump; `norm_cos_smul_add_sin_smul_le_one_iff` matches the two balls).
3. `toSphere_univ_toReal` (`dim ≥ 1`): `|S(W)| = (dim W) κ_{dim W}`, and `wall_constant_toSphere`:
   `(sin^{d−2}x / Z_d) · |S(a^⊥)|^{−1} · sin^{−(d−2)} x = 1/(d κ_d)`, the constant
   `1/|S^{d−1}|` of the wall formula.
-/

open MeasureTheory Metric Set Module
open scoped RealInnerProductSpace Real ENNReal

noncomputable section

namespace Sausage

namespace Csikos

variable {d : ℕ}

/-- The normal's orthogonal complement inside `W = a^⊥`, viewed in `E d`, is `{a, y}^⊥`. -/
theorem map_subtype_orthogonal_span_singleton {a y : E d} (ν : (ℝ ∙ a)ᗮ) {α β : ℝ}
    (hα : α ≠ 0) (hν : (ν : E d) = α • y + β • a) :
    ((ℝ ∙ ν)ᗮ : Submodule ℝ (ℝ ∙ a)ᗮ).map (ℝ ∙ a)ᗮ.subtype = wallDir a y := by
  ext v
  rw [← wallDir_smul_add hα β, mem_wallDir_iff, ← hν]
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right] at hu
    refine ⟨?_, ?_⟩
    · exact Submodule.inner_right_of_mem_orthogonal (Submodule.mem_span_singleton_self a) u.2
    · simpa [Submodule.coe_inner] using hu
  · rintro ⟨h1, h2⟩
    have hv : v ∈ (ℝ ∙ a)ᗮ := (Submodule.mem_orthogonal_singleton_iff_inner_right).2 h1
    refine ⟨⟨v, hv⟩, ?_, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right]
    simpa [Submodule.coe_inner] using h2

/-- **The facet of the line-jump flux is the wall.** -/
theorem integral_facet_subtype_eq_wall {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a y : E d} (ha : ‖a‖ = 1) (hy : ‖y‖ = 1) (hg : |⟪a, y⟫| < 1) (ν : (ℝ ∙ a)ᗮ) {α β : ℝ}
    (hα : α ≠ 0) (hν : (ν : E d) = α • y + β • a) {x cr : ℝ} (hx : 0 < Real.sin x)
    (q : (ℝ ∙ a)ᗮ) (hq : Real.cos x * ⟪a, y⟫ + Real.sin x * ⟪(q : E d), y⟫ = cr)
    (g : E d → F) :
    ∫ l : ((ℝ ∙ ν)ᗮ : Submodule ℝ (ℝ ∙ a)ᗮ),
        g (Real.cos x • a + Real.sin x • (((q + l : (ℝ ∙ a)ᗮ)) : E d)) =
      (Real.sin x ^ (d - 2))⁻¹ •
        ∫ v, g v ∂planeMeasure (wallDir a y) (wallCentre a y (Real.cos x) cr) := by
  let ι : (ℝ ∙ a)ᗮ →ₗᵢ[ℝ] E d := (ℝ ∙ a)ᗮ.subtypeₗᵢ
  have hι : MeasurableEmbedding ι := ι.isometry.isClosedEmbedding.measurableEmbedding
  have hqa : ⟪(q : E d), a⟫ = 0 := by
    rw [real_inner_comm]
    exact Submodule.inner_right_of_mem_orthogonal (Submodule.mem_span_singleton_self a) q.2
  rw [← integral_planeMeasure (K := ((ℝ ∙ ν)ᗮ : Submodule ℝ (ℝ ∙ a)ᗮ)) (o := q)
      (fun w : (ℝ ∙ a)ᗮ => g (Real.cos x • a + Real.sin x • (w : E d)))]
  calc _ = ∫ v, g (Real.cos x • a + Real.sin x • v) ∂(planeMeasure (ℝ ∙ ν)ᗮ q).map ι :=
        (hι.integral_map (fun v => g (Real.cos x • a + Real.sin x • v))).symm
    _ = _ := by
      rw [map_linearIsometry_planeMeasure,
        show (((ℝ ∙ ν)ᗮ : Submodule ℝ (ℝ ∙ a)ᗮ).map ι.toLinearMap) = wallDir a y from
          map_subtype_orthogonal_span_singleton ν hα hν,
        planeMeasure_wallDir_eq ha hy hg (show ⟪ι q, a⟫ = 0 from hqa)
          (show ⟪ι q, y⟫ = ⟪(q : E d), y⟫ from rfl),
        integral_facet_eq_wall ha hy hg hx, hq, finrank_euclideanSpace_fin]

/-- The sphere area of a nontrivial inner product space: `|S(W)| = (dim W) κ_{dim W}`. -/
theorem toSphere_univ_toReal {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] (hW : 0 < finrank ℝ W) :
    ((volume : Measure W).toSphere univ).toReal = finrank ℝ W * kappa (finrank ℝ W) := by
  have : Nontrivial W := Module.nontrivial_of_finrank_pos hW
  rw [Measure.toSphere_apply_univ, InnerProductSpace.volume_ball, ENNReal.ofReal_one, one_pow,
    one_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    show (√π ^ finrank ℝ W / Real.Gamma (finrank ℝ W / 2 + 1) : ℝ) = kappa (finrank ℝ W) from rfl,
    ENNReal.toReal_ofReal (kappa_pos _).le]

/-- **The constant of the wall formula** with the sphere area of `a^⊥` as the line-jump flux
states it: `(sin^{d−2}x / Z_d) · |S(a^⊥)|^{−1} · sin^{−(d−2)} x = 1/(d κ_d)`. -/
theorem wall_constant_toSphere (hd : 2 ≤ d) {a : E d} (ha : a ≠ 0) {x : ℝ}
    (hx : Real.sin x ≠ 0) :
    Real.sin x ^ (d - 2) / (∫ t in (0 : ℝ)..π, Real.sin t ^ (d - 2)) *
        ((((volume : Measure (ℝ ∙ a)ᗮ).toSphere univ).toReal)⁻¹ * (Real.sin x ^ (d - 2))⁻¹) =
      ((d : ℝ) * kappa d)⁻¹ := by
  have hW : finrank ℝ (ℝ ∙ a)ᗮ = d - 1 := by
    have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ a)
    rw [finrank_span_singleton ha, finrank_euclideanSpace_fin] at h1
    omega
  rw [toSphere_univ_toReal (by rw [hW]; omega), hW]
  exact wall_constant hd hx

end Csikos

end Sausage
