module

public import SausageLean.GeodesicPolar
public import SausageLean.Simplex.Defs

@[expose] public section

/-!
# Transport of the normalised sphere measure along a linear isometry

`omegaOf V` (`GeodesicPolar.lean`) is the normalised cone measure on the unit sphere of a
finite-dimensional inner product space. A linear isometry equivalence `e : V ≃ₗᵢ[ℝ] W` maps it to
`omegaOf W` (`omegaOf_map_sphereMap`): the proof of `omega_map_linearIsometryEquiv` (`Cells.lean`)
with `volume` on two spaces, through `Measure.toSphere_apply'` and
`LinearIsometryEquiv.measurePreserving`.

Use: the slice `S_η = S^{n} ∩ η^⊥` of the slice lemma carries `omegaOf (ℝ ∙ η)ᗮ`, and the recursion
of the simplex recursion needs its sublevel sets measured in `E n`, where `simplexF` lives
(`simplexF_sphereMap`).
-/

namespace Sausage.Simplex

open MeasureTheory Set Metric
open scoped RealInnerProductSpace Pointwise

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]

/-- The map of unit spheres induced by a linear isometry equivalence. -/
def sphereMap (e : V ≃ₗᵢ[ℝ] W) (u : sphere (0 : V) 1) : sphere (0 : W) 1 :=
  ⟨e u, by rw [mem_sphere_zero_iff_norm, e.norm_map]; exact norm_eq_of_mem_sphere u⟩

@[simp] theorem coe_sphereMap (e : V ≃ₗᵢ[ℝ] W) (u : sphere (0 : V) 1) :
    ((sphereMap e u : sphere (0 : W) 1) : W) = e u := rfl

theorem continuous_sphereMap (e : V ≃ₗᵢ[ℝ] W) : Continuous (sphereMap e) :=
  (e.continuous.comp continuous_subtype_val).subtype_mk _

theorem measurable_sphereMap (e : V ≃ₗᵢ[ℝ] W) : Measurable (sphereMap e) :=
  (continuous_sphereMap e).measurable

/-- `(omegaOf V).map (sphereMap e) = omegaOf W`. -/
theorem omegaOf_map_sphereMap (e : V ≃ₗᵢ[ℝ] W) :
    (omegaOf V).map (sphereMap e) = omegaOf W := by
  have hF := measurable_sphereMap e
  have hset : ∀ s : Set (sphere (0 : W) 1),
      Ioo (0 : ℝ) 1 • ((Subtype.val : sphere (0 : V) 1 → V) '' (sphereMap e ⁻¹' s))
        = e ⁻¹' (Ioo (0 : ℝ) 1 • ((Subtype.val : sphere (0 : W) 1 → W) '' s)) := by
    intro s
    ext x
    simp only [mem_preimage, mem_smul, mem_image]
    constructor
    · rintro ⟨r, hr, _, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨r, hr, _, ⟨_, hu, rfl⟩, by simp⟩
    · rintro ⟨r, hr, _, ⟨w, hw, rfl⟩, hx⟩
      refine ⟨r, hr, _, ⟨⟨e.symm w, by simp⟩, ?_, rfl⟩, ?_⟩
      · convert hw using 1
        ext
        simp [sphereMap]
      · apply e.injective
        rw [map_smul, e.apply_symm_apply, hx]
  have hdim : Module.finrank ℝ V = Module.finrank ℝ W := e.toLinearEquiv.finrank_eq
  have hmap : ((volume : Measure V).toSphere).map (sphereMap e) = (volume : Measure W).toSphere := by
    ext s hs
    rw [Measure.map_apply hF hs, Measure.toSphere_apply' _ (hF hs), Measure.toSphere_apply' _ hs,
      hset s, hdim, e.measurePreserving.measure_preimage_emb e.toHomeomorph.measurableEmbedding]
  have huniv : (volume : Measure V).toSphere univ = (volume : Measure W).toSphere univ := by
    rw [← hmap, Measure.map_apply hF MeasurableSet.univ, preimage_univ]
  rw [omegaOf, omegaOf, Measure.map_smul, hmap, huniv]
  exact hF.aemeasurable

theorem omegaOf_real_preimage_sphereMap (e : V ≃ₗᵢ[ℝ] W) {s : Set (sphere (0 : W) 1)}
    (hs : MeasurableSet s) : (omegaOf V).real (sphereMap e ⁻¹' s) = (omegaOf W).real s := by
  rw [measureReal_def, measureReal_def, ← omegaOf_map_sphereMap e,
    Measure.map_apply (measurable_sphereMap e) hs]

/-- The sublevel set of a family `ζ` in `V`, measured in `omegaOf V`, equals `simplexF` of the
transported family `e ∘ ζ` in `E n`. -/
theorem simplexF_sphereMap {n k : ℕ} (e : V ≃ₗᵢ[ℝ] E n) (ζ : Fin k → V) (τ : ℝ) :
    (omegaOf V).real {w : sphere (0 : V) 1 | ∀ j, ⟪(w : V), ζ j⟫ ≤ τ} =
      simplexF (fun j => e (ζ j)) τ := by
  have h : {w : sphere (0 : V) 1 | ∀ j, ⟪(w : V), ζ j⟫ ≤ τ} =
      sphereMap e ⁻¹' simplexSet (fun j => e (ζ j)) τ := by
    ext w
    simp only [mem_ofPred_eq, mem_preimage, simplexSet, coe_sphereMap, LinearIsometryEquiv.inner_map_map]
  rw [h, simplexF, omega_eq_omegaOf]
  exact omegaOf_real_preimage_sphereMap e (measurableSet_simplexSet _ _)

/-- The transported family of a regular family is regular. -/
theorem isRegularFam_comp {n k : ℕ} (e : V ≃ₗᵢ[ℝ] E n) {ζ : Fin k → V} {ρ : ℝ}
    (hζ : (∀ j, ‖ζ j‖ = 1) ∧ ∀ i j, i ≠ j → ⟪ζ i, ζ j⟫ = ρ) :
    IsRegularFam (fun j => e (ζ j)) ρ :=
  ⟨fun j => by rw [e.norm_map]; exact hζ.1 j,
   fun i j hij => by rw [LinearIsometryEquiv.inner_map_map]; exact hζ.2 i j hij⟩

/-- A linear isometry equivalence `(ℝ ∙ η)ᗮ ≃ₗᵢ E n` for a unit `η ∈ E (n + 1)`. -/
noncomputable def sliceEquiv {n : ℕ} (η : E (n + 1)) (hη : ‖η‖ = 1) : (ℝ ∙ η)ᗮ ≃ₗᵢ[ℝ] E n :=
  have hη0 : η ≠ 0 := by rintro rfl; simp at hη
  have hfr : Module.finrank ℝ (ℝ ∙ η)ᗮ = n := by
    have : Fact (Module.finrank ℝ (E (n + 1)) = n + 1) := ⟨by rw [finrank_euclideanSpace_fin]⟩
    exact Submodule.finrank_orthogonal_span_singleton hη0
  ((stdOrthonormalBasis ℝ (ℝ ∙ η)ᗮ).reindex (finCongr hfr)).repr

end Sausage.Simplex
