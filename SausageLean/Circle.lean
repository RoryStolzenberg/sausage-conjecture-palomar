module

public import SausageLean.GeodesicPolar
public import SausageLean.FW

@[expose] public section

/-!
# The circle: the unit sphere of a 2-plane, parametrised by one angle

For an orthonormal pair `e₁, e₂` of `E d` and the plane `L = span{e₁, e₂}`, the normalised
measure `s_L` on the circle `S(L)` is the image of `dθ/2π` on `(−π, π]` under
`θ ↦ cos θ · e₁ + sin θ · e₂` (`integral_circle`). Proof: transport `L ≃ₗᵢ E 2` along the
orthonormal basis `(e₁, e₂)` (`omegaOf_preimage_linearIsometryEquiv`), then `omega_eq_map_geodPolar`
at `d = 2` about the pole `e₀`: the equatorial "sphere" of `e₀^⊥ ⊂ E 2` is the two-point set
`{±e₁'}`, each of `omegaOf`-mass `½` (negation is an isometry), and `angleLaw 2` is `dx/π` on
`(0, π)`; the two half-circles `x ↦ cos x e₀ ± sin x e₁'` glue to `θ ∈ (−π, π]`.

Consumer: the two-claimant closed form (`PairKernel.lean`, `PairClosed.lean`), whose plane is spanned
by the symmetric frame of the pair.
-/

open MeasureTheory Metric Set InnerProductGeometry
open scoped RealInnerProductSpace Real ENNReal

noncomputable section

namespace Sausage

variable {d : ℕ}

/-- The plane spanned by two vectors. -/
abbrev plane2 (e₁ e₂ : E d) : Submodule ℝ (E d) := Submodule.span ℝ {e₁, e₂}

theorem mem_plane2_iff (e₁ e₂ x : E d) :
    x ∈ plane2 e₁ e₂ ↔ ∃ a b : ℝ, x = a • e₁ + b • e₂ := by
  rw [Submodule.mem_span_pair]
  exact ⟨fun ⟨a, b, h⟩ => ⟨a, b, h.symm⟩, fun ⟨a, b, h⟩ => ⟨a, b, h.symm⟩⟩

private lemma aux_ci_orthonormal {e₁ e₂ : E d} (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1)
    (h₁₂ : ⟪e₁, e₂⟫ = 0) : Orthonormal ℝ ![e₁, e₂] := by
  rw [orthonormal_iff_ite]
  have h₂₁ : ⟪e₂, e₁⟫ = 0 := by rw [real_inner_comm, h₁₂]
  intro i j
  fin_cases i <;> fin_cases j <;> simp [h₁, h₂, h₁₂, h₂₁]

theorem finrank_plane2 {e₁ e₂ : E d} (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1) (h₁₂ : ⟪e₁, e₂⟫ = 0) :
    Module.finrank ℝ (plane2 e₁ e₂) = 2 := by
  have h := finrank_span_eq_card (aux_ci_orthonormal h₁ h₂ h₁₂).linearIndependent
  rw [Matrix.range_cons_cons_empty, Fintype.card_fin] at h
  exact h

/-- `⟨P_K u, e⟩ = ⟨u, e⟩` for `e ∈ K`. -/
theorem inner_starProjection_left (K : Submodule ℝ (E d)) {e : E d} (he : e ∈ K) (u : E d) :
    ⟪K.starProjection u, e⟫ = ⟪u, e⟫ := by
  have h := K.starProjection_inner_eq_zero u e he
  rw [inner_sub_left] at h
  linarith

/-- `‖cos θ · e₁ + sin θ · e₂‖ = 1` for an orthonormal pair. -/
theorem norm_cos_smul_add_sin_smul {e₁ e₂ : E d} (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1)
    (h₁₂ : ⟪e₁, e₂⟫ = 0) (θ : ℝ) : ‖Real.cos θ • e₁ + Real.sin θ • e₂‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_add_sq_real, norm_smul, norm_smul,
    real_inner_smul_left, real_inner_smul_right, h₁, h₂, h₁₂, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_one, mul_one, sq_abs, sq_abs]
  nlinarith [Real.cos_sq_add_sin_sq θ]

/-- The point `cos θ · e₁ + sin θ · e₂` of the circle `S(L)`. -/
def circlePt (e₁ e₂ : E d) (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1) (h₁₂ : ⟪e₁, e₂⟫ = 0) (θ : ℝ) :
    sphere (0 : plane2 e₁ e₂) 1 :=
  ⟨⟨Real.cos θ • e₁ + Real.sin θ • e₂, by rw [mem_plane2_iff]; exact ⟨_, _, rfl⟩⟩, by
    rw [mem_sphere_zero_iff_norm]
    exact norm_cos_smul_add_sin_smul h₁ h₂ h₁₂ θ⟩

@[simp]
theorem coe_circlePt (e₁ e₂ : E d) (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1) (h₁₂ : ⟪e₁, e₂⟫ = 0) (θ : ℝ) :
    ((circlePt e₁ e₂ h₁ h₂ h₁₂ θ : plane2 e₁ e₂) : E d) = Real.cos θ • e₁ + Real.sin θ • e₂ := rfl

theorem continuous_circlePt (e₁ e₂ : E d) (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1) (h₁₂ : ⟪e₁, e₂⟫ = 0) :
    Continuous (circlePt e₁ e₂ h₁ h₂ h₁₂) := by
  refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
  fun_prop

/-! ### The orthonormal basis `(e₁, e₂)` of the plane -/

private lemma aux_ci_mem₁ (e₁ e₂ : E d) : e₁ ∈ plane2 e₁ e₂ :=
  Submodule.subset_span (by simp)

private lemma aux_ci_mem₂ (e₁ e₂ : E d) : e₂ ∈ plane2 e₁ e₂ :=
  Submodule.subset_span (by simp)

/-- The pair `(e₁, e₂)` as a family in the plane. -/
private def aux_ci_v (e₁ e₂ : E d) : Fin 2 → plane2 e₁ e₂ :=
  ![⟨e₁, aux_ci_mem₁ e₁ e₂⟩, ⟨e₂, aux_ci_mem₂ e₁ e₂⟩]

private lemma aux_ci_v_orthonormal {e₁ e₂ : E d} (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1)
    (h₁₂ : ⟪e₁, e₂⟫ = 0) : Orthonormal ℝ (aux_ci_v e₁ e₂) := by
  rw [← (plane2 e₁ e₂).subtypeₗᵢ.orthonormal_comp_iff]
  convert aux_ci_orthonormal h₁ h₂ h₁₂ using 1
  funext i
  fin_cases i <;> rfl

private lemma aux_ci_v_span (e₁ e₂ : E d) :
    ⊤ ≤ Submodule.span ℝ (Set.range (aux_ci_v e₁ e₂)) := by
  intro x _
  rw [aux_ci_v, Matrix.range_cons_cons_empty, Submodule.mem_span_pair]
  obtain ⟨a, b, hx⟩ := (mem_plane2_iff e₁ e₂ x).1 x.2
  exact ⟨a, b, Subtype.ext (by simp [hx])⟩

/-- The linear isometry `L ≃ ℝ²` sending `e₁ ↦ (1, 0)`, `e₂ ↦ (0, 1)`. -/
private def aux_ci_f {e₁ e₂ : E d} (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1) (h₁₂ : ⟪e₁, e₂⟫ = 0) :
    plane2 e₁ e₂ ≃ₗᵢ[ℝ] E 2 :=
  (OrthonormalBasis.mk (aux_ci_v_orthonormal h₁ h₂ h₁₂) (aux_ci_v_span e₁ e₂)).repr

private lemma aux_ci_f_symm {e₁ e₂ : E d} (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1) (h₁₂ : ⟪e₁, e₂⟫ = 0)
    (θ : ℝ) : (((aux_ci_f h₁ h₂ h₁₂).symm (Real.cos θ • EuclideanSpace.single 0 1 +
      Real.sin θ • EuclideanSpace.single 1 1) : plane2 e₁ e₂) : E d) =
        Real.cos θ • e₁ + Real.sin θ • e₂ := by
  simp [aux_ci_f, aux_ci_v]

/-! ### Transport along a linear isometry -/

private lemma aux_ci_transport {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
    (f : V ≃ₗᵢ[ℝ] W) {g : sphere (0 : V) 1 → ℝ} (hg : Measurable g) :
    ∫ v, g v ∂(omegaOf V) = ∫ w, g ⟨f.symm w, by simp⟩ ∂(omegaOf W) := by
  set F : sphere (0 : V) 1 → sphere (0 : W) 1 := fun u => ⟨f u, by simp⟩ with hFdef
  have hF : Measurable F := ((f.continuous.comp continuous_subtype_val).subtype_mk _).measurable
  have hG : Measurable fun w : sphere (0 : W) 1 => g ⟨f.symm w, by simp⟩ :=
    hg.comp ((f.symm.continuous.comp continuous_subtype_val).subtype_mk _).measurable
  have hmap : (omegaOf V).map F = omegaOf W := by
    ext s hs
    rw [Measure.map_apply hF hs]
    exact omegaOf_preimage_linearIsometryEquiv f hs
  rw [← hmap, integral_map hF.aemeasurable hG.aestronglyMeasurable]
  congr 1
  funext v
  congr 1
  exact (Subtype.ext (f.symm_apply_apply _)).symm

/-! ### The two-point equator of `ℝ²` -/

private lemma aux_ci_mem_K (c : ℝ) :
    c • EuclideanSpace.single 1 1 ∈ (ℝ ∙ (EuclideanSpace.single 0 1 : E 2))ᗮ := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
  simp [EuclideanSpace.inner_single_left]

/-- The point `c · (0, 1)` (`c = ±1`) of the equator `S(e₀^⊥)`. -/
private def aux_ci_w (c : ℝ) (hc : |c| = 1) :
    sphere (0 : (ℝ ∙ (EuclideanSpace.single 0 1 : E 2))ᗮ) 1 :=
  ⟨⟨c • EuclideanSpace.single 1 1, aux_ci_mem_K c⟩, by
    rw [mem_sphere_zero_iff_norm, ← Submodule.norm_coe]
    simp [norm_smul, hc]⟩

private lemma aux_ci_cover (w : sphere (0 : (ℝ ∙ (EuclideanSpace.single 0 1 : E 2))ᗮ) 1) :
    w = aux_ci_w 1 (by simp) ∨ w = aux_ci_w (-1) (by simp) := by
  set z : E 2 := ((w : (ℝ ∙ (EuclideanSpace.single 0 1 : E 2))ᗮ) : E 2) with hz
  have hK := (w : (ℝ ∙ (EuclideanSpace.single 0 1 : E 2))ᗮ).2
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right,
    EuclideanSpace.inner_single_left] at hK
  have h0 : z 0 = 0 := by simpa using hK
  have hn : ‖z‖ = 1 := by rw [hz, Submodule.norm_coe]; exact norm_eq_of_mem_sphere w
  have hsq := EuclideanSpace.real_norm_sq_eq z
  rw [hn, Fin.sum_univ_two, h0] at hsq
  have h1 : (z 1 - 1) * (z 1 + 1) = 0 := by nlinarith
  rcases mul_eq_zero.1 h1 with h | h
  · left
    refine Subtype.ext (Subtype.ext ?_)
    ext i
    fin_cases i
    · simpa [aux_ci_w] using h0
    · simp [aux_ci_w]; linarith
  · right
    refine Subtype.ext (Subtype.ext ?_)
    ext i
    fin_cases i
    · simpa [aux_ci_w] using h0
    · simp [aux_ci_w]; linarith

/-- On the two-point equator each point has mass `½` (negation swaps them). -/
private lemma aux_ci_two_point :
    ∀ h : sphere (0 : (ℝ ∙ (EuclideanSpace.single 0 1 : E 2))ᗮ) 1 → ℝ,
      ∫ w, h w ∂(omegaOf (ℝ ∙ (EuclideanSpace.single 0 1 : E 2))ᗮ) =
      (h (aux_ci_w 1 (by simp)) + h (aux_ci_w (-1) (by simp))) / 2 := by
  set K := (ℝ ∙ (EuclideanSpace.single 0 1 : E 2))ᗮ with hKdef
  set wp := aux_ci_w 1 (by simp) with hwp
  set wm := aux_ci_w (-1) (by simp) with hwm
  set μ := omegaOf K with hμ
  intro h
  have hne : wp ≠ wm := by
    intro hpm
    have := congrArg (fun w : sphere (0 : K) 1 => ((w : K) : E 2) 1) hpm
    simp [hwp, hwm, aux_ci_w] at this
    norm_num at this
  have : Nontrivial K := nontrivial_of_ne (wp : K) 0 (ne_zero_of_mem_unit_sphere wp)
  have huniv : ({wp} ∪ {wm} : Set (sphere (0 : K) 1)) = univ := by
    ext w
    simp only [mem_union, mem_singleton_iff, mem_univ, iff_true]
    exact aux_ci_cover w
  have hdisj : Disjoint ({wp} : Set (sphere (0 : K) 1)) {wm} := Set.disjoint_singleton.2 hne
  have hNp : (⟨LinearIsometryEquiv.neg ℝ (wp : K), by simp⟩ : sphere (0 : K) 1) = wm := by
    refine Subtype.ext (Subtype.ext ?_)
    simp [hwp, hwm, aux_ci_w]
  have hNm : (⟨LinearIsometryEquiv.neg ℝ (wm : K), by simp⟩ : sphere (0 : K) 1) = wp := by
    refine Subtype.ext (Subtype.ext ?_)
    simp [hwp, hwm, aux_ci_w]
  have hneg : μ {wm} = μ {wp} := by
    convert omegaOf_preimage_linearIsometryEquiv (LinearIsometryEquiv.neg ℝ (E := K))
      (measurableSet_singleton wp) using 2
    ext u
    simp only [mem_preimage, mem_singleton_iff]
    rcases aux_ci_cover u with rfl | rfl
    · rw [hNp]; exact ⟨fun h => absurd h hne, fun h => absurd h.symm hne⟩
    · rw [hNm]; exact ⟨fun _ => rfl, fun _ => rfl⟩
  have hsum : μ.real {wp} + μ.real {wm} = 1 := by
    rw [← measureReal_union hdisj (measurableSet_singleton _), huniv, probReal_univ]
  have hhalf : μ.real {wp} = 1 / 2 := by
    rw [measureReal_def, measureReal_def, hneg, ← measureReal_def] at hsum
    linarith
  have hhalf' : μ.real {wm} = 1 / 2 := by rw [measureReal_def, hneg, ← measureReal_def, hhalf]
  have hi : ∀ w, IntegrableOn h {w} μ := fun w =>
    (integrableOn_singleton_iff).2 (Or.inr (measure_lt_top _ _))
  rw [← setIntegral_univ, ← huniv, setIntegral_union hdisj (measurableSet_singleton _) (hi wp)
    (hi wm), integral_singleton, integral_singleton, smul_eq_mul, smul_eq_mul, hhalf, hhalf']
  ring

/-- A bounded measurable function of the angle is interval integrable. -/
private lemma aux_ci_intervalIntegrable {φ : ℝ → ℝ} (hφ : Measurable φ) {M : ℝ}
    (hM : ∀ θ, |φ θ| ≤ M) (a b : ℝ) : IntervalIntegrable φ volume a b := by
  refine (intervalIntegrable_const (c := M)).mono_fun hφ.aestronglyMeasurable
    (Filter.Eventually.of_forall fun θ => ?_)
  show ‖φ θ‖ ≤ |M|
  rw [Real.norm_eq_abs]
  exact (hM θ).trans (le_abs_self M)

/-- **The circle integral**: for bounded measurable `g` on `S(L)`,
`∫ g ds_L = (1/2π) ∫_{−π}^{π} g(cos θ e₁ + sin θ e₂) dθ`. -/
theorem integral_circle {e₁ e₂ : E d} (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1) (h₁₂ : ⟪e₁, e₂⟫ = 0)
    {g : sphere (0 : plane2 e₁ e₂) 1 → ℝ} (hg : Measurable g) {M : ℝ} (hM : ∀ v, |g v| ≤ M) :
    ∫ v, g v ∂(omegaOf (plane2 e₁ e₂)) =
      (∫ θ in (-π)..π, g (circlePt e₁ e₂ h₁ h₂ h₁₂ θ)) / (2 * π) := by
  set f := aux_ci_f h₁ h₂ h₁₂ with hf
  have he₀ : ‖(EuclideanSpace.single 0 1 : E 2)‖ = 1 := by simp
  set G : sphere (0 : E 2) 1 → ℝ := fun w => g ⟨f.symm w, by simp⟩ with hGdef
  have hG : Measurable G :=
    hg.comp ((f.symm.continuous.comp continuous_subtype_val).subtype_mk _).measurable
  have hGM : ∀ u, |G u| ≤ M := fun u => hM _
  set φ : ℝ → ℝ := fun θ => g (circlePt e₁ e₂ h₁ h₂ h₁₂ θ) with hφdef
  have hφ : Measurable φ := hg.comp (continuous_circlePt e₁ e₂ h₁ h₂ h₁₂).measurable
  have hφM : ∀ θ, |φ θ| ≤ M := fun θ => hM _
  have hpt : ∀ c (hc : |c| = 1) (x : ℝ),
      G (geodPolar _ he₀ (aux_ci_w c hc, x)) = φ (c * x) := by
    intro c hc x
    have hc' : c = 1 ∨ c = -1 := by
      rcases abs_eq (zero_le_one' ℝ) |>.1 hc with h | h <;> simp [h]
    show g _ = g _
    congr 1
    refine Subtype.ext (Subtype.ext ?_)
    rw [coe_circlePt, ← aux_ci_f_symm h₁ h₂ h₁₂ (c * x), ← hf]
    show ((f.symm (geod (EuclideanSpace.single 0 1)
      (((aux_ci_w c hc : (ℝ ∙ (EuclideanSpace.single 0 1 : E 2))ᗮ)) : E 2) x)) : E d) = _
    congr 2
    simp only [geod, aux_ci_w, smul_smul]
    rcases hc' with rfl | rfl
    · simp
    · simp [Real.cos_neg, Real.sin_neg, neg_smul]
  rw [aux_ci_transport f hg, ← omega_eq_omegaOf, integral_geodPolar le_rfl he₀ hG hGM,
    aux_ci_two_point]
  simp only [hpt, neg_one_mul, Nat.sub_self, pow_zero, mul_one, one_mul,
    intervalIntegral.integral_const,
    sub_zero, smul_eq_mul]
  rw [intervalIntegral.integral_comp_neg (fun x => φ x), neg_zero]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (aux_ci_intervalIntegrable hφ hφM (-π) 0) (aux_ci_intervalIntegrable hφ hφM 0 π)]
  field_simp
  ring

end Sausage
