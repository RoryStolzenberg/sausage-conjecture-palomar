module

public import SausageLean.Simplex.Transport
public import SausageLean.Simplex.Bracket

@[expose] public section

/-!
# The step of the simplex recursion: the recursion in the dimension

For a regular family `ξ : Fin (k+1) → E (n+1)` with pairwise inner product `ρ ∈ (0, 1)`,

  `F(cos X) = 1 − (k+1) ∫_0^X F′(c · cot x) C_{n+1}′(x) dx`,  `c = √((1−ρ)/(1+ρ))`,

where `F′ = simplexF ζ` for a regular family `ζ : Fin k → E n` with pairwise inner product
`ρ/(1+ρ)` (the paper's simplex recursion and its proof). The proof follows the paper:

1. `1 − F(t) = ω(U)`, `U = {∃ i, t < ⟨v, ξ_i⟩}`, and `U = ⋃_i V_i ∩ {⟨v, ξ_i⟩ > t}` with the Voronoi
   regions `V_i`, whose pairwise overlaps lie in null great subspheres (`omega_hyperplane_null`);
2. the reflection in `(ξ_0 − ξ_i)^⊥` swaps `ξ_0` and `ξ_i` and fixes the other points
   (`Submodule.reflection_sub`), so all `k+1` pieces have the measure of the first;
3. geodesic polar coordinates about `η = ξ_0` (`measureReal_geodPolar`, the paper's slice lemma):
   the section of `V_0 ∩ {⟨v, η⟩ > t}` at the angle `x` is `{w ∈ S_η : ⟨w, ζ_j⟩ ≤ c cot x}` when
   `cos x > t` and empty otherwise, with `ζ_j = (ξ_j − ρ η)/√(1−ρ²)` (the cap section of the slice
   lemma);
4. the slice sphere `S_η` is carried to `E n` by `sliceEquiv` (`Simplex/Transport.lean`).

The paper's hypothesis `−1/(k−1) < ρ` is weakened here to `0 < ρ`, which is all the chain
`ρ_j = 3/(4 + 3j)` of the certificates visits.
-/

namespace Sausage.Simplex

open MeasureTheory Set Metric Real InnerProductGeometry
open scoped RealInnerProductSpace Real

/-! ### The Voronoi decomposition and the symmetry -/

section voronoi

variable {N K : ℕ} (ξ : Fin K → E N)

/-- The Voronoi region of `ξ_i` on the sphere. -/
def vor (i : Fin K) : Set (sphere (0 : E N) 1) :=
  {v | ∀ j, ⟪(v : E N), ξ j⟫ ≤ ⟪(v : E N), ξ i⟫}

/-- `V_i ∩ {⟨v, ξ_i⟩ > t}`. -/
def vorUp (i : Fin K) (t : ℝ) : Set (sphere (0 : E N) 1) :=
  vor ξ i ∩ {v | t < ⟪(v : E N), ξ i⟫}

theorem measurableSet_vorUp (i : Fin K) (t : ℝ) : MeasurableSet (vorUp ξ i t) := by
  refine MeasurableSet.inter ?_ ?_
  · unfold vor
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun j =>
      (isClosed_le (continuous_subtype_val.inner continuous_const)
        (continuous_subtype_val.inner continuous_const)).measurableSet
  · exact (isOpen_lt continuous_const (continuous_subtype_val.inner continuous_const)).measurableSet

/-- The pieces cover `{∃ i, t < ⟨v, ξ_i⟩}` (the index of the maximum). -/
theorem iUnion_vorUp (t : ℝ) :
    {v : sphere (0 : E N) 1 | ∃ i, t < ⟪(v : E N), ξ i⟫} = ⋃ i, vorUp ξ i t := by
  ext v
  simp only [mem_ofPred_eq, mem_iUnion, vorUp, vor, mem_inter_iff]
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨i0, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun j => ⟪(v : E N), ξ j⟫)
      ⟨i, Finset.mem_univ _⟩
    exact ⟨i0, fun j => hmax j (Finset.mem_univ _), hi.trans_le (hmax i (Finset.mem_univ _))⟩
  · rintro ⟨i, -, hi⟩
    exact ⟨i, hi⟩

/-- Two pieces meet inside a null great subsphere. -/
theorem aedisjoint_vorUp {ρ : ℝ} (hξ : IsRegularFam ξ ρ) (hρ : ρ < 1) (t : ℝ) {i j : Fin K}
    (hij : i ≠ j) : AEDisjoint (omega N) (vorUp ξ i t) (vorUp ξ j t) := by
  have hne : ξ i - ξ j ≠ 0 := sub_ne_zero.2 fun h => hij (hξ.injective hρ h)
  refine measure_mono_null ?_ (omega_hyperplane_null hne)
  intro v hv
  simp only [vorUp, vor, mem_inter_iff, mem_ofPred_eq] at hv
  simp only [mem_ofPred_eq, inner_sub_right]
  linarith [hv.1.1 j, hv.2.1 i]

/-- `1 − F(t) = Σ_i ω(V_i ∩ {⟨v, ξ_i⟩ > t})`. -/
theorem one_sub_simplexF_eq_sum (hN : 1 ≤ N) {ρ : ℝ} (hξ : IsRegularFam ξ ρ) (hρ : ρ < 1)
    (t : ℝ) : 1 - simplexF ξ t = ∑ i, (omega N).real (vorUp ξ i t) := by
  rw [← measureReal_compl_simplexSet hN, iUnion_vorUp]
  have h := measureReal_biUnion_finset₀ (μ := omega N) (s := (Finset.univ : Finset (Fin K)))
    (f := fun i => vorUp ξ i t) (fun i _ j _ hij => aedisjoint_vorUp ξ hξ hρ t hij)
    (fun i _ => (measurableSet_vorUp ξ i t).nullMeasurableSet)
  simp only [Finset.mem_univ, iUnion_true] at h
  exact h

end voronoi

section symmetry

variable {N k : ℕ} {ξ : Fin (k + 1) → E N} {ρ : ℝ}

/-- The reflection in the hyperplane `(ξ_0 − ξ_i)^⊥` permutes the family by the transposition
`(0 i)`. -/
theorem reflection_regular (hξ : IsRegularFam ξ ρ) (i : Fin (k + 1)) (j : Fin (k + 1)) :
    (ℝ ∙ (ξ 0 - ξ i))ᗮ.reflection (ξ j) = ξ (Equiv.swap 0 i j) := by
  by_cases h0 : j = 0
  · subst h0
    rw [Equiv.swap_apply_left, Submodule.reflection_sub (by rw [hξ.1, hξ.1])]
  by_cases hi : j = i
  · subst hi
    rw [Equiv.swap_apply_right]
    have h := Submodule.reflection_sub (F := E N) (v := ξ 0) (w := ξ j) (by rw [hξ.1, hξ.1])
    have h2 : (ℝ ∙ (ξ 0 - ξ j))ᗮ.reflection (ξ j) =
        (ℝ ∙ (ξ 0 - ξ j))ᗮ.reflection ((ℝ ∙ (ξ 0 - ξ j))ᗮ.reflection (ξ 0)) := by rw [h]
    rw [h2, Submodule.reflection_reflection]
  · rw [Equiv.swap_apply_of_ne_of_ne h0 hi]
    apply Submodule.reflection_mem_subspace_eq_self
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_left, hξ.2 0 j (Ne.symm h0),
      hξ.2 i j (Ne.symm hi), sub_self]

/-- Every piece has the measure of the piece of `ξ_0`. -/
theorem measureReal_vorUp_eq (hξ : IsRegularFam ξ ρ) (t : ℝ) (i : Fin (k + 1)) :
    (omega N).real (vorUp ξ i t) = (omega N).real (vorUp ξ 0 t) := by
  set R := (ℝ ∙ (ξ 0 - ξ i))ᗮ.reflection with hR
  have hRj : ∀ j, R (ξ j) = ξ (Equiv.swap 0 i j) := reflection_regular hξ i
  have hinv : ∀ j, R (ξ (Equiv.swap 0 i j)) = ξ j := fun j => by
    rw [hRj, Equiv.swap_apply_self]
  have hpre : sphereMap R ⁻¹' vorUp ξ i t = vorUp ξ 0 t := by
    ext v
    simp only [mem_preimage, vorUp, vor, mem_inter_iff, mem_ofPred_eq, coe_sphereMap]
    have hin : ∀ j, ⟪R v, ξ j⟫ = ⟪(v : E N), ξ (Equiv.swap 0 i j)⟫ := fun j =>
      calc ⟪R v, ξ j⟫ = ⟪R v, R (ξ (Equiv.swap 0 i j))⟫ := by rw [hinv]
        _ = ⟪(v : E N), ξ (Equiv.swap 0 i j)⟫ := LinearIsometryEquiv.inner_map_map _ _ _
    simp only [hin, Equiv.swap_apply_right]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun j => ?_, h2⟩
      have := h1 (Equiv.swap 0 i j)
      rwa [Equiv.swap_apply_self] at this
    · rintro ⟨h1, h2⟩
      exact ⟨fun j => h1 _, h2⟩
  rw [← hpre, omega_eq_omegaOf, omegaOf_real_preimage_sphereMap R (measurableSet_vorUp ξ i t)]

/-- `1 − F(t) = (k+1) ω(V_0 ∩ {⟨v, ξ_0⟩ > t})`. -/
theorem one_sub_simplexF_eq (hN : 1 ≤ N) (hξ : IsRegularFam ξ ρ) (hρ : ρ < 1) (t : ℝ) :
    1 - simplexF ξ t = (k + 1) * (omega N).real (vorUp ξ 0 t) := by
  rw [one_sub_simplexF_eq_sum ξ hN hξ hρ t]
  simp only [measureReal_vorUp_eq hξ t, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  ring

end symmetry

/-! ### The slice family and the section (the cap section of the slice lemma) -/

section slice

variable {n k : ℕ} {ξ : Fin (k + 1) → E (n + 1)} {ρ : ℝ}

/-- `ζ_j = (ξ_{j+1} − ρ ξ_0)/√(1−ρ²) ∈ ξ_0^⊥`. -/
noncomputable def sliceFam (ξ : Fin (k + 1) → E (n + 1)) (ρ : ℝ) (hξ : IsRegularFam ξ ρ)
    (j : Fin k) : (ℝ ∙ ξ 0)ᗮ :=
  ⟨(1 / Real.sqrt (1 - ρ ^ 2)) • (ξ j.succ - ρ • ξ 0), by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_smul_right, inner_sub_right,
      inner_smul_right, real_inner_self_eq_norm_sq, hξ.1 0, hξ.2 0 j.succ (Fin.succ_ne_zero j).symm]
    ring⟩

theorem coe_sliceFam (hξ : IsRegularFam ξ ρ) (j : Fin k) :
    ((sliceFam ξ ρ hξ j : (ℝ ∙ ξ 0)ᗮ) : E (n + 1)) =
      (1 / Real.sqrt (1 - ρ ^ 2)) • (ξ j.succ - ρ • ξ 0) := rfl

/-- `ξ_{j+1} = ρ ξ_0 + √(1−ρ²) ζ_j`. -/
theorem xi_succ_eq (hξ : IsRegularFam ξ ρ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (j : Fin k) :
    ξ j.succ = ρ • ξ 0 + Real.sqrt (1 - ρ ^ 2) • ((sliceFam ξ ρ hξ j : (ℝ ∙ ξ 0)ᗮ) : E (n + 1)) := by
  have hs : Real.sqrt (1 - ρ ^ 2) ≠ 0 := by
    rw [Real.sqrt_ne_zero']; nlinarith
  rw [coe_sliceFam, smul_smul, mul_one_div_cancel hs, one_smul]
  abel

/-- The slice family is regular with pairwise inner product `ρ/(1+ρ)`. -/
theorem sliceFam_regular (hξ : IsRegularFam ξ ρ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    (∀ j, ‖sliceFam ξ ρ hξ j‖ = 1) ∧
      ∀ i j, i ≠ j → ⟪sliceFam ξ ρ hξ i, sliceFam ξ ρ hξ j⟫ = ρ / (1 + ρ) := by
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith
  have hs2 : Real.sqrt (1 - ρ ^ 2) ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt h1ρ.le
  have hs : 0 < Real.sqrt (1 - ρ ^ 2) := Real.sqrt_pos.2 h1ρ
  -- the inner products of the unnormalised vectors
  have hinner : ∀ i j : Fin k, ⟪ξ i.succ - ρ • ξ 0, ξ j.succ - ρ • ξ 0⟫ =
      ⟪ξ i.succ, ξ j.succ⟫ - ρ ^ 2 := by
    intro i j
    rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, hξ.1 0,
      hξ.2 i.succ 0 (Fin.succ_ne_zero i), hξ.2 0 j.succ (Fin.succ_ne_zero j).symm, conj_trivial]
    ring
  have hcoe : ∀ i j : Fin k, ⟪sliceFam ξ ρ hξ i, sliceFam ξ ρ hξ j⟫ =
      (1 / Real.sqrt (1 - ρ ^ 2)) ^ 2 * (⟪ξ i.succ, ξ j.succ⟫ - ρ ^ 2) := by
    intro i j
    rw [Submodule.coe_inner, coe_sliceFam, coe_sliceFam, inner_smul_left, inner_smul_right,
      hinner, conj_trivial]
    ring
  refine ⟨fun j => ?_, fun i j hij => ?_⟩
  · have h := hcoe j j
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hξ.1] at h
    have h' : ‖sliceFam ξ ρ hξ j‖ ^ 2 = 1 := by
      rw [h, one_div, inv_pow, hs2]; field_simp
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h'
  · rw [hcoe, hξ.2 i.succ j.succ (fun h => hij (Fin.succ_injective _ h)), one_div, inv_pow, hs2]
    field_simp
    ring

/-- The inner product of a point of the geodesic from `ξ_0` with `ξ_{j+1}` (the cap section of the
slice lemma). -/
theorem inner_geod_xi (hξ : IsRegularFam ξ ρ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (w : sphere (0 : (ℝ ∙ ξ 0)ᗮ) 1) (x : ℝ) (j : Fin k) :
    ⟪((geodPolar (ξ 0) (hξ.1 0) (w, x) : sphere (0 : E (n + 1)) 1) : E (n + 1)), ξ j.succ⟫ =
      ρ * Real.cos x + Real.sqrt (1 - ρ ^ 2) * Real.sin x *
        ⟪((w : (ℝ ∙ ξ 0)ᗮ) : E (n + 1)), ((sliceFam ξ ρ hξ j : (ℝ ∙ ξ 0)ᗮ) : E (n + 1))⟫ := by
  rw [coe_geodPolar, geod, xi_succ_eq hξ hρ0 hρ1 j]
  have hwη : ⟪ξ 0, ((w : (ℝ ∙ ξ 0)ᗮ) : E (n + 1))⟫ = 0 :=
    inner_orthogonal_singleton (w : (ℝ ∙ ξ 0)ᗮ)
  have hζη : ⟪ξ 0, ((sliceFam ξ ρ hξ j : (ℝ ∙ ξ 0)ᗮ) : E (n + 1))⟫ = 0 :=
    inner_orthogonal_singleton (sliceFam ξ ρ hξ j)
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial,
    real_inner_self_eq_norm_sq, hξ.1 0, hζη, real_inner_comm (ξ 0) _, hwη]
  ring

end slice

/-! ### The step -/

section step

variable {n k : ℕ} {ξ : Fin (k + 1) → E (n + 1)} {ρ : ℝ}

/-- `c = √((1−ρ)/(1+ρ)) = (1−ρ)/√(1−ρ²)`. -/
theorem sqrt_ratio_eq (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    Real.sqrt ((1 - ρ) / (1 + ρ)) = (1 - ρ) / Real.sqrt (1 - ρ ^ 2) := by
  have h1 : 0 < 1 - ρ := by linarith
  have h2 : 0 < 1 + ρ := by linarith
  rw [eq_div_iff (Real.sqrt_pos.2 (by nlinarith)).ne', ← Real.sqrt_mul (div_pos h1 h2).le,
    show (1 - ρ) / (1 + ρ) * (1 - ρ ^ 2) = (1 - ρ) ^ 2 by field_simp; ring,
    Real.sqrt_sq h1.le]

/-- The section of `V_0 ∩ {⟨v, ξ_0⟩ > t}` at the angle `x ∈ (0, π)` (the cap section of the slice
lemma, Voronoi form): `{w : ⟨w, ζ_j⟩ ≤ c cot x for all j}` if `t < cos x`, empty otherwise (the
paper's slice lemma). -/
theorem section_vorUp (hξ : IsRegularFam ξ ρ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {x : ℝ}
    (hx : x ∈ Ioo 0 π) (t : ℝ) :
    {w : sphere (0 : (ℝ ∙ ξ 0)ᗮ) 1 | geodPolar (ξ 0) (hξ.1 0) (w, x) ∈ vorUp ξ 0 t} =
      if t < Real.cos x then
        {w : sphere (0 : (ℝ ∙ ξ 0)ᗮ) 1 | ∀ j, ⟪(w : (ℝ ∙ ξ 0)ᗮ), sliceFam ξ ρ hξ j⟫ ≤
          Real.sqrt ((1 - ρ) / (1 + ρ)) * (Real.cos x / Real.sin x)}
      else ∅ := by
  have hsin : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith
  have hs : 0 < Real.sqrt (1 - ρ ^ 2) := Real.sqrt_pos.2 h1ρ
  ext w
  have hg0 : ⟪((geodPolar (ξ 0) (hξ.1 0) (w, x) : sphere (0 : E (n + 1)) 1) : E (n + 1)), ξ 0⟫ =
      Real.cos x := by
    rw [coe_geodPolar]
    exact inner_geod_left (hξ.1 0) (inner_orthogonal_singleton (w : (ℝ ∙ ξ 0)ᗮ)) x
  simp only [mem_ofPred_eq, vorUp, vor, mem_inter_iff]
  rw [Fin.forall_fin_succ]
  simp only [hg0, le_refl, true_and, inner_geod_xi hξ hρ0 hρ1 w x, sqrt_ratio_eq hρ0 hρ1]
  by_cases ht : t < Real.cos x
  · rw [if_pos ht]
    simp only [mem_ofPred_eq, ht, and_true, Submodule.coe_inner]
    refine forall_congr' fun j => ?_
    rw [div_mul_div_comm, le_div_iff₀ (by positivity)]
    constructor <;> intro h <;> nlinarith [h]
  · rw [if_neg ht]
    simp only [mem_empty_iff_false, iff_false, not_and, not_lt]
    intro _
    exact not_lt.1 ht

/-- The slice family carried to `E n`. -/
noncomputable def sliceFamE (ξ : Fin (k + 1) → E (n + 1)) (ρ : ℝ) (hξ : IsRegularFam ξ ρ)
    (j : Fin k) : E n :=
  sliceEquiv (ξ 0) (hξ.1 0) (sliceFam ξ ρ hξ j)

theorem sliceFamE_regular (hξ : IsRegularFam ξ ρ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    IsRegularFam (sliceFamE ξ ρ hξ) (ρ / (1 + ρ)) :=
  isRegularFam_comp (sliceEquiv (ξ 0) (hξ.1 0)) (sliceFam_regular hξ hρ0 hρ1)

/-- `ω(V_0 ∩ {⟨v, ξ_0⟩ > cos X}) = ∫_0^X F′(c cot x) C_{n+1}′(x) dx`. -/
theorem measureReal_vorUp_zero (hn : 1 ≤ n) (hξ : IsRegularFam ξ ρ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {X : ℝ} (hX : X ∈ Icc (0 : ℝ) π) :
    (omega (n + 1)).real (vorUp ξ 0 (Real.cos X)) =
      ∫ x in (0 : ℝ)..X, simplexF (sliceFamE ξ ρ hξ)
        (Real.sqrt ((1 - ρ) / (1 + ρ)) * (Real.cos x / Real.sin x)) * capDensity (n + 1) x := by
  have hd : 2 ≤ n + 1 := by omega
  set c := Real.sqrt ((1 - ρ) / (1 + ρ)) with hc
  set Φ : ℝ → ℝ := fun x => simplexF (sliceFamE ξ ρ hξ) (c * (Real.cos x / Real.sin x)) with hΦ
  rw [measureReal_geodPolar hd (hξ.1 0) (measurableSet_vorUp ξ 0 _)]
  -- the right side: pull the constant `Z` out
  have hrhs : ∫ x in (0 : ℝ)..X, Φ x * capDensity (n + 1) x =
      (∫ x in (0 : ℝ)..X, Φ x * Real.sin x ^ (n + 1 - 2)) /
        ∫ t in (0 : ℝ)..π, Real.sin t ^ (n + 1 - 2) := by
    rw [← intervalIntegral.integral_div]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [capDensity]
    ring
  rw [hrhs]
  congr 1
  -- the section function agrees a.e. with the indicator of `{x ≤ X}` times `Φ · sin^{n−1}`
  have hae1 : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ ({X} : Set ℝ) := by
    rw [ae_iff]; simpa using measure_singleton (μ := (volume : Measure ℝ)) X
  have hae2 : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ ({π} : Set ℝ) := by
    rw [ae_iff]; simpa using measure_singleton (μ := (volume : Measure ℝ)) π
  have hae := hae1.and hae2
  rw [← intervalIntegral.integral_indicator (f := fun x => Φ x * Real.sin x ^ (n + 1 - 2)) hX]
  refine intervalIntegral.integral_congr_ae (hae.mono fun x hx hxI => ?_)
  rw [uIoc_of_le Real.pi_pos.le] at hxI
  simp only [mem_singleton_iff] at hx
  have hxo : x ∈ Ioo 0 π := ⟨hxI.1, lt_of_le_of_ne hxI.2 hx.2⟩
  rw [section_vorUp hξ hρ0 hρ1 hxo]
  have hlt : Real.cos X < Real.cos x ↔ x < X := by
    constructor
    · intro h
      by_contra hxX
      push_neg at hxX
      exact absurd h (not_lt.2 (Real.cos_le_cos_of_nonneg_of_le_pi hX.1 hxo.2.le hxX))
    · intro h
      exact Real.cos_lt_cos_of_nonneg_of_le_pi hxo.1.le hX.2 h
  by_cases hxX : x < X
  · rw [if_pos (hlt.2 hxX), indicator_of_mem (show x ∈ {y : ℝ | y ≤ X} from hxX.le)]
    simp only [hΦ]
    rw [simplexF_sphereMap (sliceEquiv (ξ 0) (hξ.1 0)) (sliceFam ξ ρ hξ)]
    rfl
  · have hXx : X < x := lt_of_le_of_ne (not_lt.1 hxX) (Ne.symm hx.1)
    rw [if_neg (fun h => hxX (hlt.1 h)), indicator_of_notMem
      (show x ∉ {y : ℝ | y ≤ X} from fun h => not_lt.2 h hXx)]
    simp

/-- **The step of the simplex recursion** in the angle variable: for a regular family
`ξ : Fin (k+1) → E (n+1)` with pairwise inner product `ρ ∈ (0, 1)` there is a regular family
`ζ : Fin k → E n` with pairwise inner product `ρ/(1+ρ)` such that, for `0 ≤ X ≤ π`,
`F_ξ(cos X) = 1 − (k+1) ∫_0^X F_ζ(c cot x) C_{n+1}′(x) dx`, `c = √((1−ρ)/(1+ρ))`. -/
theorem simplexF_step (hn : 1 ≤ n) (hξ : IsRegularFam ξ ρ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ ζ : Fin k → E n, IsRegularFam ζ (ρ / (1 + ρ)) ∧ ∀ X ∈ Icc (0 : ℝ) π,
      simplexF ξ (Real.cos X) = 1 - (k + 1) * ∫ x in (0 : ℝ)..X,
        simplexF ζ (Real.sqrt ((1 - ρ) / (1 + ρ)) * (Real.cos x / Real.sin x)) *
          capDensity (n + 1) x := by
  refine ⟨sliceFamE ξ ρ hξ, sliceFamE_regular hξ hρ0 hρ1, fun X hX => ?_⟩
  have h := one_sub_simplexF_eq (by omega) hξ hρ1 (Real.cos X)
  rw [measureReal_vorUp_zero hn hξ hρ0 hρ1 hX] at h
  linarith

end step

end Sausage.Simplex
