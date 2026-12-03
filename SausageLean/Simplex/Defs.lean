module

public import SausageLean.Caps
public import SausageLean.Cells

@[expose] public section

/-!
# The regular-simplex cap union: definitions

`F_n^k(ρ, t) = ω_n{v ∈ S^{n−1} : ⟨v, ξ_i⟩ ≤ t for 1 ≤ i ≤ k}` for `ξ_1, …, ξ_k` with all pairwise
inner products equal to `ρ` (the paper, before the simplex recursion). The paper
notes that any two such configurations are congruent, so `F` is a function of `(n, k, ρ, t)`; here
it is defined for a family `ξ : Fin k → E n` (`simplexF`), and every statement about it quantifies
over all regular families, so the congruence is never needed.

`G_{𝒮_p(γ)}(x) = 1 − F_d^p(cos γ, cos x)` (the simplex recursion's expression of `G`) is
`simplexF_compl_le_G` in `Simplex/Floor.lean`.
-/

namespace Sausage.Simplex

open MeasureTheory Set Metric
open scoped RealInnerProductSpace Real

/-- A family of unit vectors with all pairwise inner products equal to `ρ`: the regular simplex
`𝒮_k(arccos ρ)` as a family (the paper's notation). -/
def IsRegularFam {n k : ℕ} (ξ : Fin k → E n) (ρ : ℝ) : Prop :=
  (∀ i, ‖ξ i‖ = 1) ∧ ∀ i j, i ≠ j → ⟪ξ i, ξ j⟫ = ρ

/-- The sublevel set `{v : ⟨v, ξ_i⟩ ≤ t for all i}` of the unit sphere. -/
def simplexSet {n k : ℕ} (ξ : Fin k → E n) (t : ℝ) : Set (sphere (0 : E n) 1) :=
  {v | ∀ i, ⟪(v : E n), ξ i⟫ ≤ t}

/-- `F_n^k(ρ, t)` for the family `ξ`. -/
noncomputable def simplexF {n k : ℕ} (ξ : Fin k → E n) (t : ℝ) : ℝ :=
  (omega n).real (simplexSet ξ t)

theorem measurableSet_simplexSet {n k : ℕ} (ξ : Fin k → E n) (t : ℝ) :
    MeasurableSet (simplexSet ξ t) := by
  unfold simplexSet
  rw [ofPred_forall]
  exact MeasurableSet.iInter fun i =>
    (isClosed_le (continuous_subtype_val.inner continuous_const) continuous_const).measurableSet

theorem simplexSet_mono {n k : ℕ} (ξ : Fin k → E n) {s t : ℝ} (hst : s ≤ t) :
    simplexSet ξ s ⊆ simplexSet ξ t := fun _ hv i => (hv i).trans hst

theorem simplexF_nonneg {n k : ℕ} (ξ : Fin k → E n) (t : ℝ) : 0 ≤ simplexF ξ t :=
  measureReal_nonneg

/-- `F` is non-decreasing in `t`. -/
theorem simplexF_mono {n k : ℕ} (ξ : Fin k → E n) : Monotone (simplexF ξ) := fun _ _ hst =>
  measureReal_mono (simplexSet_mono ξ hst)

/-- `ω_n(S^{n−1}) = 1` for `n ≥ 1` (`omega_univ`). -/
theorem omega_real_univ {n : ℕ} (hn : 1 ≤ n) : (omega n).real univ = 1 := by
  rw [measureReal_def, omega_univ hn, ENNReal.toReal_one]

theorem simplexF_le_one {n k : ℕ} (hn : 1 ≤ n) (ξ : Fin k → E n) (t : ℝ) :
    simplexF ξ t ≤ 1 := by
  unfold simplexF
  calc (omega n).real (simplexSet ξ t) ≤ (omega n).real univ := measureReal_mono (subset_univ _)
    _ = 1 := omega_real_univ hn

/-- `F(t) = 1` for `t ≥ 1`: every `⟨v, ξ_i⟩ ≤ ‖v‖ ‖ξ_i‖ = 1`. -/
theorem simplexF_of_one_le {n k : ℕ} (hn : 1 ≤ n) {ξ : Fin k → E n}
    (hξ : ∀ i, ‖ξ i‖ = 1) {t : ℝ} (ht : 1 ≤ t) : simplexF ξ t = 1 := by
  unfold simplexF
  have h : simplexSet ξ t = univ := by
    ext v
    simp only [simplexSet, mem_ofPred_eq, mem_univ, iff_true]
    intro i
    calc ⟪(v : E n), ξ i⟫ ≤ ‖(v : E n)‖ * ‖ξ i‖ := real_inner_le_norm _ _
      _ = 1 := by rw [norm_eq_of_mem_sphere v, hξ i, one_mul]
      _ ≤ t := ht
  rw [h, omega_real_univ hn]

/-- The measure of the complement `{v : ∃ i, t < ⟨v, ξ_i⟩}` is `1 − F(t)`. -/
theorem measureReal_compl_simplexSet {n k : ℕ} (hn : 1 ≤ n) (ξ : Fin k → E n) (t : ℝ) :
    (omega n).real {v : sphere (0 : E n) 1 | ∃ i, t < ⟪(v : E n), ξ i⟫} = 1 - simplexF ξ t := by
  have h : {v : sphere (0 : E n) 1 | ∃ i, t < ⟪(v : E n), ξ i⟫} = (simplexSet ξ t)ᶜ := by
    ext v
    simp only [simplexSet, mem_ofPred_eq, mem_compl_iff, not_forall, not_le]
  rw [h, measureReal_compl (measurableSet_simplexSet ξ t), omega_real_univ hn]
  rfl

/-- The points of a regular family with `ρ < 1` are pairwise distinct. -/
theorem IsRegularFam.injective {n k : ℕ} {ξ : Fin k → E n} {ρ : ℝ} (hξ : IsRegularFam ξ ρ)
    (hρ : ρ < 1) : Function.Injective ξ := by
  intro i j hij
  by_contra hne
  have h := hξ.2 i j hne
  rw [hij, real_inner_self_eq_norm_sq, hξ.1 j] at h
  norm_num at h
  linarith

end Sausage.Simplex
