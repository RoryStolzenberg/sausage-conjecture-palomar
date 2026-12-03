module

public import SausageLean.Small.DischargeCore
public import SausageLean.Simplex.Defs

@[expose] public section

/-!
# Existence of the regular simplex `𝒮_p(γ)`

The paper (in its conventions, and before the simplex recursion): "such points
exist" for `p ≤ d` and `−1/(p−1) ≤ cos γ < 1`. The explicit family in `E d` is
`ξ_i = a e_i + b Σ_{j<p} e_j` with `a = √(1−ρ)` and `b = (√(1−ρ+pρ) − a)/p`: then `‖ξ_i‖² = 1` and
`⟨ξ_i, ξ_j⟩ = ρ` for `i ≠ j`. `Csikos.sub_code_gram` (the sub-code comparison) takes a regular code
`F` as a hypothesis; `exists_isRegularCode` is what lets a bound proved for every regular code be
used.
-/

namespace Sausage.Simplex

open Real Finset
open scoped RealInnerProductSpace

/-- The `i`-th standard basis vector of `E n`, for `i < p ≤ n`. -/
noncomputable def std {n p : ℕ} (hp : p ≤ n) (i : Fin p) : E n :=
  EuclideanSpace.single (Fin.castLE hp i) 1

theorem inner_std_std {n p : ℕ} (hp : p ≤ n) (i j : Fin p) :
    ⟪std hp i, std hp j⟫ = if i = j then 1 else 0 := by
  unfold std
  rw [EuclideanSpace.inner_single_left, PiLp.single_apply]
  by_cases h : i = j
  · subst h; simp
  · have h' : j ≠ i := Ne.symm h
    simp [h, h']

/-- `v = Σ_j e_j`. -/
noncomputable def allOnes {n p : ℕ} (hp : p ≤ n) : E n := ∑ j : Fin p, std hp j

theorem inner_std_allOnes {n p : ℕ} (hp : p ≤ n) (i : Fin p) : ⟪std hp i, allOnes hp⟫ = 1 := by
  unfold allOnes
  rw [inner_sum]
  simp only [inner_std_std]
  rw [Finset.sum_ite_eq]
  simp

theorem inner_allOnes_std {n p : ℕ} (hp : p ≤ n) (i : Fin p) : ⟪allOnes hp, std hp i⟫ = 1 := by
  rw [real_inner_comm]; exact inner_std_allOnes hp i

theorem inner_allOnes_allOnes {n p : ℕ} (hp : p ≤ n) : ⟪allOnes hp, allOnes hp⟫ = p := by
  have : ∀ w : E n, ⟪allOnes hp, w⟫ = ∑ j : Fin p, ⟪std hp j, w⟫ := fun w => by
    unfold allOnes; rw [sum_inner]
  rw [this]
  simp [inner_std_allOnes]

/-- The family `ξ_i = a e_i + b v`. -/
noncomputable def regFam {n p : ℕ} (hp : p ≤ n) (a b : ℝ) (i : Fin p) : E n :=
  a • std hp i + b • allOnes hp

theorem inner_regFam {n p : ℕ} (hp : p ≤ n) (a b : ℝ) (i j : Fin p) :
    ⟪regFam hp a b i, regFam hp a b j⟫ =
      a * a * (if i = j then 1 else 0) + 2 * a * b + b * b * p := by
  unfold regFam
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, inner_std_std,
    inner_std_allOnes, inner_allOnes_std, inner_allOnes_allOnes, conj_trivial]
  ring

/-- **Existence of a regular family** in `E n` with `p ≤ n` points and pairwise inner product `ρ`,
for `ρ < 1` and `1 + (p − 1)ρ ≥ 0` (the paper's `−1/(p−1) ≤ ρ`). -/
theorem exists_isRegularFam {n p : ℕ} (hp : p ≤ n) (hp1 : 1 ≤ p) {ρ : ℝ} (hρ1 : ρ < 1)
    (hρ : 0 ≤ 1 + ((p : ℝ) - 1) * ρ) : ∃ ξ : Fin p → E n, IsRegularFam ξ ρ := by
  set a : ℝ := Real.sqrt (1 - ρ) with ha
  set s : ℝ := Real.sqrt (1 - ρ + p * ρ) with hs
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp1
  have ha2 : a * a = 1 - ρ := Real.mul_self_sqrt (by linarith)
  have hs2 : s * s = 1 - ρ + p * ρ := Real.mul_self_sqrt (by linarith)
  set b : ℝ := (s - a) / p with hb
  have hkey : 2 * a * b + b * b * p = ρ := by
    rw [hb]
    field_simp
    nlinarith [ha2, hs2]
  refine ⟨regFam hp a b, fun i => ?_, fun i j hij => ?_⟩
  · have h2 : ‖regFam hp a b i‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, inner_regFam, if_pos rfl]
      nlinarith [ha2, hkey]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2
  · rw [inner_regFam, if_neg hij]
    linarith [hkey]

/-- **Existence of the regular code `𝒮_p(γ)`** in `E d`, as a `Finset`, for `1 ≤ p ≤ d`,
`0 < γ ≤ π` with `1 + (p − 1) cos γ ≥ 0`. -/
theorem exists_isRegularCode {d p : ℕ} (hp : p ≤ d) (hp1 : 1 ≤ p) {γ : ℝ} (hγ0 : 0 < γ)
    (hγπ : γ ≤ π) (hρ : 0 ≤ 1 + ((p : ℝ) - 1) * Real.cos γ) :
    ∃ F : Finset (E d), IsRegularCode F p γ := by
  have hρ1 : Real.cos γ < 1 := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) hγπ hγ0
    simpa using this
  obtain ⟨ξ, hξ⟩ := exists_isRegularFam hp hp1 hρ1 hρ
  have hinj := hξ.injective hρ1
  refine ⟨Finset.univ.image ξ, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  · intro η hη
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hη
    exact hξ.1 i
  · intro η hη η' hη' hne
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hη
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hη'
    exact hξ.2 i j (fun h => hne (by rw [h]))

end Sausage.Simplex
