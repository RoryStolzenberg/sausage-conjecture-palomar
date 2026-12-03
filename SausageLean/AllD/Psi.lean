module

public import SausageLean.AllD.PsiLow
public import SausageLean.AllD.PsiHigh

@[expose] public section

/-!
# `Ψ_d > 0` on `[0, π/2)` for every `d ≥ 3`

"Let `d ≥ 3`. Then `Ψ_d(x₁) > 0` for `0 ≤ x₁ < π/2`, and `Ψ_d(0) ≥ (√2 − 1) K_d/(d − 1)`."
The two halves of the paper's proof are the two modules imported here:

* on `[0, π/4]`, `Ψ_d` is non-decreasing (`Psi1_zero_le_of_le_quarter`, `d ≥ 3`) and
  `Ψ_d(0) ≥ (√2 − 1) K_d/(d − 1) > 0` (`Psi1_zero_ge`);
* on `[π/4, π/2)`, `Ψ_d = psiG d` (`Psi1_eq_psiG`), and `psiG d > 0` there once
  `psiG d (π/4) = Ψ_d(π/4) > 0` (`psiG_pos`).

`Psi1_pos_aux` has the same statement as `Sausage.AllD.Psi1_pos` of the full formalization.
-/

open Real Sausage Set

noncomputable section

namespace Sausage.AllD

/-- **First clause**: `Ψ_d > 0` on `[0, π/2)` for `d ≥ 3`. -/
theorem Psi1_pos_aux {d : ℕ} (hd : 3 ≤ d) : ∀ x ∈ Ico (0 : ℝ) (π / 2), 0 < Psi1 d x := by
  intro x hx
  have hpi := Real.pi_pos
  have hd2 : 2 ≤ d := by omega
  have h0 : 0 < Psi1 d 0 := by
    refine lt_of_lt_of_le ?_ (Psi1_zero_ge hd2)
    have h1 : (1 : ℝ) < √2 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
    exact div_pos (mul_pos (by linarith) (K_pos d)) (by linarith)
  rcases le_or_gt x (π / 4) with hq | hq
  · exact h0.trans_le (Psi1_zero_le_of_le_quarter hd hx.1 hq)
  · rw [Psi1_eq_psiG hd2 hq.le hx.2]
    refine psiG_pos hd2 hq.le hx.2 ?_
    rw [← Psi1_eq_psiG hd2 le_rfl (by linarith)]
    exact h0.trans_le (Psi1_zero_le_of_le_quarter hd (by positivity) le_rfl)

end Sausage.AllD
