module

public import SausageLean.Small.DischargeCore
public import SausageLean.Csikos.Cprime

@[expose] public section

/-!
# The sub-code comparison, from the proved code-contraction lemma

`sub_code_gram` is the sub-code comparison, with the union inequality of the code-contraction lemma
supplied by `cprime_union_gram` (proved along the Gram path), so it rests on no cited statement.
-/

open MeasureTheory Metric Set InnerProductGeometry
open scoped RealInnerProductSpace Real

noncomputable section

namespace Sausage.Csikos

/-- **The sub-code comparison**: "Let `m ≥ 1`, let `E` be an `m`-code at separation `γ ∈ (0, π]`,
and let `p = min{m, d}` with `cos γ ≥ −1/(p−1)` if `p ≥ 2`. Then `G_E(x) ≥ G_{𝒮_p(γ)}(x)` for every
`x ∈ [0, π]`." The paper's proof: a `p`-subset `S ⊆ E` has `G_E ≥ G_S`, and the code-contraction
lemma (`cprime_union_gram`) gives `G_S ≥ G_{𝒮_p(γ)}`. The hypothesis on the separation is `0 ≤ γ`,
with no upper bound: weaker than the paper's `γ ∈ (0, π]`, so this is the paper's statement and
more. `cos γ ≥ −1/(p−1)`, the existence condition of `𝒮_p(γ)`, is not used. -/
theorem sub_code_gram {d m : ℕ} (hd : 3 ≤ d) (hm : 1 ≤ m) (Ecode : Finset (E d))
    (hcard : Ecode.card = m) (hE : ∀ η ∈ Ecode, ‖η‖ = 1) {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hsep : Separated Ecode γ)
    (_hγ : 2 ≤ min m d → -1 / ((min m d : ℝ) - 1) ≤ Real.cos γ) (F : Finset (E d))
    (hF : IsRegularCode F (min m d) γ) {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ π) :
    G F x ≤ G Ecode x := by
  classical
  set p := min m d with hp
  have hp1 : 1 ≤ p := le_min hm (by omega)
  have hpd : p ≤ d := min_le_right _ _
  have hpm : p ≤ m := min_le_left _ _
  obtain ⟨S, hSE, hScard⟩ := Finset.le_card_iff_exists_subset_card.1 (hcard ▸ hpm)
  have hSne : S.Nonempty := Finset.card_pos.1 (by omega)
  have hEne : Ecode.Nonempty := hSne.mono hSE
  have hFne : F.Nonempty := Finset.card_pos.1 (by rw [hF.1]; omega)
  -- `G_S ≤ G_E`: `α_E ≤ α_S` pointwise
  have hGSE : G S x ≤ G Ecode x := by
    unfold G
    refine measureReal_mono fun u hu => ?_
    simp only [mem_ofPred_eq] at hu ⊢
    refine le_trans ?_ hu
    simp only [alphaE, hSne, hEne, dite_true]
    rw [Finset.le_inf'_iff]
    intro η hη
    exact Finset.inf'_le _ (hSE hη)
  -- `G` of a code is the measure of the union of its caps
  have hGU : ∀ (D : Finset (E d)) (hD : D.Nonempty) (e : Fin p → E d), (∀ i, e i ∈ D) →
      (∀ s ∈ D, ∃ i, e i = s) → G D x = (omega d).real (⋃ i, cap (e i) x) := by
    intro D hD e he hsurj
    unfold G
    congr 1
    ext u
    simp only [mem_ofPred_eq, mem_iUnion, cap, alphaE, hD, dite_true, Finset.inf'_le_iff]
    constructor
    · rintro ⟨s, hs, hsx⟩
      obtain ⟨i, rfl⟩ := hsurj s hs
      exact ⟨i, hsx⟩
    · rintro ⟨i, hi⟩
      exact ⟨e i, he i, hi⟩
  obtain ⟨η, hηinj, hηS, hηsurj⟩ := exists_tuple_of_card S hScard
  obtain ⟨f, hfinj, hfF, hfsurj⟩ := exists_tuple_of_card F hF.1
  rw [hGU F hFne f hfF hfsurj, hGU S hSne η hηS hηsurj] at *
  refine le_trans (cprime_union_gram hd hp1 hpd η f (fun i => hE _ (hSE (hηS i)))
    (fun i => hF.2.1 _ (hfF i)) hηinj hfinj (fun i j hij => ?_) hx0 hx) hGSE
  have hne : η i ≠ η j := fun h => (ne_of_lt hij) (hηinj h)
  have hfne : f i ≠ f j := fun h => (ne_of_lt hij) (hfinj h)
  rw [hF.2.2 _ (hfF i) _ (hfF j) hfne]
  have hu1 := hE _ (hSE (hηS i))
  have hu2 := hE _ (hSE (hηS j))
  have e1 : ⟪η i, η j⟫ = Real.cos (angle (η i) (η j)) := by
    rw [cos_angle, hu1, hu2, one_mul, div_one]
  rw [e1]
  exact Real.cos_le_cos_of_nonneg_of_le_pi hγ0 (angle_le_pi _ _)
    (hsep _ (hSE (hηS i)) _ (hSE (hηS j)) hne)

end Sausage.Csikos
