module

public import SausageLean.LevyProof.TwoPoint

@[expose] public section

/-!
# Lévy's inequality, layer 4: the extremal class `M(A)` and its compactness

FLM 1977 Appendix, Lemma 8.1:
for closed `A ⊆ S^{n−1}` let `M(A) = {C closed : μ(C) = μ(A), μ(C_ε) ≤ μ(A_ε) ∀ ε > 0}`; `M(A)` is
closed in the (compact) space of closed subsets with the Hausdorff metric, and an upper
semicontinuous functional attains its maximum on it. Here the hyperspace is Mathlib's
`NonemptyCompacts (X d)` (compact, Hausdorff metric), the functional is `B ↦ ω(B ∩ C)` for a
fixed measurable `C`, and `M(A)` is written with `ε ≥ 0` (the case `ε = 0` is `ω(B) ≤ ω(A)`,
since `B_0 = B`).
-/

open MeasureTheory Metric Set InnerProductGeometry Filter Topology TopologicalSpace
open scoped RealInnerProductSpace Real ENNReal

noncomputable section

namespace Sausage

namespace LevyProof

variable {d : ℕ}

/-- The hyperspace of nonempty compact subsets of the sphere (Hausdorff metric). -/
abbrev NC (d : ℕ) := NonemptyCompacts (X d)

/-- FLM's class `M(A)`: nonempty closed `B` with `ω(B) = ω(A)` and `ω(B_ε) ≤ ω(A_ε)` for all
`ε ≥ 0` (the `ε = 0` clause is `ω(B) ≤ ω(A)`; the first clause is the reverse inequality). -/
def M (A : Set (X d)) : Set (NC d) :=
  {B | omega d A ≤ omega d (B : Set (X d)) ∧
    ∀ ε, 0 ≤ ε → omega d (thick (B : Set (X d)) ε) ≤ omega d (thick A ε)}

lemma omega_eq_of_mem_M {A : Set (X d)} {B : NC d} (hB : B ∈ M A) :
    omega d (B : Set (X d)) = omega d A := by
  refine le_antisymm ?_ hB.1
  have := hB.2 0 le_rfl
  rwa [thick_zero, thick_zero] at this

/-- `A ∈ M(A)`. -/
lemma self_mem_M {A : Set (X d)} (hA : IsClosed A) (hne : A.Nonempty) :
    (⟨⟨A, hA.isCompact⟩, hne⟩ : NC d) ∈ M A :=
  ⟨le_rfl, fun _ _ => le_rfl⟩

/-- `B ↦ ω(B ∩ C)` is upper semicontinuous on the hyperspace: a set Hausdorff-close to `B` lies
in a small angular neighbourhood of `B`, whose measure is close to `ω(B)` from above. -/
lemma upperSemicontinuous_omega_inter {C : Set (X d)} (hC : MeasurableSet C) :
    UpperSemicontinuous fun B : NC d => omega d ((B : Set (X d)) ∩ C) := by
  intro B t ht
  have hBc : IsClosed (B : Set (X d)) := B.isCompact.isClosed
  have hBne : (B : Set (X d)).Nonempty := B.nonempty
  have h0 : omega d (thick (B : Set (X d)) 0 ∩ C) < t := by rwa [thick_zero]
  obtain ⟨η, hη, hηt⟩ := exists_gt_omega_thick_inter_lt hBc hBne hC h0
  have hπ := Real.pi_pos
  have hmem : ball B (2 / π * η) ∈ 𝓝 B := ball_mem_nhds B (by positivity)
  filter_upwards [hmem] with B' hB'
  rw [mem_ball, TopologicalSpace.NonemptyCompacts.dist_eq] at hB'
  calc omega d ((B' : Set (X d)) ∩ C)
      ≤ omega d (thick (B : Set (X d)) η ∩ C) :=
        measure_mono (inter_subset_inter_left _
          (subset_thick_of_hausdorffDist_lt B'.nonempty hBne hB'))
    _ < t := hηt

/-- `M(A)` is closed in the hyperspace (FLM Lemma 8.1's proof). -/
lemma isClosed_M {A : Set (X d)} (hA : IsClosed A) (hne : A.Nonempty) : IsClosed (M A) := by
  have h1 : IsClosed {B : NC d | omega d A ≤ omega d (B : Set (X d))} := by
    have husc := upperSemicontinuous_omega_inter (d := d) (C := univ) MeasurableSet.univ
    simp only [inter_univ] at husc
    have hopen := husc.isOpen_preimage (omega d A)
    rw [← isOpen_compl_iff]
    convert hopen using 1
    ext B
    simp [not_le]
  have h2 : IsClosed {B : NC d |
      ∀ ε, 0 ≤ ε → omega d (thick (B : Set (X d)) ε) ≤ omega d (thick A ε)} := by
    rw [← closure_subset_iff_isClosed]
    intro B hB ε hε
    have hπ := Real.pi_pos
    -- for every `η > 0`, some `B' ∈ M(A)` is Hausdorff-close to `B`, so `B_ε ⊆ B'_{ε+η}`
    have key : ∀ η, 0 < η → omega d (thick (B : Set (X d)) ε) ≤ omega d (thick A (ε + η)) := by
      intro η hη
      obtain ⟨B', hB'mem, hB'dist⟩ := Metric.mem_closure_iff.1 hB (2 / π * η) (by positivity)
      rw [TopologicalSpace.NonemptyCompacts.dist_eq] at hB'dist
      have hsub : (B : Set (X d)) ⊆ thick (B' : Set (X d)) η :=
        subset_thick_of_hausdorffDist_lt B.nonempty B'.nonempty hB'dist
      calc omega d (thick (B : Set (X d)) ε)
          ≤ omega d (thick (thick (B' : Set (X d)) η) ε) :=
            measure_mono (thick_mono hsub le_rfl)
        _ ≤ omega d (thick (B' : Set (X d)) (η + ε)) :=
            measure_mono (thick_thick_subset _ _ _)
        _ ≤ omega d (thick A (η + ε)) := hB'mem (η + ε) (by linarith)
        _ = omega d (thick A (ε + η)) := by rw [add_comm]
    -- let `η ↓ 0`: `ω(A_{ε+η}) → ω(A_ε)`
    refine ge_of_tendsto (tendsto_omega_thick hA hne ε) ?_
    filter_upwards [self_mem_nhdsWithin] with η' hη'
    have hη' : ε < η' := hη'
    have := key (η' - ε) (by linarith)
    rwa [show ε + (η' - ε) = η' by ring] at this
  exact h1.inter h2

/-- The maximiser: some `B ∈ M(A)` maximises `ω(B ∩ C)` over `M(A)`. -/
lemma exists_max_M {A : Set (X d)} (hA : IsClosed A) (hne : A.Nonempty) {C : Set (X d)}
    (hC : MeasurableSet C) :
    ∃ B ∈ M A, ∀ B' ∈ M A, omega d ((B' : Set (X d)) ∩ C) ≤ omega d ((B : Set (X d)) ∩ C) := by
  obtain ⟨B, hB, hmax⟩ :=
    ((upperSemicontinuous_omega_inter hC).upperSemicontinuousOn (M A)).exists_isMaxOn
      ⟨_, self_mem_M hA hne⟩ (isClosed_M hA hne).isCompact
  exact ⟨B, hB, fun B' hB' => hmax hB'⟩

end LevyProof

end Sausage
