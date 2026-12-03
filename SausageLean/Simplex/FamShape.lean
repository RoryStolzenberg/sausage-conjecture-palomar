module

public import SausageLean.Small.DPRowData

@[expose] public section

/-!
# The family shape gate in two linear parts

`FamLit.shapeCheck` (`Small/DPRowData.lean`) decides `F.nodes.Pairwise (· < ·)`. That is a
quadratic number of comparisons, and the kernel keeps every reduction of one `decide` in its
caches. On a family of 3 698 nodes (`J = 19200`, step 2) one `decide +kernel` of the gate was
killed at 80 GB resident. Here the same gate is split into a one-pass strictly-increasing check
`sortedLt` (linear) and the remaining conjuncts. `shapeCheck_of_parts` reassembles `shapeCheck`
from the two, so every consumer of `famCheck` is unchanged.
-/

namespace Sausage.Simplex

open Sausage.Small.DP

/-- Strictly increasing, in one pass over consecutive pairs. -/
def sortedLt : List ℕ → Bool
  | a :: b :: rest => decide (a < b) && sortedLt (b :: rest)
  | _ => true

theorem pairwise_of_sortedLt : ∀ {l : List ℕ}, sortedLt l = true → l.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
    simp only [sortedLt, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := pairwise_of_sortedLt h.2
    refine List.Pairwise.cons (fun c hc => ?_) ih
    rcases List.mem_cons.1 hc with rfl | hc
    · exact h.1
    · exact h.1.trans (List.rel_of_pairwise_cons ih hc)

/-- **`shapeCheck` from its two linear parts.** -/
theorem shapeCheck_of_parts {F : FamLit} (hs : sortedLt F.nodes = true)
    (hr : (decide (1 ≤ F.n) && decide (F.nodes.getLast? = some F.J) &&
      decide (F.Cbar.length = F.J + 1) && decide (F.bL.length = F.n) &&
      decide (F.d = 5 ∨ F.d = 6 ∨ F.d = 7) && decide (2 ≤ F.J) && decide (F.J % 2 = 0) &&
      decide (1 ≤ F.Lden) && decide (2 * (F.Lden : Int) ≤ F.Lnum)) = true) :
    F.shapeCheck = true := by
  have hp := pairwise_of_sortedLt hs
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := hr
  unfold FamLit.shapeCheck
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, hp⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩

end Sausage.Simplex
