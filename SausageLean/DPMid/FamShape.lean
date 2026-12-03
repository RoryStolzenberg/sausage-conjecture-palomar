module

public import SausageLean.DPMid.Gates
public import SausageLean.Simplex.FamShape

@[expose] public section

/-!
# The family gate with a linear shape check

`FamG.shapeCheck` (`DPMid/Data.lean`) decides `F.nodes.Pairwise (· < ·)`, a quadratic number of
comparisons, all kept in the kernel's caches for the one `decide`. A family at `J = 2400` has about
1 150 nodes. Here the strictly-increasing conjunct is checked by `Simplex.sortedLt` (one pass over
consecutive pairs, `Simplex/FamShape.lean`), and the rest of the gate separately:

* `shapeCheck_of_sorted` reassembles `shapeCheck` from `sortedLt F.nodes` and `shapeRest`;
* `famCheck_of_sorted` reassembles `famCheck` from `sortedLt F.nodes` and `famRest` (the whole
  family gate with `shapeRest` in place of `shapeCheck`), for the families checked in one `decide`.

What is checked is unchanged: `famCheck` is the gate every row consumes.
-/

namespace Sausage.AllD.DPMid

open Sausage Sausage.Cert Sausage.Cert.DI Sausage.Small.DP

namespace FamG

variable (F : FamG)

/-- `shapeCheck` without its strictly-increasing conjunct. -/
def shapeRest : Bool :=
  decide (1 ≤ F.n) && decide (F.nodes.getLast? = some F.J) && decide (F.Cbar.length = F.J + 1) &&
  decide (F.bL.length = F.n) && decide (3 ≤ F.d) && decide (2 ≤ F.J) &&
  decide (F.J % 2 = 0) && decide (1 ≤ F.Lden) && decide (2 * (F.Lden : Int) ≤ F.Lnum)

/-- `famCheck` with `shapeRest` in place of `shapeCheck`. -/
def famRest : Bool :=
  F.shapeRest && invCheck 64 (zEncl F.d) F.IZ &&
    gridCheckG F.d F.J F.IZ 0 F.Cbar F.cosT F.sinT && allIdx F.bCheckAt F.n &&
    F.x0Check && F.ithetaCheck && gTabWalk F.d F.J F.IZM 0 F.gTab F.sinT

end FamG

/-- **`shapeCheck` from its linear parts.** -/
theorem shapeCheck_of_sorted {F : FamG} (hs : Simplex.sortedLt F.nodes = true)
    (hr : F.shapeRest = true) : F.shapeCheck = true := by
  have hp := Simplex.pairwise_of_sortedLt hs
  unfold FamG.shapeRest at hr
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := hr
  unfold FamG.shapeCheck
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, hp⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩

/-- **`famCheck` from `sortedLt` and the rest of the gate.** -/
theorem famCheck_of_sorted {F : FamG} (hs : Simplex.sortedLt F.nodes = true)
    (hr : F.famRest = true) : F.famCheck = true := by
  unfold FamG.famRest at hr
  simp only [Bool.and_eq_true] at hr
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hr
  unfold FamG.famCheck
  rw [shapeCheck_of_sorted hs h1, h2, h3, h4, h5, h6, h7]; rfl

end Sausage.AllD.DPMid
