module

public import FixedDim.Defs
public import FixedDim.Spine

@[expose] public section

/-!
# The `d = 24` challenge, solved

Each theorem below has the name and the statement of the corresponding theorem of
`Challenge.lean`, over the definitions of `FixedDim/Defs.lean` (a verbatim copy of the challenge's
definitions section). Every one of those definitions has the same body as the corresponding
definition of the formalization in `SausageLean/`, so each statement is definitionally the type
of `Sausage.FixedDim.<name>` (`FixedDim/Spine.lean`) at `D = 24` (`Dim.lean`), and the proof is
that theorem; `hd.trans rfl` turns the hypothesis `d = 24` into `d = D`, and fails to compile
unless `D` is `24`.
The `#print axioms` checks at the end fail the build unless both theorems depend on exactly
`propext`, `Classical.choice` and `Quot.sound`.
-/

open MeasureTheory Metric Set

namespace Standalone.Challenge

theorem sausage_inequality {d : ℕ} (hd : d = 24) (C : Finset (E d)) (hC : IsPacking C)
    (hn : C.Nonempty) :
    sausageBound d C.card ≤ volume.real (hullBody C) :=
  Sausage.FixedDim.sausage_inequality (hd.trans rfl) C hC hn

theorem sausage_equality_iff {d : ℕ} (hd : d = 24) (C : Finset (E d)) (hC : IsPacking C)
    (hn : C.Nonempty) :
    volume.real (hullBody C) = sausageBound d C.card ↔ IsSausage C :=
  Sausage.FixedDim.sausage_equality_iff (hd.trans rfl) C hC hn

/-- info: 'Standalone.Challenge.sausage_inequality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sausage_inequality

/-- info: 'Standalone.Challenge.sausage_equality_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sausage_equality_iff

end Standalone.Challenge
