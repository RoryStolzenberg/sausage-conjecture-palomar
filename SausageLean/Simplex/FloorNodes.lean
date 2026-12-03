module

public import SausageLean.Simplex.Floor

@[expose] public section

/-!
# The floors of a DP row at a bare list of nodes

`floors_sub` (`Simplex/Floor.lean`) reads the nodes of a small-arity family (`FamLit`). The DP
rows at `8 ≤ d ≤ 41` (`DPMid/`) carry their own family structure. This file
states the same conclusion for any list of grid indices `nodes` on the grid `x = mπ/J`: if the
floor walk passes, then `fL[i]/2^PP ≤ G_E(nodes[i]·π/J)` for every code `E` of the row's class.
That is the sub-code floor of the SUB-m rows of the paper's table of DP bounds (`d ∈ [8, 13]`,
`k ≤ 6`). Like `floors_sub`, it rests on the sub-code comparison as `Csikos.sub_code_gram`, which
rests on no cited statement.
-/

namespace Sausage.Simplex

open Real Sausage.Simplex.Core Sausage.Small.DP

/-- **The sub-code floors at a list of grid indices.** With an upper table at `(d, min k d, cos γ₀)`
on the grid `mπ/M` and `floorWalk` passing on `nodes ⊆ [0, J]`, every `fL[i]` is below
`G_E(nodes[i]·π/J)` on the class `rowClass d k L`. -/
theorem floors_sub_nodes {P PP M W d k J : ℕ} (hd : 3 ≤ d) (hk : 1 ≤ k) (hM : 0 < M) (hPP : PP ≤ P)
    (hW : 0 < W) (hJ : 0 < J) {T0 : List (List Int)} (hT0 : ChunkShape W T0)
    (hT : UpperTab P M d (min k d) (cos gamma0) T0.flatten) {nodes : List ℕ}
    (hn : ∀ m ∈ nodes, m ≤ J) {fL : List Int} (hwalk : floorWalk P PP M J W T0 nodes fL = true)
    (L : ℝ) :
    ∀ i < nodes.length, ∀ Ecode ∈ rowClass d k L,
      (fL.getD i 0 : ℝ) / 2 ^ PP ≤ G Ecode (nodes.getD i 0 * π / J) := by
  obtain ⟨-, hcells⟩ := floorWalk_spec P PP M J W T0 nodes fL hwalk
  intro i hi Ecode hE
  obtain ⟨tq, htq, hf⟩ := hcells i hi
  have hmem : nodes.getD i 0 ∈ nodes := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    exact List.getElem_mem hi
  exact floor_of_class hd hk hM hPP hT hJ (hn _ hmem) (getD_of_head_dropChunked hW hT0 htq) hf L
    Ecode hE

end Sausage.Simplex
