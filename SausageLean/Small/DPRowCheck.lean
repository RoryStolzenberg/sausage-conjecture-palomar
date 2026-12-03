module

public import SausageLean.Small.DP

@[expose] public section

/-!
# Row assembly for `dpCheck` (Mathlib-free)

A generated row does not ship `Ĝ_i` per band: the nodes sit on
the `U`-grid, `x_i = m_i h`, so `Ĝ_i(j) = C̄(min{j + m_i, J})` with `C̄(m) = C_d(mπ/J)` one table of
`J + 1` enclosures per family (`bandG`). And the row's kernel work is split into one theorem per
band (`cellsFull` for `i ≤ n − 2`, `cellsEnd` for the last band): the kernel cost per cell and
the literal elaboration both grow superlinearly past
≈ 1 000 cells per declaration, so a `(J + 1)`-cell theorem per band keeps every declaration at
`J + 1` cells. `walk_cons_iff` and `dpCheck_of_walk` reassemble `dpCheck C = true` from the band
theorems without re-evaluating anything.
-/

namespace Sausage.Small.DP

/-- The enclosure row of band `i` from the grid table: `(bandG C̄ m)[j] = C̄[min{j + m, J}]` when
`|C̄| = J + 1` (`bandG_getElem?`): drop the first `m` entries, pad with the last one. -/
def bandG (Cbar : List (Int × Int)) (m : Nat) : List (Int × Int) :=
  match Cbar.getLast? with
  | some g => Cbar.drop m ++ List.replicate (min m Cbar.length) g
  | none => []

theorem bandG_length (Cbar : List (Int × Int)) (m : Nat) : (bandG Cbar m).length = Cbar.length := by
  unfold bandG
  split
  · simp only [List.length_append, List.length_drop, List.length_replicate]; omega
  · next h => simp [List.getLast?_eq_none_iff.1 h]

theorem bandG_getElem? (Cbar : List (Int × Int)) (m j : Nat) (hj : j < Cbar.length) :
    (bandG Cbar m)[j]? = Cbar[min (j + m) (Cbar.length - 1)]? := by
  unfold bandG
  rcases hlast : Cbar.getLast? with _ | g
  · simp [List.getLast?_eq_none_iff.1 hlast] at hj
  · rw [List.getElem?_append]
    simp only [List.length_drop]
    split
    · next h =>
      rw [List.getElem?_drop]
      congr 1
      omega
    · next h =>
      have hm : min (j + m) (Cbar.length - 1) = Cbar.length - 1 := by omega
      rw [hm, List.getElem?_replicate, List.getLast?_eq_getElem?] at *
      rw [hlast, if_pos (by omega)]

theorem walk_cons_iff (tp : Int) (lastInD : Bool) (cur nxt : Band) (rest : List Band) :
    walk tp lastInD cur (nxt :: rest) = true ↔
      cellsFull tp cur.b nxt.a nxt.c nxt.inD 0 cur.G cur.P cur.S nxt.G nxt.P = true ∧
        walk tp lastInD nxt rest = true := by
  simp [walk]

/-- `dpCheck C = true` from the three pieces: the length of `Ĝ_0`, the verdict at `P_0(j_s)`, and
the walk; stated for a row whose band list is literally `b0 :: rest`. -/
theorem dpCheck_of_walk (C : DPCert) {b0 : Band} {rest : List Band} (hb : C.bands = b0 :: rest)
    (hlen : decide (b0.G.length = C.J + 1) = true)
    (hp0 : (match b0.P[C.js]? with
      | some p0 => decide (C.target ≤ C.s + p0 - C.deltaHi)
      | none => false) = true)
    (hw : walk (((2 ^ C.p : Nat) : Int)) C.lastInD b0 rest = true) : dpCheck C = true := by
  unfold dpCheck
  rw [hb]
  simp only [Bool.and_eq_true]
  exact ⟨⟨hlen, hp0⟩, hw⟩

end Sausage.Small.DP
