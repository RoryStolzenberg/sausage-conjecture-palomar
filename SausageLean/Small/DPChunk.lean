module

public import SausageLean.Small.DPRowCheck

@[expose] public section

/-!
# Splitting one band's cell walk into pieces (Mathlib-free)

A band of `J + 1` cells is checked by one `cellsFull`/`cellsEnd` declaration in the generated rows
(`Small/DPRowCheck.lean`). Past ≈ 1 000 cells per declaration the cost grows superlinearly,
so a `J = 4800` band (4 801 cells) is checked in pieces:
`cellsPart` is `cellsFull` on a piece, with the (S2) comparison of the piece's last cell made
against `next`, the first `S` value of the following piece. `cellsFull_split` chains a piece and
the rest back into `cellsFull`; `cellsEnd_split` does the same for the last band. The pieces are
`List.take w` / `List.drop w` of the band's lists, so a generated band theorem is
`cellsFull_split w h₀ (cellsFull_split w h₁ (… h_last))` with each `hᵢ` its own `decide +kernel`
declaration, and nothing is re-evaluated by the assembly.
-/

namespace Sausage.Small.DP

/-- `cellsFull` on a piece of a band: identical cell checks, except that the last cell's (S2)
check is against `next` (`none` = no next cell, as at the band's end). -/
def cellsPart (tp b : Int) (a c : Nat) (inD : Bool) (next : Option Int) :
    Nat → List (Int × Int) → List Int → List Int → List (Int × Int) → List Int → Bool
  | j, g :: gs, pj :: ps, sj :: ss, g' :: gs', p' :: ps' =>
      (!inD || decide (pj * tp ≤ b * tp - mulHi b g)) &&
      (!(decide (a ≤ j) && decide (j ≤ c)) || decide (sj * tp ≤ mulLo b g' + p' * tp)) &&
      nextOK (ss ++ next.toList) sj &&
      decide (pj * tp ≤ sj * tp - mulHi b g) &&
      cellsPart tp b a c inD next (j + 1) gs ps ss gs' ps'
  | _, [], [], [], [], [] => true
  | _, _, _, _, _, _ => false

theorem nextOK_congr {l₁ l₂ : List Int} (h : l₁.head? = l₂.head?) (sj : Int) :
    nextOK l₁ sj = nextOK l₂ sj := by
  cases l₁ <;> cases l₂ <;> simp_all [nextOK]

theorem head?_take_append_drop (w : Nat) (l : List Int) :
    (l.take w ++ (l.drop w).head?.toList).head? = l.head? := by
  cases w <;> cases l <;> simp

/-- **Splitting a band's walk**: the piece `[j₀, j₀ + w)` and the rest give the whole. -/
theorem cellsFull_split {tp b : Int} {a c : Nat} {inD : Bool} (w : Nat) :
    ∀ {j₀ : Nat} {gs : List (Int × Int)} {ps ss : List Int} {gs' : List (Int × Int)}
      {ps' : List Int},
      cellsPart tp b a c inD (ss.drop w).head? j₀ (gs.take w) (ps.take w) (ss.take w)
        (gs'.take w) (ps'.take w) = true →
      cellsFull tp b a c inD (j₀ + w) (gs.drop w) (ps.drop w) (ss.drop w) (gs'.drop w)
        (ps'.drop w) = true →
      cellsFull tp b a c inD j₀ gs ps ss gs' ps' = true := by
  induction w with
  | zero =>
    intro j₀ gs ps ss gs' ps' _ h2
    simpa using h2
  | succ w ih =>
    intro j₀ gs ps ss gs' ps' h1 h2
    rcases gs with _ | ⟨g, gs⟩ <;> rcases ps with _ | ⟨pj, ps⟩ <;> rcases ss with _ | ⟨sj, ss⟩ <;>
      rcases gs' with _ | ⟨g', gs'⟩ <;> rcases ps' with _ | ⟨p', ps'⟩ <;>
      simp only [List.take_succ_cons, List.take_nil, cellsPart] at h1
    all_goals try exact absurd h1 Bool.false_ne_true
    · simp [cellsFull]
    · simp only [Bool.and_eq_true] at h1
      obtain ⟨⟨⟨⟨hE, hS1⟩, hS2⟩, hB⟩, hrest⟩ := h1
      simp only [List.drop_succ_cons] at h2 hrest
      have h2' : cellsFull tp b a c inD (j₀ + 1 + w) (gs.drop w) (ps.drop w) (ss.drop w)
          (gs'.drop w) (ps'.drop w) = true := by
        rw [show j₀ + 1 + w = j₀ + (w + 1) by omega]; exact h2
      have htail := ih hrest h2'
      have hS2' : nextOK ss sj = true := by
        rw [← nextOK_congr (head?_take_append_drop w ss) sj]; exact hS2
      simp only [cellsFull, Bool.and_eq_true]
      exact ⟨⟨⟨⟨hE, hS1⟩, hS2'⟩, hB⟩, htail⟩

/-- **Splitting the last band's walk** (`cellsEnd`, the (E) checks only). -/
theorem cellsEnd_split {tp b : Int} {inD : Bool} (w : Nat) :
    ∀ {gs : List (Int × Int)} {ps : List Int},
      cellsEnd tp b inD (gs.take w) (ps.take w) = true →
      cellsEnd tp b inD (gs.drop w) (ps.drop w) = true →
      cellsEnd tp b inD gs ps = true := by
  induction w with
  | zero =>
    intro gs ps _ h2
    simpa using h2
  | succ w ih =>
    intro gs ps h1 h2
    rcases gs with _ | ⟨g, gs⟩ <;> rcases ps with _ | ⟨pj, ps⟩ <;>
      simp only [List.take_succ_cons, List.take_nil, cellsEnd] at h1
    all_goals try exact absurd h1 Bool.false_ne_true
    · simp [cellsEnd]
    · simp only [Bool.and_eq_true] at h1
      simp only [List.drop_succ_cons] at h2
      simp only [cellsEnd, Bool.and_eq_true]
      exact ⟨h1.1, ih h1.2 h2⟩

/-! ### Tests: a 2-band test row split at every point -/

example : cellsFull 1 2 0 0 true 0 [(0, 0), (1, 1)] [1, 0] [1, 2] [(0, 0), (1, 1)] [1, 0] = true :=
  cellsFull_split 1 (by decide) (by decide)

/-- A raised `P_0(0)` (fails (B) in the first piece) is caught by the piece. -/
example : cellsPart 1 2 0 0 true ([1, 2].drop 1).head? 0 ([(0, 0), (1, 1)].take 1) ([2, 0].take 1)
    ([1, 2].take 1) ([(0, 0), (1, 1)].take 1) ([1, 0].take 1) = false := by decide

/-- A decreasing `S` across the split point (S2 between the pieces) is caught by `next`. -/
example : cellsPart 1 2 0 0 false ([3, 2].drop 1).head? 0 ([(0, 0), (1, 1)].take 1) ([0, 0].take 1)
    ([3, 2].take 1) ([(0, 0), (1, 1)].take 1) ([0, 0].take 1) = false := by decide

example : cellsEnd 1 1 true [(0, 0), (1, 1)] [1, 0] = true :=
  cellsEnd_split 1 (by decide) (by decide)

end Sausage.Small.DP
