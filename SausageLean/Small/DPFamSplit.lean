module

public import SausageLean.Small.DPRowData

@[expose] public section

/-!
# The family gate `famCheck` in pieces

At `J = 4800` one `decide +kernel` of `famCheck` exceeded 14 GB of memory within
three minutes (measured). The kernel's memory grows with the work
of one declaration, so the gate is checked in pieces, each its own declaration:
`gridPart` (the grid enclosures of a slice of the table, `gridCheck_split` chains them), `allRange`
(the band minima `bCheckAt` on a range of bands, `allRange_split` chains them), and
`famCheck_of_parts` reassembles `famCheck` from its five conjuncts.
-/

namespace Sausage.Small.DP

open Sausage.Cert Sausage.Cert.DI

/-- `gridCheck` on a slice of the tables (no end condition). -/
def gridPart (d J : Nat) : Nat → List (Int × Int) → List (Int × Int) → List (Int × Int) → Bool
  | _, [], [], [] => true
  | m, g :: gs, c :: cs, s :: ss =>
      let X := gridX 48 J m
      let SC := Fast.sinCosTab 48 X 2
      let E := clamp01 (halve (capEnclOf 48 d X SC.1 SC.2) 8)
      let Ch := halve SC.2 8
      let Sh := halve SC.1 8
      (ile g.1 E.lo && ile E.hi g.2) && (ile c.1 Ch.lo && ile Ch.hi c.2) &&
        (ile s.1 Sh.lo && ile Sh.hi s.2) && gridPart d J (m + 1) gs cs ss
  | _, _, _, _ => false

theorem gridCheck_split {d J : Nat} (w : Nat) :
    ∀ {m : Nat} {Cb cT sT : List (Int × Int)}, w ≤ Cb.length →
      gridPart d J m (Cb.take w) (cT.take w) (sT.take w) = true →
      gridCheck d J (m + w) (Cb.drop w) (cT.drop w) (sT.drop w) = true →
      gridCheck d J m Cb cT sT = true := by
  induction w with
  | zero =>
    intro m Cb cT sT _ _ h2
    simpa using h2
  | succ w ih =>
    intro m Cb cT sT hw h1 h2
    rcases Cb with _ | ⟨g, Cb⟩
    · simp at hw
    rcases cT with _ | ⟨c, cT⟩ <;> rcases sT with _ | ⟨s, sT⟩ <;>
      simp only [List.take_succ_cons, List.take_nil, gridPart] at h1
    all_goals try exact absurd h1 Bool.false_ne_true
    · simp only [Bool.and_eq_true] at h1
      obtain ⟨hhead, hrest⟩ := h1
      simp only [List.drop_succ_cons] at h2
      have h2' : gridCheck d J (m + 1 + w) (Cb.drop w) (cT.drop w) (sT.drop w) = true := by
        rw [show m + 1 + w = m + (w + 1) by omega]; exact h2
      have htail := ih (by simp at hw; omega) hrest h2'
      simp only [gridCheck, Bool.and_eq_true]
      exact ⟨hhead, htail⟩

/-- `f` holds on `[a, a + k)`. -/
def allRange (f : ℕ → Bool) (a k : ℕ) : Bool := (List.range' a k).all f

theorem allRange_split {f : ℕ → Bool} {a k k' : ℕ} (h1 : allRange f a k = true)
    (h2 : allRange f (a + k) k' = true) : allRange f a (k + k') = true := by
  unfold allRange at *
  rw [List.all_eq_true] at *
  intro i hi
  rw [List.mem_range'_1] at hi
  by_cases hik : i < a + k
  · exact h1 i (List.mem_range'_1.2 ⟨hi.1, hik⟩)
  · exact h2 i (List.mem_range'_1.2 ⟨by omega, by omega⟩)

/-- `allRange_split` with the endpoints given as literals (`hb`, `ht` by `rfl`), so a generated
chain of many ranges elaborates step by step without deep numeral unification. -/
theorem allRange_split' {f : ℕ → Bool} {a k b k' t : ℕ} (h1 : allRange f a k = true)
    (h2 : allRange f b k' = true) (hb : b = a + k) (ht : t = k + k') : allRange f a t = true := by
  subst hb ht; exact allRange_split h1 h2

theorem allIdx_of_allRange {f : ℕ → Bool} {n : ℕ} (h : allRange f 0 n = true) :
    allIdx f n = true := by
  unfold allIdx allRange at *
  rwa [List.range_eq_range']

theorem famCheck_of_parts {F : FamLit} (h1 : F.shapeCheck = true)
    (h2 : gridCheck F.d F.J 0 F.Cbar F.cosT F.sinT = true) (h3 : allIdx F.bCheckAt F.n = true)
    (h4 : F.x0Check = true) (h5 : F.ithetaCheck = true) : F.famCheck = true := by
  unfold FamLit.famCheck
  rw [h1, h2, h3, h4, h5]
  rfl

theorem rowCheck_of_parts {F : FamLit} {R : RowLit} (h1 : decide (1 ≤ R.k) = true)
    (h2 : decide (R.ML.length = F.n + 1) = true) (h3 : decide (R.aL.length = F.n + 1) = true)
    (h4 : decide (R.fL.length = F.n + 1) = true) (h5 : R.startCheck F = true)
    (h6 : allIdx (R.bandCheckAt F) (F.n + 1) = true) (h7 : R.deltaCheck F = true) :
    R.rowCheck F = true := by
  unfold RowLit.rowCheck
  rw [h1, h2, h3, h4, h5, h6, h7]
  rfl

/-! ### Smoke tests (rule 19) -/

example : allRange (fun i => decide (i < 5)) 0 5 = true :=
  allRange_split (f := fun i => decide (i < 5)) (a := 0) (k := 2) (k' := 3) (by decide) (by decide)
example : allRange (fun i => decide (i < 5)) 0 6 = false := by decide

end Sausage.Small.DP
