module

public import SausageLean.Simplex.Core

@[expose] public section

/-!
# What a successful walk says about its cells

The checker's walks (`Simplex/Core.lean`) return `some` final state only when every cell passed.
This file extracts the per-cell facts: `trigWalk_spec`, `levelWalk_spec`, `baseWalk_spec`,
`baseWalkOne_spec`, `floorWalk_spec`. The positions are read with `getD`; every statement is
guarded by `i < length`, so the defaults are never the value of anything (they only make the
indexing total).
-/

namespace Sausage.Simplex.Core

/-! ### The trig table -/

/-- The node at position `i` of a trig walk started at `nd` over the node lists `cs`, `ss`:
position `0` is the start node, position `i + 1` is the `i`-th shipped node. -/
def nodeAt (nd : Node) (cs ss : List IV) : Nat → Node
  | 0 => nd
  | i + 1 => ⟨nd.m + i + 1, cs.getD i (0, 0), ss.getD i (0, 0)⟩

theorem nodeAt_succ_cons (nd : Node) (c s : IV) (cs ss : List IV) (i : Nat) :
    nodeAt nd (c :: cs) (s :: ss) (i + 1) = nodeAt ⟨nd.m + 1, c, s⟩ cs ss i := by
  cases i with
  | zero => rfl
  | succ j =>
    simp only [nodeAt, List.getD_cons_succ]
    congr 1
    omega

theorem trigWalk_spec (p : Nat) (Ch Sh : IV) :
    ∀ (nd : Node) (cs ss : List IV) (nd' : Node), trigWalk p Ch Sh nd cs ss = some nd' →
      cs.length = ss.length ∧ nd' = nodeAt nd cs ss cs.length ∧
        ∀ i, i < cs.length →
          trigStep p Ch Sh (nodeAt nd cs ss i) (cs.getD i (0, 0)) (ss.getD i (0, 0)) = true := by
  intro nd cs
  induction cs generalizing nd with
  | nil =>
    intro ss nd' h
    cases ss with
    | nil =>
      simp only [trigWalk, Option.some.injEq] at h
      exact ⟨rfl, h.symm, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    | cons s ss => simp [trigWalk] at h
  | cons c cs ih =>
    intro ss nd' h
    cases ss with
    | nil => simp [trigWalk] at h
    | cons s ss =>
      simp only [trigWalk] at h
      split at h
      · rename_i hstep
        obtain ⟨hlen, hend, hcells⟩ := ih ⟨nd.m + 1, c, s⟩ ss nd' h
        refine ⟨by simp [hlen], ?_, ?_⟩
        · rw [hend, List.length_cons, nodeAt_succ_cons]
        · intro i hi
          cases i with
          | zero => simpa [nodeAt] using hstep
          | succ j =>
            rw [nodeAt_succ_cons, List.getD_cons_succ, List.getD_cons_succ]
            exact hcells j (by simpa using hi)
      · exact absurd h (by simp)

/-! ### A level -/

/-- The sum of a list of non-negative integers, as a natural number. -/
def sumToNat (l : List Int) : Nat := (l.map Int.toNat).sum

theorem sumToNat_nil : sumToNat [] = 0 := rfl
theorem sumToNat_cons (a : Int) (l : List Int) : sumToNat (a :: l) = a.toNat + sumToNat l := by
  simp [sumToNat]

/-- The state before cell `i` of a level walk started at `st` over the cells `A`, `D` and the
nodes `cs`, `ss`. -/
def stAt (par : Par) (st : St) (A D : List Int) (cs ss : List IV) : Nat → St
  | 0 => st
  | i + 1 =>
    ⟨⟨st.nd.m + i + 1, cs.getD i (0, 0), ss.getD i (0, 0)⟩,
      capN par.p par.M par.n (st.nd.m + i + 1) par.invPi (cs.getD i (0, 0)) (ss.getD i (0, 0)),
      A.getD i 0, st.r + sumToNat (D.take (i + 1))⟩

theorem stAt_succ_cons (par : Par) (st : St) (A1 : Int) (δn : Nat) (c s : IV)
    (A D : List Int) (cs ss : List IV) (i : Nat) :
    stAt par st (A1 :: A) ((δn : Int) :: D) (c :: cs) (s :: ss) (i + 1) =
      stAt par (stNext par st A1 δn c s) A D cs ss i := by
  cases i with
  | zero => simp [stAt, stNext, sumToNat]
  | succ j =>
    simp only [stAt, stNext, List.getD_cons_succ, List.take_succ_cons, sumToNat_cons,
      Int.toNat_natCast]
    have e1 : st.nd.m + (j + 1) + 1 = st.nd.m + 1 + j + 1 := by omega
    have e2 : st.r + (δn + sumToNat (List.take (j + 1) D)) =
        st.r + δn + sumToNat (List.take (j + 1) D) := by omega
    rw [e1, e2]

theorem levelWalk_spec (par : Par) (upper : Bool) :
    ∀ (st : St) (T A D : List Int) (cs ss : List IV) (L : List Int) (C : List IV) (st' : St),
      levelWalk par upper st T A D cs ss L C = some st' →
      A.length = T.length ∧ D.length = T.length ∧ cs.length = T.length ∧ ss.length = T.length ∧
        st' = stAt par st A D cs ss T.length ∧
        ∀ i, i < T.length → 0 ≤ D.getD i 0 ∧
          ∃ Lr cr, (L.drop (sumToNat (D.take (i + 1)))).head? = some Lr ∧
            (C.drop (sumToNat (D.take (i + 1)))).head? = some cr ∧
            cellOK par upper (stAt par st A D cs ss i) (T.getD i 0) (A.getD i 0)
              (cs.getD i (0, 0)) (ss.getD i (0, 0)) Lr cr = true := by
  intro st T
  induction T generalizing st with
  | nil =>
    intro A D cs ss L C st' h
    cases A <;> cases D <;> cases cs <;> cases ss <;> simp [levelWalk] at h
    exact ⟨rfl, rfl, rfl, rfl, by simp [stAt, h], fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | cons T1 Ts ih =>
    intro A D cs ss L C st' h
    cases A with | nil => simp [levelWalk] at h | cons A1 As => ?_
    cases D with | nil => simp [levelWalk] at h | cons δ Ds => ?_
    cases cs with | nil => simp [levelWalk] at h | cons c1 cs => ?_
    cases ss with | nil => simp [levelWalk] at h | cons s1 ss => ?_
    simp only [levelWalk] at h
    cases δ with
    | negSucc _ => simp at h
    | ofNat δn =>
      simp only at h
      split at h
      · rename_i Lr Lrest cr Crest hL hC
        split at h
        · rename_i hok
          obtain ⟨hA, hD, hc, hs, hend, hcells⟩ := ih _ As Ds cs ss _ _ st' h
          refine ⟨by simp [hA], by simp [hD], by simp [hc], by simp [hs], ?_, ?_⟩
          · rw [hend, List.length_cons, Int.ofNat_eq_natCast, stAt_succ_cons]
          · intro i hi
            cases i with
            | zero =>
              refine ⟨by simp, Lr, cr, ?_, ?_, ?_⟩
              · simp only [List.take_succ_cons, List.take_zero, sumToNat_cons, sumToNat_nil,
                  Int.toNat_natCast, Nat.add_zero, Int.ofNat_eq_natCast]
                rw [hL]; rfl
              · simp only [List.take_succ_cons, List.take_zero, sumToNat_cons, sumToNat_nil,
                  Int.toNat_natCast, Nat.add_zero, Int.ofNat_eq_natCast]
                rw [hC]; rfl
              · simpa [stAt] using hok
            | succ j =>
              obtain ⟨hD0, Lr', cr', hL', hC', hcell⟩ := hcells j (by simpa using hi)
              refine ⟨by simpa using hD0, Lr', cr', ?_, ?_, ?_⟩
              · rw [List.take_succ_cons, sumToNat_cons, Int.ofNat_eq_natCast, Int.toNat_natCast,
                  ← List.drop_drop]
                exact hL'
              · rw [List.take_succ_cons, sumToNat_cons, Int.ofNat_eq_natCast, Int.toNat_natCast,
                  ← List.drop_drop]
                exact hC'
              · rw [Int.ofNat_eq_natCast, stAt_succ_cons]
                simpa using hcell
        · exact absurd h (by simp)
      · exact absurd h (by simp)

/-! ### The base levels -/

theorem baseWalk_spec (p M n : Nat) (invPi : IV) (upper : Bool) :
    ∀ (m : Nat) (T : List Int) (cs ss : List IV) (m' : Nat),
      baseWalk p M n invPi upper m T cs ss = some m' →
      cs.length = T.length ∧ ss.length = T.length ∧ m' = m + T.length ∧
        ∀ i, i < T.length →
          baseOK p M n invPi upper (m + i) (T.getD i 0) (cs.getD i (0, 0)) (ss.getD i (0, 0)) = true := by
  intro m T
  induction T generalizing m with
  | nil =>
    intro cs ss m' h
    cases cs <;> cases ss <;> simp [baseWalk] at h
    exact ⟨rfl, rfl, by rw [List.length_nil, Nat.add_zero]; exact h.symm,
      fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | cons Tm Ts ih =>
    intro cs ss m' h
    cases cs with | nil => simp [baseWalk] at h | cons c cs => ?_
    cases ss with | nil => simp [baseWalk] at h | cons s ss => ?_
    simp only [baseWalk] at h
    split at h
    · rename_i hok
      obtain ⟨hc, hs, hm, hcells⟩ := ih (m + 1) cs ss m' h
      refine ⟨by simp [hc], by simp [hs], by rw [hm, List.length_cons]; omega, ?_⟩
      intro i hi
      cases i with
      | zero => simpa using hok
      | succ j =>
        simp only [List.getD_cons_succ]
        rw [show m + (j + 1) = m + 1 + j by omega]
        exact hcells j (by simpa using hi)
    · exact absurd h (by simp)

theorem baseWalkOne_spec (p : Nat) (upper : Bool) :
    ∀ (m : Nat) (T : List Int) (m' : Nat), baseWalkOne p upper m T = some m' →
      m' = m + T.length ∧ ∀ i, i < T.length → baseOneOK p upper (m + i) (T.getD i 0) = true := by
  intro m T
  induction T generalizing m with
  | nil =>
    intro m' h
    simp only [baseWalkOne, Option.some.injEq] at h
    exact ⟨by simp [h], fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | cons Tm Ts ih =>
    intro m' h
    simp only [baseWalkOne] at h
    split at h
    · rename_i hok
      obtain ⟨hm, hcells⟩ := ih (m + 1) m' h
      refine ⟨by rw [hm, List.length_cons]; omega, ?_⟩
      intro i hi
      cases i with
      | zero => simpa using hok
      | succ j =>
        simp only [List.getD_cons_succ]
        rw [show m + (j + 1) = m + 1 + j by omega]
        exact hcells j (by simpa using hi)
    · exact absurd h (by simp)

/-! ### The floors -/

theorem floorWalk_spec (p PP M J W : Nat) (T0 : List (List Int)) :
    ∀ (ms : List Nat) (fs : List Int), floorWalk p PP M J W T0 ms fs = true →
      fs.length = ms.length ∧ ∀ i, i < ms.length →
        ∃ tq, (dropChunked T0 W (ms.getD i 0 * M / J)).head? = some tq ∧
          ile (fs.getD i 0 * twoPow (p - PP)) (isub (twoPow p) tq) = true := by
  intro ms
  induction ms with
  | nil =>
    intro fs h
    cases fs with
    | nil => exact ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    | cons f fs => simp [floorWalk] at h
  | cons mi ms ih =>
    intro fs h
    cases fs with
    | nil => simp [floorWalk] at h
    | cons f fs =>
      simp only [floorWalk, Bool.and_eq_true] at h
      obtain ⟨hhead, hrest⟩ := h
      obtain ⟨hlen, hcells⟩ := ih fs hrest
      refine ⟨by simp [hlen], ?_⟩
      intro i hi
      cases i with
      | zero =>
        simp only [List.getD_cons_zero]
        split at hhead
        · rename_i tq rest htq
          exact ⟨tq, by rw [htq]; rfl, hhead⟩
        · exact absurd hhead (by simp)
      | succ j =>
        simp only [List.getD_cons_succ]
        exact hcells j (by simpa using hi)

end Sausage.Simplex.Core
