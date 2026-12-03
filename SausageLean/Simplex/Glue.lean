module

public import SausageLean.Simplex.Arith
public import SausageLean.Simplex.Walk

@[expose] public section

/-!
# From piece theorems to the full walk

A generated certificate proves one theorem per piece of `W` cells (`levelPiece … st_q … = some
st_{q+1}`, with the slices read by `dropChunked`). `levelWalk_append` concatenates two walks, and
`levelWalk_of_pieces` chains `Q` piece theorems into the walk over the whole level, which is what
`level_upper_sound` / `level_lower_sound` consume. `trigWalk_append` / `trigWalk_of_pieces` and
`baseWalk_append` / `baseWalk_of_pieces` do the same for the trig table and the base level.
-/

namespace Sausage.Simplex.Core

/-! ### Concatenation -/

theorem levelWalk_append (par : Par) (upper : Bool) :
    ∀ (st : St) (T1 A1 D1 : List Int) (c1 s1 : List IV) (T2 A2 D2 : List Int) (c2 s2 : List IV)
      (L : List Int) (C : List IV),
      A1.length = T1.length → D1.length = T1.length → c1.length = T1.length →
      s1.length = T1.length →
      levelWalk par upper st (T1 ++ T2) (A1 ++ A2) (D1 ++ D2) (c1 ++ c2) (s1 ++ s2) L C =
        match levelWalk par upper st T1 A1 D1 c1 s1 L C with
        | some st' => levelWalk par upper st' T2 A2 D2 c2 s2 (L.drop (st'.r - st.r))
            (C.drop (st'.r - st.r))
        | none => none := by
  intro st T1
  induction T1 generalizing st with
  | nil =>
    intro A1 D1 c1 s1 T2 A2 D2 c2 s2 L C hA hD hc hs
    rw [List.length_nil] at hA hD hc hs
    rw [List.eq_nil_of_length_eq_zero hA, List.eq_nil_of_length_eq_zero hD,
      List.eq_nil_of_length_eq_zero hc, List.eq_nil_of_length_eq_zero hs]
    simp [levelWalk]
  | cons T1h T1t ih =>
    intro A1 D1 c1 s1 T2 A2 D2 c2 s2 L C hA hD hc hs
    cases A1 with | nil => simp at hA | cons A1h A1t => ?_
    cases D1 with | nil => simp at hD | cons D1h D1t => ?_
    cases c1 with | nil => simp at hc | cons c1h c1t => ?_
    cases s1 with | nil => simp at hs | cons s1h s1t => ?_
    simp only [List.cons_append, levelWalk]
    cases D1h with
    | negSucc _ => rfl
    | ofNat δn =>
      simp only
      split
      · rename_i Lr Lrest cr Crest hL hC
        split
        · rename_i hok
          rw [ih (stNext par st A1h δn c1h s1h) A1t D1t c1t s1t T2 A2 D2 c2 s2 _ _
            (by simpa using hA) (by simpa using hD) (by simpa using hc) (by simpa using hs)]
          split
          · rename_i st' hst'
            -- in a successful walk the pointer never decreases
            have hmono : st.r + δn ≤ st'.r := by
              obtain ⟨-, -, -, -, hend, -⟩ :=
                levelWalk_spec par upper _ _ _ _ _ _ _ _ _ hst'
              rw [hend]
              cases T1t.length with
              | zero => simp [stAt, stNext]
              | succ i => simp only [stAt, stNext]; omega
            have h' : δn + (st'.r - (st.r + δn)) = st'.r - st.r := by omega
            simp only [stNext]
            rw [← h', ← List.drop_drop, ← List.drop_drop, hL, hC]
          · rfl
        · rfl
      · rfl


/-! ### Chaining the pieces -/

/-- The concatenation of the first `q` pieces of a piecewise-given list. -/
def flatPieces {α : Type} (f : ℕ → List α) : ℕ → List α
  | 0 => []
  | q + 1 => flatPieces f q ++ f q

/-- Every chunk has length `≤ W`, every chunk but the last exactly `W`. -/
def ChunkShape {α : Type} (W : ℕ) (c : List (List α)) : Prop :=
  (∀ x ∈ c, x.length ≤ W) ∧ ∀ x ∈ c.dropLast, x.length = W

/-- The slice of piece `q` of a table, as the generated theorems read it, is the `W`-block at
`q W` of the table without its first entry. -/
theorem slice_eq {α : Type} {W : ℕ} (hW : 0 < W) {c : List (List α)} (hc : ChunkShape W c) (q : ℕ) :
    (dropChunked c W (q * W + 1)).take W = ((c.flatten.drop 1).drop (q * W)).take W := by
  rw [dropChunked_eq hW c _ hc.1 hc.2, List.drop_drop, Nat.add_comm]

/-- **The walk over the whole level from its pieces.** `sts q` is the state before piece `q`
(`(sts 0).r = 0`), `a q`, `d q` its cell lists; the piece theorems chain into the full walk over
`Tc.flatten.drop 1`, `flatPieces a Q`, `flatPieces d Q`, the trig tables without their first node,
and the lookup tables. -/
theorem levelWalk_of_pieces (par : Par) (upper : Bool) {W : ℕ} (hW : 0 < W)
    {Tc Lc : List (List Int)} {Cc Sc : List (List IV)} (hTc : ChunkShape W Tc)
    (hLc : ChunkShape W Lc) (hCc : ChunkShape W Cc) (hSc : ChunkShape W Sc)
    (sts : ℕ → St) (a d : ℕ → List Int) (hr0 : (sts 0).r = 0) (Q : ℕ)
    (hpieces : ∀ q < Q, levelPiece par upper W Lc Cc (sts q)
      ((dropChunked Tc W (q * W + 1)).take W) (a q) (d q)
      ((dropChunked Cc W (q * W + 1)).take W) ((dropChunked Sc W (q * W + 1)).take W) =
        some (sts (q + 1))) :
    levelWalk par upper (sts 0) ((Tc.flatten.drop 1).take (Q * W)) (flatPieces a Q)
      (flatPieces d Q) ((Cc.flatten.drop 1).take (Q * W)) ((Sc.flatten.drop 1).take (Q * W))
      Lc.flatten Cc.flatten = some (sts Q) ∧
    (flatPieces a Q).length = ((Tc.flatten.drop 1).take (Q * W)).length ∧
    (flatPieces d Q).length = ((Tc.flatten.drop 1).take (Q * W)).length ∧
    ((Cc.flatten.drop 1).take (Q * W)).length = ((Tc.flatten.drop 1).take (Q * W)).length ∧
    ((Sc.flatten.drop 1).take (Q * W)).length = ((Tc.flatten.drop 1).take (Q * W)).length := by
  induction Q with
  | zero =>
    simp only [Nat.zero_mul, List.take_zero, flatPieces, levelWalk, List.length_nil, and_self,
      true_and]
  | succ Q ih =>
    obtain ⟨hwalk, hA, hD, hC, hS⟩ := ih (fun q hq => hpieces q (by omega))
    have hp := hpieces Q (Nat.lt_succ_self Q)
    unfold levelPiece at hp
    rw [slice_eq hW hTc, slice_eq hW hCc, slice_eq hW hSc,
      dropChunked_eq hW Lc _ hLc.1 hLc.2, dropChunked_eq hW Cc _ hCc.1 hCc.2] at hp
    have hQW : (Q + 1) * W = Q * W + W := by ring
    simp only [hQW, List.take_add, flatPieces]
    rw [levelWalk_append par upper _ _ _ _ _ _ _ _ _ _ _ _ _ hA hD hC hS, hwalk]
    simp only [hr0, Nat.sub_zero]
    -- the lengths of the new piece
    obtain ⟨hA', hD', hC', hS', -, -⟩ := levelWalk_spec par upper _ _ _ _ _ _ _ _ _ hp
    refine ⟨hp, ?_, ?_, ?_, ?_⟩
    · rw [List.length_append, List.length_append, hA, hA']
    · rw [List.length_append, List.length_append, hD, hD']
    · rw [List.length_append, List.length_append, hC, hC']
    · rw [List.length_append, List.length_append, hS, hS']


/-! ### The trig table and the base level, likewise -/

theorem trigWalk_append (p : Nat) (Ch Sh : IV) :
    ∀ (nd : Node) (c1 s1 c2 s2 : List IV), s1.length = c1.length →
      trigWalk p Ch Sh nd (c1 ++ c2) (s1 ++ s2) =
        match trigWalk p Ch Sh nd c1 s1 with
        | some nd' => trigWalk p Ch Sh nd' c2 s2
        | none => none := by
  intro nd c1
  induction c1 generalizing nd with
  | nil =>
    intro s1 c2 s2 hs
    rw [List.eq_nil_of_length_eq_zero hs]
    simp [trigWalk]
  | cons c cs ih =>
    intro s1 c2 s2 hs
    cases s1 with | nil => simp at hs | cons s ss => ?_
    simp only [List.cons_append, trigWalk]
    split
    · exact ih _ ss c2 s2 (by simpa using hs)
    · rfl

/-- The trig table's slice for piece `q`: the `W`-block at `q W` of the table without its first
node. -/
theorem trigWalk_of_pieces (p : Nat) (Ch Sh : IV) {W : ℕ} (hW : 0 < W) {Cc Sc : List (List IV)}
    (hCc : ChunkShape W Cc) (hSc : ChunkShape W Sc) (nds : ℕ → Node) (Q : ℕ)
    (hpieces : ∀ q < Q, trigWalk p Ch Sh (nds q) ((dropChunked Cc W (q * W + 1)).take W)
      ((dropChunked Sc W (q * W + 1)).take W) = some (nds (q + 1))) :
    trigWalk p Ch Sh (nds 0) ((Cc.flatten.drop 1).take (Q * W)) ((Sc.flatten.drop 1).take (Q * W)) =
      some (nds Q) ∧
    ((Sc.flatten.drop 1).take (Q * W)).length = ((Cc.flatten.drop 1).take (Q * W)).length := by
  induction Q with
  | zero => simp [trigWalk]
  | succ Q ih =>
    obtain ⟨hwalk, hlen⟩ := ih (fun q hq => hpieces q (by omega))
    have hp := hpieces Q (Nat.lt_succ_self Q)
    rw [slice_eq hW hCc, slice_eq hW hSc] at hp
    have hQW : (Q + 1) * W = Q * W + W := by ring
    simp only [hQW, List.take_add]
    rw [trigWalk_append p Ch Sh _ _ _ _ _ hlen, hwalk]
    obtain ⟨hl, -, -⟩ := trigWalk_spec p Ch Sh _ _ _ _ hp
    exact ⟨hp, by rw [List.length_append, List.length_append, hlen, hl]⟩

theorem baseWalk_append (p M n : Nat) (invPi : IV) (upper : Bool) :
    ∀ (m : Nat) (T1 : List Int) (c1 s1 : List IV) (T2 : List Int) (c2 s2 : List IV),
      c1.length = T1.length → s1.length = T1.length →
      baseWalk p M n invPi upper m (T1 ++ T2) (c1 ++ c2) (s1 ++ s2) =
        match baseWalk p M n invPi upper m T1 c1 s1 with
        | some m' => baseWalk p M n invPi upper m' T2 c2 s2
        | none => none := by
  intro m T1
  induction T1 generalizing m with
  | nil =>
    intro c1 s1 T2 c2 s2 hc hs
    rw [List.eq_nil_of_length_eq_zero hc, List.eq_nil_of_length_eq_zero hs]
    simp [baseWalk]
  | cons t ts ih =>
    intro c1 s1 T2 c2 s2 hc hs
    cases c1 with | nil => simp at hc | cons c cs => ?_
    cases s1 with | nil => simp at hs | cons s ss => ?_
    simp only [List.cons_append, baseWalk]
    split
    · exact ih _ cs ss T2 c2 s2 (by simpa using hc) (by simpa using hs)
    · rfl

/-- The base level from its pieces: node blocks `[q W, q W + W)` (the base walk reads the node
itself, so the slices start at `q W`, not `q W + 1`); piece `q` ends at `min((q+1)W, N)`, `N` the
table's length. -/
theorem baseWalk_of_pieces (p M n : Nat) (invPi : IV) (upper : Bool) {W : ℕ} (hW : 0 < W)
    {Tc : List (List Int)} {Cc Sc : List (List IV)} (hTc : ChunkShape W Tc)
    (hCc : ChunkShape W Cc) (hSc : ChunkShape W Sc) {N : ℕ} (hN : Tc.flatten.length = N) (Q : ℕ)
    (hpieces : ∀ q < Q, baseWalk p M n invPi upper (q * W) ((dropChunked Tc W (q * W)).take W)
      ((dropChunked Cc W (q * W)).take W) ((dropChunked Sc W (q * W)).take W) =
        some (min ((q + 1) * W) N)) :
    baseWalk p M n invPi upper 0 (Tc.flatten.take (Q * W)) (Cc.flatten.take (Q * W))
      (Sc.flatten.take (Q * W)) = some (min (Q * W) N) ∧
    (Cc.flatten.take (Q * W)).length = (Tc.flatten.take (Q * W)).length ∧
    (Sc.flatten.take (Q * W)).length = (Tc.flatten.take (Q * W)).length := by
  subst hN
  induction Q with
  | zero => simp [baseWalk]
  | succ Q ih =>
    obtain ⟨hwalk, hc, hs⟩ := ih (fun q hq => hpieces q (by omega))
    have hp := hpieces Q (Nat.lt_succ_self Q)
    rw [dropChunked_eq hW Tc _ hTc.1 hTc.2, dropChunked_eq hW Cc _ hCc.1 hCc.2,
      dropChunked_eq hW Sc _ hSc.1 hSc.2] at hp
    have hQW : (Q + 1) * W = Q * W + W := by ring
    simp only [hQW, List.take_add]
    rw [baseWalk_append p M n invPi upper _ _ _ _ _ _ _ hc hs, hwalk]
    obtain ⟨hc', hs', hend, -⟩ := baseWalk_spec p M n invPi upper _ _ _ _ _ hp
    -- the start of piece `Q` is `Q W` (the pieces cover the table: `Q W < N` or the slice is empty)
    by_cases hQN : Q * W ≤ Tc.flatten.length
    · rw [hQW] at hp
      rw [Nat.min_eq_left hQN]
      exact ⟨hp, by rw [List.length_append, List.length_append, hc, hc'],
        by rw [List.length_append, List.length_append, hs, hs']⟩
    · push_neg at hQN
      -- the slice at `Q W` is empty: both walks are the identity on the index
      have hempty : (Tc.flatten.drop (Q * W)).take W = [] := by
        rw [List.drop_eq_nil_of_le hQN.le]; exact List.take_nil
      have hemptyC : (Cc.flatten.drop (Q * W)).take W = [] := by
        have : (Cc.flatten.drop (Q * W)).length = 0 := by
          have h1 := hc
          rw [List.length_take, List.length_take] at h1
          rw [List.length_drop]
          have h2 : Tc.flatten.length ≤ Q * W := hQN.le
          have h3 : Cc.flatten.length ≤ Q * W := by
            by_contra hcon
            push_neg at hcon
            rw [Nat.min_eq_left hcon.le, Nat.min_eq_right h2] at h1
            omega
          omega
        rw [List.length_eq_zero_iff] at this
        rw [this]; exact List.take_nil
      have hemptyS : (Sc.flatten.drop (Q * W)).take W = [] := by
        have : (Sc.flatten.drop (Q * W)).length = 0 := by
          have h1 := hs
          rw [List.length_take, List.length_take] at h1
          rw [List.length_drop]
          have h2 : Tc.flatten.length ≤ Q * W := hQN.le
          have h3 : Sc.flatten.length ≤ Q * W := by
            by_contra hcon
            push_neg at hcon
            rw [Nat.min_eq_left hcon.le, Nat.min_eq_right h2] at h1
            omega
          omega
        rw [List.length_eq_zero_iff] at this
        rw [this]; exact List.take_nil
      rw [hempty, hemptyC, hemptyS]
      rw [Nat.min_eq_right hQN.le, Nat.min_eq_right (by omega)]
      refine ⟨by simp [baseWalk], ?_, ?_⟩
      · simp only [List.length_append, hc, List.length_nil]
      · simp only [List.length_append, hs, List.length_nil]

theorem baseWalkOne_append (p : Nat) (upper : Bool) :
    ∀ (m : Nat) (T1 T2 : List Int),
      baseWalkOne p upper m (T1 ++ T2) =
        match baseWalkOne p upper m T1 with
        | some m' => baseWalkOne p upper m' T2
        | none => none := by
  intro m T1
  induction T1 generalizing m with
  | nil => intro T2; simp [baseWalkOne]
  | cons t ts ih =>
    intro T2
    simp only [List.cons_append, baseWalkOne]
    split
    · exact ih _ T2
    · rfl

theorem baseWalkOne_of_pieces (p : Nat) (upper : Bool) {W : ℕ} (hW : 0 < W)
    {Tc : List (List Int)} (hTc : ChunkShape W Tc) {N : ℕ} (hN : Tc.flatten.length = N) (Q : ℕ)
    (hpieces : ∀ q < Q, baseWalkOne p upper (q * W) ((dropChunked Tc W (q * W)).take W) =
      some (min ((q + 1) * W) N)) :
    baseWalkOne p upper 0 (Tc.flatten.take (Q * W)) = some (min (Q * W) N) := by
  subst hN
  induction Q with
  | zero => simp [baseWalkOne]
  | succ Q ih =>
    have hwalk := ih (fun q hq => hpieces q (by omega))
    have hp := hpieces Q (Nat.lt_succ_self Q)
    rw [dropChunked_eq hW Tc _ hTc.1 hTc.2] at hp
    have hQW : (Q + 1) * W = Q * W + W := by ring
    simp only [hQW, List.take_add]
    rw [baseWalkOne_append, hwalk]
    by_cases hQN : Q * W ≤ Tc.flatten.length
    · rw [hQW] at hp
      rw [Nat.min_eq_left hQN]
      exact hp
    · push_neg at hQN
      have hempty : (Tc.flatten.drop (Q * W)).take W = [] := by
        rw [List.drop_eq_nil_of_le hQN.le]; exact List.take_nil
      rw [hempty, Nat.min_eq_right hQN.le, Nat.min_eq_right (by omega)]
      simp [baseWalkOne]

end Sausage.Simplex.Core
