module

public import SausageLean.Small.DPChunk

@[expose] public section

/-!
# `DPCertBar`: definitions, assembly and tests (Mathlib-free)

The certificate format over one grid table + per-band offsets; its soundness theorem
`dpCheckBar_sound` is in the full formalization (it imports Mathlib through `Small/DPSound.lean`).
Generated rows import this module only, so they do not load Mathlib.
-/

namespace Sausage.Small.DP

/-- One band of a `DPCertBar`: `b_i`, the grid offset `m_i` of its node (`x_i = m_i h`), the
potential `P_i`, the suffix minima `S_i` (not read for the last band), and `a_i`, `c_i`,
`[i ∈ 𝒟]`. -/
structure BandBar where
  b : Int
  m : Nat
  P : List Int
  S : List Int
  a : Nat
  c : Nat
  inD : Bool
  deriving Repr

/-- The band with its enclosure row expanded from the grid table. -/
def BandBar.toBand (Cbar : List (Int × Int)) (B : BandBar) : Band :=
  ⟨B.b, bandG Cbar B.m, B.P, B.S, B.a, B.c, B.inD⟩

/-- A row certificate over one grid table `Cbar` (`J + 1` enclosures, `C̄[m] ∋ C̃(m h)` at scale
`2^p`) and per-band offsets. The other fields are `DPCert`'s. -/
structure DPCertBar where
  p : Nat
  J : Nat
  js : Nat
  s : Int
  deltaHi : Int
  target : Int
  Cbar : List (Int × Int)
  bands : List BandBar
  lastInD : Bool
  deriving Repr

/-- The expanded `DPCert`. -/
def DPCertBar.toCert (C : DPCertBar) : DPCert :=
  ⟨C.p, C.J, C.js, C.s, C.deltaHi, C.target, C.bands.map (BandBar.toBand C.Cbar), C.lastInD⟩

/-- **The row check**: the table has `J + 1` entries, and the expanded certificate passes
`dpCheck`. -/
def dpCheckBar (C : DPCertBar) : Bool :=
  decide (C.Cbar.length = C.J + 1) && dpCheck C.toCert

/-- `dpCheckBar C = true` from the per-band walk, for a generated row whose band list is literally
`b0 :: rest` (the band theorems state `cellsFull … (bandG Cbar m_i) … (bandG Cbar m_{i+1}) …` and
are chained by `walk_cons_iff`, exactly as for `DPCert`). -/
theorem dpCheckBar_of_walk (C : DPCertBar) {b0 : BandBar} {rest : List BandBar}
    (hb : C.bands = b0 :: rest) (hlen : decide (C.Cbar.length = C.J + 1) = true)
    (hp0 : (match b0.P[C.js]? with
      | some p0 => decide (C.target ≤ C.s + p0 - C.deltaHi)
      | none => false) = true)
    (hw : walk (((2 ^ C.p : Nat) : Int)) C.lastInD (b0.toBand C.Cbar)
      (rest.map (BandBar.toBand C.Cbar)) = true) : dpCheckBar C = true := by
  unfold dpCheckBar
  rw [hlen, Bool.true_and]
  have hlen' : C.Cbar.length = C.J + 1 := of_decide_eq_true hlen
  apply dpCheck_of_walk C.toCert (b0 := b0.toBand C.Cbar) (rest := rest.map (BandBar.toBand C.Cbar))
    (by simp [DPCertBar.toCert, hb]) ?_ hp0 hw
  simp [BandBar.toBand, bandG_length, hlen', DPCertBar.toCert]

/-! ### Tests: a two-band test row in this format, passing at its true
value and failing above it; a table of the wrong length fails; and an offset is read — moving band
`1`'s node one grid step up (`m_1 = 1`, so `Ĝ_1 = (1, 1)`) breaks (E) for the shipped `P_1`. -/

/-- A two-band test row (`V_0(0) = 1`) with `C̄ = ((0, 0), (1, 1))` and `m_0 = m_1 = 0`. -/
def tinyBar (target p00 : Int) (m1 : Nat) (Cbar : List (Int × Int)) : DPCertBar where
  p := 0
  J := 1
  js := 0
  s := 0
  deltaHi := 0
  target := target
  Cbar := Cbar
  bands := [
    { b := 2, m := 0, P := [p00, 0], S := [1, 2], a := 0, c := 0, inD := true },
    { b := 1, m := m1, P := [1, 0], S := [], a := 0, c := 1, inD := true }]
  lastInD := true

example : dpCheckBar (tinyBar 1 1 0 [(0, 0), (1, 1)]) = true := by decide
example : dpCheckBar (tinyBar 2 1 0 [(0, 0), (1, 1)]) = false := by decide
example : dpCheckBar (tinyBar 2 2 0 [(0, 0), (1, 1)]) = false := by decide
example : dpCheckBar (tinyBar 1 1 0 [(0, 0), (1, 1), (1, 1)]) = false := by
  decide
example : dpCheckBar (tinyBar 1 1 1 [(0, 0), (1, 1)]) = false := by decide

/-! The literal TEMPLATE of a generated row, on the
row above: per-band `cellsFull`/`cellsEnd` theorems, `walk_ok`, `dpCheck_ok` — so the template a
generator copies is known to elaborate. -/
namespace TemplateTest

def Cbar : List (Int × Int) := [(0, 0), (1, 1)]
def P0 : List Int := [1, 0]
def S0 : List Int := [1, 2]
def P1 : List Int := [1, 0]
def B0 : BandBar := ⟨2, 0, P0, S0, 0, 0, true⟩
def B1 : BandBar := ⟨1, 0, P1, [], 0, 1, true⟩
def cert : DPCertBar := ⟨0, 1, 0, 0, 0, 1, Cbar, [B0, B1], true⟩
def tp : Int := ((2 ^ 0 : Nat) : Int)

theorem w0 : cellsFull tp B0.b B1.a B1.c B1.inD 0
    (bandG Cbar B0.m) B0.P B0.S (bandG Cbar B1.m) B1.P = true := by decide +kernel
theorem wEnd : cellsEnd tp B1.b true (bandG Cbar B1.m) B1.P = true := by decide +kernel
theorem walk_ok : walk tp true (B0.toBand Cbar) [B1.toBand Cbar] = true := by
  refine (walk_cons_iff ..).2 ⟨w0, ?_⟩
  exact wEnd
theorem dpCheck_ok : dpCheckBar cert = true :=
  dpCheckBar_of_walk cert rfl (by decide +kernel) (by decide +kernel) walk_ok

end TemplateTest

end Sausage.Small.DP
