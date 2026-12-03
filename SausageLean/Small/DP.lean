module

@[expose] public section

/-!
# The DP-row certificate checker: definitions (Mathlib-free)

The discrete programme of the paper (stated in Lean as
`DPData` / `DPData.Valid` in `Small/DischargeCore.lean`) is a shortest monotone path on the grid
`(i, j)`, `0 ≤ i < n`, `0 ≤ j ≤ J`, whose value `𝒵 = s + min cost` is what DP soundness turns into
`∫ φ(α_E) dω ≥ 𝒵 − Δ`. A kernel check cannot afford to recompute a long backward recursion
(a sequential fold is superlinear in `decide +kernel`), so
a row ships the recursion's potential instead — the value row `P_i(j)` (any lower bound for
`V_i(j)`) and a suffix-minimum row `S_i(j)` (any lower bound for
`min_{j' ≥ j, a_{i+1} ≤ j' ≤ c_{i+1}} (b_i Ĝ_{i+1}(j') + P_{i+1}(j'))`) — and the checker verifies
the Bellman inequalities cell by cell, independently (about 0.3–0.5 ms per cell in the
kernel):

* (E)  `P_i(j) ≤ b_i (1 − Ĝ_i(j))` where `i + 1 ∈ 𝒟` (a path may END at `i`);
* (S1) `S_i(j) ≤ b_i Ĝ_{i+1}(j) + P_{i+1}(j)` where `a_{i+1} ≤ j ≤ c_{i+1}`;
* (S2) `S_i(j) ≤ S_i(j+1)`;
* (B)  `P_i(j) ≤ S_i(j) − b_i Ĝ_i(j)` (a path may step from `(i, j)` to some `(i+1, j')`, `j' ≥ j`).

(S1), (S2), (B) are checked for `i ≤ n − 2` (no path steps out of band `n − 1`); (E) for every
`i ≤ n − 1`. Then every path has cost `≥ P_0(j_s)` (`Small/DPSound.lean`, `cost_ge_potential`), and
the row's verdict is `target ≤ s + P_0(j_s) − Δ`.

**Numbers.** Every literal is an `Int` at the scale `2^p`: `b_i`, `s`, `Δ` (an upper bound), the
target, `P_i(j)`, `S_i(j)`, and the table `Ĝ_i(j)` as an enclosure `(lo, hi)` with
`Ĝ_i(j) ∈ [lo, hi]/2^p`. The paper's `C̃` is taken to be `C_d` itself (`ε = 0`); the rounding
sits in the enclosure, and the sign of `b_i` picks the end of `[lo, hi]` that makes each
inequality the harder one (`mulLo`/`mulHi`). Products are compared at scale `2^{2p}`, so no
division is performed anywhere: the check is exact integer arithmetic.

**Missing data fails the check**: every list access is by lockstep pattern matching,
lists of unequal length fail, a missing `P_0(j_s)` fails, an empty row fails. No `getD`, no
default value stands for "not computed".

**What the checker does not know** (the semantic side, `Small/DPSound.lean`): that `b_i/2^p` is
below `φ` on the band, that `s/2^p ≤ k ∫_0^{γ/2} φ dC_d`, that the enclosures contain
`C_d(min{U_j + x_i, π})`, that `a_i`, `c_i`, `𝒟` are at least as permissive as the paper's
(D4)–(D6), and that `Δ/2^p` bounds the paper's `Δ` — those are hypotheses of the bridge theorem,
discharged per row by the generator's analytic side.
-/

namespace Sausage.Small.DP

/-- One band `i` of a row: `b_i`, the enclosures `Ĝ_i(j)` for `j = 0, …, J`, the potential
`P_i(j)`, the suffix minima `S_i(j)`, and `a_i`, `c_i`, `[i ∈ 𝒟]`. For the last band `i = n − 1`
the field `S` is not read (no path steps out of it). -/
structure Band where
  b : Int
  G : List (Int × Int)
  P : List Int
  S : List Int
  a : Nat
  c : Nat
  inD : Bool
  deriving Repr

/-- A row certificate: the scale `p`, the grid size `J` (so every list has length `J + 1`), the
start `j_s`, `s`, an upper bound `Δ` and the target (all at scale `2^p`), the bands `0, …, n − 1`,
and `[n ∈ 𝒟]` (`Ĝ_n`, `a_n`, `c_n` are never read by a path, so band `n` is just this bit). -/
structure DPCert where
  p : Nat
  J : Nat
  js : Nat
  s : Int
  deltaHi : Int
  target : Int
  bands : List Band
  lastInD : Bool
  deriving Repr

/-- A lower bound for `b · Ĝ` at scale `2^{2p}` when `Ĝ ∈ [g.1, g.2]/2^p`: the end of the
enclosure that `b`'s sign makes the smaller. -/
def mulLo (b : Int) (g : Int × Int) : Int := if 0 ≤ b then b * g.1 else b * g.2

/-- An upper bound for `b · Ĝ` at scale `2^{2p}`. -/
def mulHi (b : Int) (g : Int × Int) : Int := if 0 ≤ b then b * g.2 else b * g.1

/-- (S2) against the next cell, if there is one. -/
def nextOK : List Int → Int → Bool
  | s' :: _, sj => decide (sj ≤ s')
  | [], _ => true

/-- The cells `j = j₀, j₀ + 1, …` of a band `i ≤ n − 2`, walked in lockstep over
`Ĝ_i, P_i, S_i, Ĝ_{i+1}, P_{i+1}` (`b = b_i`; `a, c, inD` are those of band `i + 1`):
(E) if `inD`, (S1) if `a ≤ j ≤ c`, (S2) if there is a next cell, (B) always. Lists of unequal
length fail. -/
def cellsFull (tp b : Int) (a c : Nat) (inD : Bool) :
    Nat → List (Int × Int) → List Int → List Int → List (Int × Int) → List Int → Bool
  | j, g :: gs, pj :: ps, sj :: ss, g' :: gs', p' :: ps' =>
      (!inD || decide (pj * tp ≤ b * tp - mulHi b g)) &&
      (!(decide (a ≤ j) && decide (j ≤ c)) || decide (sj * tp ≤ mulLo b g' + p' * tp)) &&
      nextOK ss sj &&
      decide (pj * tp ≤ sj * tp - mulHi b g) &&
      cellsFull tp b a c inD (j + 1) gs ps ss gs' ps'
  | _, [], [], [], [], [] => true
  | _, _, _, _, _, _ => false

/-- The cells of the last band `i = n − 1`: only (E), if `n ∈ 𝒟`. -/
def cellsEnd (tp b : Int) (inD : Bool) : List (Int × Int) → List Int → Bool
  | g :: gs, pj :: ps => (!inD || decide (pj * tp ≤ b * tp - mulHi b g)) && cellsEnd tp b inD gs ps
  | [], [] => true
  | _, _ => false

/-- Walk the bands: `cur` followed by `nxt :: rest` gets the full check against `nxt`; the last
band gets the end check against `[n ∈ 𝒟]`. -/
def walk (tp : Int) (lastInD : Bool) : Band → List Band → Bool
  | cur, nxt :: rest =>
      cellsFull tp cur.b nxt.a nxt.c nxt.inD 0 cur.G cur.P cur.S nxt.G nxt.P &&
        walk tp lastInD nxt rest
  | cur, [] => cellsEnd tp cur.b lastInD cur.G cur.P

/-- **The row check**: a nonempty row, `|Ĝ_0| = J + 1` (the lockstep walks propagate the length to
every list), `P_0(j_s)` present, `target ≤ s + P_0(j_s) − Δ`, and every cell inequality. -/
def dpCheck (C : DPCert) : Bool :=
  match C.bands with
  | [] => false
  | b0 :: rest =>
    let tp : Int := ((2 ^ C.p : Nat) : Int)
    decide (b0.G.length = C.J + 1) &&
      (match b0.P[C.js]? with
        | some p0 => decide (C.target ≤ C.s + p0 - C.deltaHi)
        | none => false) &&
      walk tp C.lastInD b0 rest

/-! The backward recursion itself (which a native recompute of rows too large to ship would run)
is not here: any tables that pass `dpCheck` are a certificate, so an evaluator needs no theorem of
its own. -/

end Sausage.Small.DP
