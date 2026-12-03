module

@[expose] public section

/-!
# The regular-simplex cap-union certificate: the checker (Mathlib-free)

The floor `G_{𝒮_p(γ)}(x) = 1 − F_d^p(cos γ, cos x)` of the sub-code comparison is evaluated through
the simplex recursion (its recursion step): with `F_n^k(ρ, t) = ω_n{v : ⟨v, ξ_i⟩ ≤ t ∀ i}` for a
regular `k`-simplex of pairwise cosine `ρ` in `S^{n−1}`, and in the angle variable `t = cos X`,

  `F_n^k(ρ, cos X) = 1 − k ∫_0^X F_{n−1}^{k−1}(ρ/(1+ρ), c cot x) C_n′(x) dx`,  `c = √((1−ρ)/(1+ρ))`,

whose integrand is non-increasing in `x`. A certificate tabulates, on the common grid
`x_m = mπ/M` (`m = 0..M`), one-sided bounds on `F` at every level `j = 0, …, p − 1` of the chain
`(n, k, ρ) = (d − j, p − j, ρ_j)`: upper bounds at even `j`, lower bounds at odd `j`, so that
level `0` is an upper bound on `F_d^p` and hence a lower bound on the floor (the panel enclosure,
one side per level). Every number is an integer at the scale `2^P`; running sums live at `2^{2P}`;
nothing is divided except by `2^P` or a small natural, outward.

What the checker verifies, cell by cell (one cell = the panel `[x_m, x_{m+1}]`):

* trig table: `cos x_{m+1} ∈ cos x_m · cos h − sin x_m · sin h` and the companion for `sin`,
  from the shipped enclosures of the two nodes and one enclosure of `(cos h, sin h)`, `h = π/M`;
* upper level (even `j`), lookup table `L` = the lower table of level `j + 1`: the panel mass
  `μ_m = C_n(x_{m+1}) − C_n(x_m)` from below, `α_m = max(0, L[r])` with `cos x_r ≤ c cot x_{m+1}`
  certified by cross-multiplication (or `α_m = 0`), `A[m+1] ≤ A[m] + α_m μ_m⁻`, and
  `T[m+1] ≥ 1 − k A[m+1]`;
* lower level (odd `j`), lookup table `U` = the upper table of level `j + 1`: `μ_m` from above,
  `β_m = min(1, U[r])` with `cos x_r ≥ c cot x_m` certified (or `β_m = 1`, which is always
  valid and is what the first panel gets), `B[m+1] ≥ B[m] + β_m μ_m⁺`, and
  `T[m+1] ≤ max(0, 1 − k B[m+1])`;
* base level (`k = 1`): `T[m]` against `1 − C_n(x_m)` for `n ≥ 2`, and against the two-point
  sphere `S^0` (`1` at `m = 0`, `1/2` beyond) for `n = 1`.

The lookup pointer `r` only moves forward (`c cot x` is monotone), so the lookup tables are
consumed as suffixes in lockstep, never by position inside the loop; a piece of a level starts
from a suffix obtained by `dropChunked`, which skips whole chunks first. Every list access is by
pattern matching: lists of unequal length fail, a pointer past the end fails, no default value
stands for "not computed".

The semantic side (what the literals mean, and the induction over the levels) is in
`Simplex/Sound.lean`; this module imports nothing but core Lean so that generated certificate
modules do not load Mathlib.
-/

namespace Sausage.Simplex.Core

/-! ### Negation-free integer primitives (as in `Cert/Dyadic`, restated Mathlib-free) -/

/-- Subtraction by constructor cases, through `Int.subNatNat` (kernel-fast). -/
def isub : Int → Int → Int
  | .ofNat m, .ofNat n => Int.subNatNat m n
  | .ofNat m, .negSucc n => .ofNat (m + n + 1)
  | .negSucc m, .ofNat n => .negSucc (m + n)
  | .negSucc m, .negSucc n => Int.subNatNat n m

/-- `a ≤ b` by constructor cases (`Nat.ble` on literals). -/
def ile : Int → Int → Bool
  | .ofNat m, .ofNat n => Nat.ble m n
  | .ofNat _, .negSucc _ => false
  | .negSucc _, .ofNat _ => true
  | .negSucc m, .negSucc n => Nat.ble n m

def imin (a b : Int) : Int := if ile a b then a else b
def imax (a b : Int) : Int := if ile a b then b else a

/-- `2^p` as an integer. -/
def twoPow (p : Nat) : Int := ((2 ^ p : Nat) : Int)

/-- Floor division (`Int./` rounds towards `−∞` for a positive divisor). -/
def fdiv (n d : Int) : Int := n / d

/-- Ceiling division for a positive divisor. -/
def cdiv (n d : Int) : Int := (n + d - 1) / d

/-! ### Integer intervals at the scale `2^p` -/

/-- `[lo, hi]`, meaning the real interval `[lo, hi] / 2^p`. -/
abbrev IV := Int × Int

def ivAdd (I J : IV) : IV := (I.1 + J.1, I.2 + J.2)
def ivSub (I J : IV) : IV := (isub I.1 J.2, isub I.2 J.1)
def ivOfInt (p : Nat) (n : Int) : IV := (n * twoPow p, n * twoPow p)
/-- `num/den` at scale `p`, outward. -/
def ivOfRat (p : Nat) (num : Int) (den : Nat) : IV :=
  (fdiv (num * twoPow p) den, cdiv (num * twoPow p) den)
/-- Exact division by a positive natural (same scale). -/
def ivDivNat (I : IV) (n : Nat) : IV := (fdiv I.1 n, cdiv I.2 n)
/-- Multiplication by a natural number (exact). -/
def ivScale (k : Nat) (I : IV) : IV := ((k : Int) * I.1, (k : Int) * I.2)

/-- The four corner products, at scale `2^{2p}` (no rounding). -/
def cornersLo (I J : IV) : Int :=
  imin (imin (I.1 * J.1) (I.1 * J.2)) (imin (I.2 * J.1) (I.2 * J.2))
def cornersHi (I J : IV) : Int :=
  imax (imax (I.1 * J.1) (I.1 * J.2)) (imax (I.2 * J.1) (I.2 * J.2))

/-- The extreme corner products, by the signs of the ends when they decide it (two products
instead of four and no `min`/`max`); the general four-corner form otherwise. Equal to
`(cornersLo I J, cornersHi I J)` in every case (`Simplex/CoreSound.lean`). -/
def corners (I J : IV) : Int × Int :=
  if ile 0 I.1 then
    if ile 0 J.1 then (I.1 * J.1, I.2 * J.2)
    else if ile J.2 0 then (I.2 * J.1, I.1 * J.2)
    else (I.2 * J.1, I.2 * J.2)
  else if ile I.2 0 then
    if ile 0 J.1 then (I.1 * J.2, I.2 * J.1)
    else if ile J.2 0 then (I.2 * J.2, I.1 * J.1)
    else (I.1 * J.2, I.1 * J.1)
  else (cornersLo I J, cornersHi I J)

/-- Interval product at scale `p` (the corners rounded back by one scale, outward). -/
def ivMul (p : Nat) (I J : IV) : IV :=
  let c := corners I J
  (fdiv c.1 (twoPow p), cdiv c.2 (twoPow p))

/-- `lo(a · b)` for `a ⊆ [0, ∞)` (one product; the caller checks `0 ≤ a.1`). -/
def mulNNLo (a b : IV) : Int := if ile 0 b.1 then a.1 * b.1 else a.2 * b.1
/-- `hi(a · b)` for `a ⊆ [0, ∞)`. -/
def mulNNHi (a b : IV) : Int := if ile 0 b.2 then a.2 * b.2 else a.1 * b.2

/-! ### `C_n(x_m)` at a grid node from `(cos x_m, sin x_m)` and `m/M` -/

/-- An enclosure of `C_n(mπ/M)` from enclosures `c ∋ cos(mπ/M)`, `s ∋ sin(mπ/M)` and
`invPi ∋ 1/π`, by the closed forms
`C_2 = x/π`, `C_3 = (1 − cos x)/2`, `C_4 = (x − sin x cos x)/π`, `C_5 = (2 − 3 cos x + cos³ x)/4`,
`C_6 = (3x − 3 sin x cos x − 2 sin³ x cos x)/(3π)`, `C_7 = (8 − 15 cos x + 10 cos³ x − 3 cos⁵ x)/16`
(the cap-volume formulas), with the fewest interval products (`c³ = c·c·c`, `c⁵ = c³·c²`,
`sin³ cos = sin²·(sin cos)`). Off `n ∈ {2, …, 7}` the value is junk and never certified; `capN`
extends it to `n ≤ 13`. -/
def capLo (p M n m : Nat) (invPi c s : IV) : IV :=
  if n = 2 then ivOfRat p m M
  else if n = 3 then ivDivNat (ivSub (ivOfInt p 1) c) 2
  else if n = 4 then ivSub (ivOfRat p m M) (ivMul p (ivMul p s c) invPi)
  else if n = 5 then
    let c2 := ivMul p c c
    ivDivNat (ivAdd (ivSub (ivOfInt p 2) (ivScale 3 c)) (ivMul p c2 c)) 4
  else if n = 6 then
    let sc := ivMul p s c
    let s2 := ivMul p s s
    ivSub (ivOfRat p m M)
      (ivDivNat (ivMul p (ivAdd (ivScale 3 sc) (ivScale 2 (ivMul p s2 sc))) invPi) 3)
  else if n = 7 then
    let c2 := ivMul p c c
    let c3 := ivMul p c2 c
    ivDivNat (ivSub (ivAdd (ivSub (ivOfInt p 8) (ivScale 15 c)) (ivScale 10 c3))
      (ivScale 3 (ivMul p c3 c2))) 16
  else (0, twoPow p)

/-- `I^e` by `e` interval products from `1` (`ivPow p I 0 = [1, 1]`). -/
def ivPow (p : Nat) (I : IV) : Nat → IV
  | 0 => ivOfInt p 1
  | e + 1 => ivMul p (ivPow p I e) I

/-- One step of the reduction formula, `num/den · cos x · sin^e x`, times `1/π` when `even`. -/
def capTerm (p : Nat) (invPi c s : IV) (e num den : Nat) (even : Bool) : IV :=
  let t := ivMul p c (ivPow p s e)
  ivDivNat (ivScale num (if even then ivMul p t invPi else t)) den

/-- An enclosure of `C_n(mπ/M)` for `2 ≤ n ≤ 13`: `capLo` up to `n = 7`; above, the reduction formula
`C_{n} = C_{n−2} − cos x sin^{n−3} x · r_n` (`Simplex/CapForms.lean`, `capMeasure_step`) from `C_6` or
`C_7`, with `r_8 = 8/(15π)`, `r_9 = 5/32`, `r_10 = 16/(35π)`, `r_11 = 35/256`, `r_12 = 128/(315π)`,
`r_13 = 63/512`. Off `n ∈ {2, …, 13}` the value is junk and never certified. -/
def capN (p M n m : Nat) (invPi c s : IV) : IV :=
  if n ≤ 7 then capLo p M n m invPi c s
  else if n = 8 then ivSub (capLo p M 6 m invPi c s) (capTerm p invPi c s 5 8 15 true)
  else if n = 9 then ivSub (capLo p M 7 m invPi c s) (capTerm p invPi c s 6 5 32 false)
  else if n = 10 then ivSub (ivSub (capLo p M 6 m invPi c s) (capTerm p invPi c s 5 8 15 true))
    (capTerm p invPi c s 7 16 35 true)
  else if n = 11 then ivSub (ivSub (capLo p M 7 m invPi c s) (capTerm p invPi c s 6 5 32 false))
    (capTerm p invPi c s 8 35 256 false)
  else if n = 12 then ivSub (ivSub (ivSub (capLo p M 6 m invPi c s) (capTerm p invPi c s 5 8 15 true))
    (capTerm p invPi c s 7 16 35 true)) (capTerm p invPi c s 9 128 315 true)
  else if n = 13 then ivSub (ivSub (ivSub (capLo p M 7 m invPi c s) (capTerm p invPi c s 6 5 32 false))
    (capTerm p invPi c s 8 35 256 false)) (capTerm p invPi c s 10 63 512 false)
  else (0, twoPow p)

/-! ### Chunked tables -/

/-- A table of `M + 1` entries shipped as chunks of `W` (the last may be shorter); the table is
`chunks.flatten`. `dropChunked chunks W r = chunks.flatten.drop r` whenever every chunk but the
last has length `W` (`Simplex/Sound.lean`), at the cost of `r / W + r % W` list steps. -/
def dropChunked {α : Type} (chunks : List (List α)) (W r : Nat) : List α :=
  ((chunks.drop (r / W)).flatten).drop (r % W)

/-! ### The trig table: `cos`, `sin` at `mπ/M` by the angle-addition recurrence -/

/-- The state after node `m`: its index and its two enclosures. -/
structure Node where
  m : Nat
  c : IV
  s : IV
  deriving DecidableEq, Repr

/-- One step: the shipped `(c₁, s₁)` must contain the recurrence image of `(c, s)`. -/
def trigStep (p : Nat) (Ch Sh : IV) (nd : Node) (c1 s1 : IV) : Bool :=
  let c' := ivSub (ivMul p nd.c Ch) (ivMul p nd.s Sh)
  let s' := ivAdd (ivMul p nd.s Ch) (ivMul p nd.c Sh)
  ile c1.1 c'.1 && ile c'.2 c1.2 && ile s1.1 s'.1 && ile s'.2 s1.2

/-- Walk a piece of the trig table. -/
def trigWalk (p : Nat) (Ch Sh : IV) : Node → List IV → List IV → Option Node
  | nd, [], [] => some nd
  | nd, c1 :: cs, s1 :: ss =>
      if trigStep p Ch Sh nd c1 s1 then trigWalk p Ch Sh ⟨nd.m + 1, c1, s1⟩ cs ss else none
  | _, _, _ => none

/-- The first node: `cos 0 = 1`, `sin 0 = 0`, exactly. -/
def trigHead (p : Nat) (c0 s0 : IV) : Bool :=
  decide (c0 = (twoPow p, twoPow p)) && decide (s0 = (0, 0))

/-! ### A level of the recursion -/

/-- The parameters of one level: the scale, the grid, the dimension `n` (of `C_n`), the
multiplier `k`, enclosures of `c = √((1−ρ)/(1+ρ))` and of `1/π`. -/
structure Par where
  p : Nat
  M : Nat
  n : Nat
  k : Nat
  cj : IV
  invPi : IV
  deriving Repr

/-- The walk state after cell `m − 1`: the node `m` (index and trig enclosures), the enclosure
`cap ∋ C_n(x_m)` (so that each cell evaluates `C_n` once), the running sum `A[m]` (scale `2^{2p}`)
and the lookup pointer `r`. -/
structure St where
  nd : Node
  cap : IV
  A : Int
  r : Nat
  deriving DecidableEq, Repr

/-- `cos x_r ≤ c · cos x_q / sin x_q` certified from enclosures, for `sin x_q > 0` and `c ≥ 0`:
`hi(sin x_q · cos x_r) ≤ lo(c · cos x_q)` at scale `2^{2p}`. -/
def lookupLe (cj cr cq sq : IV) : Bool :=
  ile 1 sq.1 && ile 0 cj.1 && ile (mulNNHi sq cr) (mulNNLo cj cq)

/-- `cos x_r ≥ c · cos x_q / sin x_q` certified, for `sin x_q > 0` and `c ≥ 0`. -/
def lookupGe (cj cr cq sq : IV) : Bool :=
  ile 1 sq.1 && ile 0 cj.1 && ile (mulNNHi cj cq) (mulNNLo sq cr)

/-- One cell of an upper level: from state `st` (node `m`), the cell's literals `T[m+1]`,
`A[m+1]`, the pointer advance `δ`, the node `m + 1` and the lookup suffixes (already advanced
by `δ`, with heads `Lr`, `cr`). -/
def upperCell (par : Par) (st : St) (T1 A1 : Int) (cap1 : IV) (c1 s1 : IV) (Lr : Int) (cr : IV) :
    Bool :=
  let muLo := imax 0 (isub cap1.1 st.cap.2)
  let α := if lookupLe par.cj cr c1 s1 then imax 0 Lr else 0
  ile A1 (st.A + α * muLo) &&
    ile (isub (twoPow (2 * par.p)) ((par.k : Int) * A1)) (T1 * twoPow par.p)

/-- One cell of a lower level. -/
def lowerCell (par : Par) (st : St) (T1 B1 : Int) (cap1 : IV) (_c1 _s1 : IV) (Ur : Int) (cr : IV) :
    Bool :=
  let muHi := isub cap1.2 st.cap.1
  let β := if decide (1 ≤ st.nd.m) && lookupGe par.cj cr st.nd.c st.nd.s then
    imin (twoPow par.p) Ur else twoPow par.p
  ile (st.A + β * muHi) B1 &&
    (ile T1 0 || ile (T1 * twoPow par.p) (isub (twoPow (2 * par.p)) ((par.k : Int) * B1)))

/-- The state after a cell: node `m + 1`, its `C_n`, the shipped sum, the advanced pointer. -/
def stNext (par : Par) (st : St) (A1 : Int) (δn : Nat) (c1 s1 : IV) : St :=
  ⟨⟨st.nd.m + 1, c1, s1⟩, capN par.p par.M par.n (st.nd.m + 1) par.invPi c1 s1, A1, st.r + δn⟩

/-- The check of one cell, either side. -/
def cellOK (par : Par) (upper : Bool) (st : St) (T1 A1 : Int) (c1 s1 : IV) (Lr : Int) (cr : IV) :
    Bool :=
  let cap1 := capN par.p par.M par.n (st.nd.m + 1) par.invPi c1 s1
  if upper then upperCell par st T1 A1 cap1 c1 s1 Lr cr else lowerCell par st T1 A1 cap1 c1 s1 Lr cr

/-- Walk a piece of a level: the cells `T`, `A`, `D` (`δ` as integers), the nodes `cs`, `ss`
(entries `m + 1, …`), the lookup suffixes `L`, `C` (entries `r, …`). `upper` selects the side. -/
def levelWalk (par : Par) (upper : Bool) :
    St → List Int → List Int → List Int → List IV → List IV → List Int → List IV → Option St
  | st, [], [], [], [], [], _, _ => some st
  | st, T1 :: Ts, A1 :: As, δ :: Ds, c1 :: cs, s1 :: ss, L, C =>
      match δ with
      | .ofNat δn =>
        -- the suffixes advance by `δ` and keep their new head: the next cell may read it again
        let L2 := L.drop δn
        let C2 := C.drop δn
        match L2, C2 with
        | Lr :: _, cr :: _ =>
          if cellOK par upper st T1 A1 c1 s1 Lr cr then
            levelWalk par upper (stNext par st A1 δn c1 s1) Ts As Ds cs ss L2 C2
          else none
        | _, _ => none
      | .negSucc _ => none
  | _, _, _, _, _, _, _, _ => none

/-- A piece of a level, started from a literal state; the lookup suffixes are built once from
the chunked tables. -/
def levelPiece (par : Par) (upper : Bool) (W : Nat) (Lchunks : List (List Int))
    (Cchunks : List (List IV)) (st : St) (T A D : List Int) (cs ss : List IV) : Option St :=
  levelWalk par upper st T A D cs ss (dropChunked Lchunks W st.r) (dropChunked Cchunks W st.r)

/-- The head of a level: `T[0]` against `1` (`F(1) = 1`), and the initial state. -/
def levelHead (p : Nat) (upper : Bool) (T0 : Int) : Bool :=
  if upper then ile (twoPow p) T0 else ile T0 (twoPow p)

/-! ### The base level `k = 1` -/

/-- One node of the base level, `n ≥ 2`: `T[m]` against `1 − C_n(x_m)`. -/
def baseOK (p M n : Nat) (invPi : IV) (upper : Bool) (m : Nat) (Tm : Int) (c s : IV) : Bool :=
  let cap := capN p M n m invPi c s
  if upper then ile (isub (twoPow p) cap.1) Tm else ile Tm (isub (twoPow p) cap.2)

/-- Cells of the base level, `n ≥ 2`; the walk carries the node index. `cs`, `ss` are the nodes
`m, m + 1, …` in step with `T`. -/
def baseWalk (p M n : Nat) (invPi : IV) (upper : Bool) :
    Nat → List Int → List IV → List IV → Option Nat
  | m, [], [], [] => some m
  | m, Tm :: Ts, c :: cs, s :: ss =>
      if baseOK p M n invPi upper m Tm c s then baseWalk p M n invPi upper (m + 1) Ts cs ss else none
  | _, _, _, _ => none

/-- One node of the base level in `S^0` (`n = 1`): `T[0]` against `1`, `T[m]` against `1/2`. -/
def baseOneOK (p : Nat) (upper : Bool) (m : Nat) (Tm : Int) : Bool :=
  let v := if m = 0 then twoPow p else twoPow (p - 1)
  if upper then ile v Tm else ile Tm v

/-- Cells of the base level in `S^0`. -/
def baseWalkOne (p : Nat) (upper : Bool) : Nat → List Int → Option Nat
  | m, [] => some m
  | m, Tm :: Ts => if baseOneOK p upper m Tm then baseWalkOne p upper (m + 1) Ts else none

/-! ### The floors at the DP nodes -/

/-- `fSub[i] · 2^{P−PP} ≤ 2^P − T_0[Q_i]` with `Q_i = ⌊m_i M / J⌋` (so `x_{Q_i} ≤ x_i`), read from
the chunked level-`0` table. -/
def floorWalk (p PP M J W : Nat) (T0 : List (List Int)) : List Nat → List Int → Bool
  | [], [] => true
  | mi :: ms, f :: fs =>
      (match dropChunked T0 W (mi * M / J) with
        | tq :: _ => ile (f * twoPow (p - PP)) (isub (twoPow p) tq)
        | [] => false) && floorWalk p PP M J W T0 ms fs
  | _, _ => false

end Sausage.Simplex.Core
