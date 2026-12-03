module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic

@[expose] public section

/-!
# Fixed-point dyadic intervals, kernel-reducible

A `DI` is a pair of integers `⟨lo, hi⟩`; at scale `p` it stands for the real interval
`[lo / 2^p, hi / 2^p]` (`DI.Mem p I x`). Every operation is `Int`/`Nat` arithmetic — the kernel
evaluates it through its GMP-backed `Nat` primitives — and carries one soundness lemma
`x ∈ I → y ∈ J → x ∘ y ∈ I ∘ J`. Rounding is floor (`fdiv`) for lower ends and ceiling (`cdiv`)
for upper ends. Nothing here is `noncomputable`; the real numbers appear only in the semantics.

Design rule ("compute-then-verify"): a value whose exact computation would need a
correctness proof (`√`, later `arccos`) is computed by an unverified iteration and then
RE-CHECKED inside the function by the cheap inequality that makes it sound (`r * r ≤ n`), so its
soundness lemma is a case split, not number theory.

No `native_decide`, `axiom`, `unsafe`, `implemented_by`, `partial`.
-/

namespace Sausage.Cert

/-! ### The scale and the two roundings -/

/-- `2^p` as an integer (`Nat.pow` is kernel-accelerated; `Int.pow` is unary recursion). -/
def twoPow (p : Nat) : Int := ((2 ^ p : Nat) : Int)

theorem twoPow_pos (p : Nat) : 0 < twoPow p := by
  unfold twoPow; exact_mod_cast Nat.two_pow_pos p

@[simp] theorem twoPow_cast (p : Nat) : ((twoPow p : Int) : ℝ) = (2 : ℝ) ^ p := by
  unfold twoPow; push_cast; rfl

theorem twoPow_cast_pos (p : Nat) : (0 : ℝ) < (2 : ℝ) ^ p := by positivity

/-- Floor division (`Int.ediv` rounds toward `-∞` for a positive divisor). -/
def fdiv (n d : Int) : Int := n / d

/-- Ceiling division for `d > 0`, as `(n + d − 1) / d`. Not `-((-n) / d)`: the kernel takes
about 25× longer on `Int.neg` of a 128-bit negative literal than on the floor path (measured),
so no operation in this file negates a big number. -/
def cdiv (n d : Int) : Int := (n + d - 1) / d

theorem fdiv_le {n d : Int} (hd : 0 < d) : ((fdiv n d : Int) : ℝ) ≤ (n : ℝ) / d := by
  unfold fdiv
  have h := Int.ediv_mul_le n hd.ne'
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [le_div_iff₀ hd']
  exact_mod_cast h

theorem le_cdiv {n d : Int} (hd : 0 < d) : (n : ℝ) / d ≤ ((cdiv n d : Int) : ℝ) := by
  unfold cdiv
  have h := Int.lt_ediv_add_one_mul_self (n + d - 1) hd
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hZ : n ≤ (n + d - 1) / d * d := by nlinarith
  rw [div_le_iff₀ hd']
  exact_mod_cast hZ

/-! ### Negation-free integer primitives

`Int.neg`, `Int.sub` (which negates) and `Int.decLe` (which subtracts) all route a big
negative literal through `Int.negSucc`/`Nat.succ` conversions that the kernel evaluates about
25× slower than the `Int.subNatNat` path (measured). The checkers use these instead. -/

/-- Subtraction by constructor cases, through `Int.subNatNat` (kernel-fast). -/
def isub : Int → Int → Int
  | .ofNat m, .ofNat n => Int.subNatNat m n
  | .ofNat m, .negSucc n => .ofNat (m + n + 1)
  | .negSucc m, .ofNat n => .negSucc (m + n)
  | .negSucc m, .negSucc n => Int.subNatNat n m

theorem isub_eq (a b : Int) : isub a b = a - b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => simp [isub, Int.subNatNat_eq_coe]
    | negSucc n => simp [isub, Int.sub_eq_add_neg, Int.negSucc_eq]; omega
  | negSucc m =>
    cases b with
    | ofNat n => simp [isub, Int.sub_eq_add_neg, Int.negSucc_eq]; omega
    | negSucc n => simp [isub, Int.subNatNat_eq_coe, Int.negSucc_eq]; omega

/-- `a ≤ b` by constructor cases (`Nat.ble` on literals). -/
def ile : Int → Int → Bool
  | .ofNat m, .ofNat n => Nat.ble m n
  | .ofNat _, .negSucc _ => false
  | .negSucc _, .ofNat _ => true
  | .negSucc m, .negSucc n => Nat.ble n m

theorem ile_iff (a b : Int) : ile a b = true ↔ a ≤ b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => simp [ile, Nat.ble_eq]
    | negSucc n => simp [ile, Int.negSucc_eq]; omega
  | negSucc m =>
    cases b with
    | ofNat n => simp [ile, Int.negSucc_eq]; omega
    | negSucc n => simp [ile, Nat.ble_eq, Int.negSucc_eq]; omega

def imin (a b : Int) : Int := if ile a b then a else b
def imax (a b : Int) : Int := if ile a b then b else a

theorem imin_eq (a b : Int) : imin a b = min a b := by
  unfold imin
  rw [min_def]
  by_cases h : a ≤ b
  · rw [if_pos ((ile_iff a b).2 h), if_pos h]
  · rw [if_neg (fun h' => h ((ile_iff a b).1 h')), if_neg h]

theorem imax_eq (a b : Int) : imax a b = max a b := by
  unfold imax
  rw [max_def]
  by_cases h : a ≤ b
  · rw [if_pos ((ile_iff a b).2 h), if_pos h]
  · rw [if_neg (fun h' => h ((ile_iff a b).1 h')), if_neg h]

/-! ### The interval type and its semantics -/

/-- A dyadic interval `[lo, hi] / 2^p`; the scale `p` is a parameter of the operations and of
`Mem`, not of the structure. -/
structure DI where
  lo : Int
  hi : Int
deriving Repr, DecidableEq, Inhabited

namespace DI

/-- `x ∈ I` at scale `p`. -/
def Mem (p : Nat) (I : DI) (x : ℝ) : Prop :=
  (I.lo : ℝ) / 2 ^ p ≤ x ∧ x ≤ (I.hi : ℝ) / 2 ^ p

theorem Mem.lo_le {p : Nat} {I : DI} {x : ℝ} (h : Mem p I x) : (I.lo : ℝ) / 2 ^ p ≤ x := h.1
theorem Mem.le_hi {p : Nat} {I : DI} {x : ℝ} (h : Mem p I x) : x ≤ (I.hi : ℝ) / 2 ^ p := h.2

/-- A guard the checkers use: a positive lower end certifies positivity. -/
theorem Mem.pos_of_lo_pos {p : Nat} {I : DI} {x : ℝ} (h : Mem p I x) (hl : 0 < I.lo) : 0 < x := by
  have : (0 : ℝ) < (I.lo : ℝ) / 2 ^ p := by
    apply div_pos (by exact_mod_cast hl) (twoPow_cast_pos p)
  exact this.trans_le h.1

theorem Mem.nonneg_of_lo_nonneg {p : Nat} {I : DI} {x : ℝ} (h : Mem p I x) (hl : 0 ≤ I.lo) :
    0 ≤ x := by
  have : (0 : ℝ) ≤ (I.lo : ℝ) / 2 ^ p := by
    apply div_nonneg (by exact_mod_cast hl) (twoPow_cast_pos p).le
  exact this.trans h.1

theorem Mem.le_of_hi_le {p : Nat} {I : DI} {x : ℝ} (h : Mem p I x) {J : DI} {y : ℝ}
    (hy : Mem p J y) (hle : I.hi ≤ J.lo) : x ≤ y := by
  have : (I.hi : ℝ) / 2 ^ p ≤ (J.lo : ℝ) / 2 ^ p :=
    div_le_div_of_nonneg_right (by exact_mod_cast hle) (twoPow_cast_pos p).le
  exact h.2.trans (this.trans hy.1)

theorem Mem.lt_of_hi_lt {p : Nat} {I : DI} {x : ℝ} (h : Mem p I x) {J : DI} {y : ℝ}
    (hy : Mem p J y) (hlt : I.hi < J.lo) : x < y := by
  have : (I.hi : ℝ) / 2 ^ p < (J.lo : ℝ) / 2 ^ p :=
    div_lt_div_of_pos_right (by exact_mod_cast hlt) (twoPow_cast_pos p)
  exact h.2.trans_lt (this.trans_le hy.1)

theorem min_cast_div (p : Nat) (a b : Int) :
    ((min a b : Int) : ℝ) / 2 ^ p = min ((a : ℝ) / 2 ^ p) ((b : ℝ) / 2 ^ p) := by
  rw [Int.cast_min, min_div_div_right (twoPow_cast_pos p).le]

theorem max_cast_div (p : Nat) (a b : Int) :
    ((max a b : Int) : ℝ) / 2 ^ p = max ((a : ℝ) / 2 ^ p) ((b : ℝ) / 2 ^ p) := by
  rw [Int.cast_max, max_div_div_right (twoPow_cast_pos p).le]

/-! ### Exact operations -/

def add (I J : DI) : DI := ⟨I.lo + J.lo, I.hi + J.hi⟩
def neg (I : DI) : DI := ⟨isub 0 I.hi, isub 0 I.lo⟩
def sub (I J : DI) : DI := ⟨isub I.lo J.hi, isub I.hi J.lo⟩
def minI (I J : DI) : DI := ⟨imin I.lo J.lo, imin I.hi J.hi⟩
def maxI (I J : DI) : DI := ⟨imax I.lo J.lo, imax I.hi J.hi⟩
/-- The interval hull of two intervals (the sound answer at a branch boundary). -/
def hull (I J : DI) : DI := ⟨imin I.lo J.lo, imax I.hi J.hi⟩
/-- The integer `n` at scale `p`. -/
def ofInt (p : Nat) (n : Int) : DI := ⟨n * twoPow p, n * twoPow p⟩
/-- The rational `num / den` at scale `p` (`den > 0`), rounded outward. -/
def ofRat (p : Nat) (num : Int) (den : Nat) : DI :=
  ⟨fdiv (num * twoPow p) den, cdiv (num * twoPow p) den⟩

theorem mem_add {p : Nat} {I J : DI} {x y : ℝ} (hx : Mem p I x) (hy : Mem p J y) :
    Mem p (add I J) (x + y) := by
  unfold Mem add at *
  push_cast
  rw [add_div, add_div]
  exact ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩

theorem mem_neg {p : Nat} {I : DI} {x : ℝ} (hx : Mem p I x) : Mem p (neg I) (-x) := by
  unfold Mem neg at *
  dsimp only
  rw [isub_eq, isub_eq, zero_sub, zero_sub]
  push_cast
  rw [neg_div, neg_div]
  exact ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩

theorem mem_sub {p : Nat} {I J : DI} {x y : ℝ} (hx : Mem p I x) (hy : Mem p J y) :
    Mem p (sub I J) (x - y) := by
  unfold Mem sub at *
  dsimp only
  rw [isub_eq, isub_eq]
  push_cast
  rw [sub_div, sub_div]
  exact ⟨sub_le_sub hx.1 hy.2, sub_le_sub hx.2 hy.1⟩

theorem mem_minI {p : Nat} {I J : DI} {x y : ℝ} (hx : Mem p I x) (hy : Mem p J y) :
    Mem p (minI I J) (min x y) := by
  unfold Mem minI at *
  dsimp only
  rw [imin_eq, imin_eq, min_cast_div, min_cast_div]
  exact ⟨min_le_min hx.1 hy.1, min_le_min hx.2 hy.2⟩

theorem mem_maxI {p : Nat} {I J : DI} {x y : ℝ} (hx : Mem p I x) (hy : Mem p J y) :
    Mem p (maxI I J) (max x y) := by
  unfold Mem maxI at *
  dsimp only
  rw [imax_eq, imax_eq, max_cast_div, max_cast_div]
  exact ⟨max_le_max hx.1 hy.1, max_le_max hx.2 hy.2⟩

theorem mem_hull_left {p : Nat} {I J : DI} {x : ℝ} (hx : Mem p I x) : Mem p (hull I J) x := by
  unfold Mem hull at *
  dsimp only
  rw [imin_eq, imax_eq, min_cast_div, max_cast_div]
  exact ⟨(min_le_left _ _).trans hx.1, hx.2.trans (le_max_left _ _)⟩

theorem mem_hull_right {p : Nat} {I J : DI} {x : ℝ} (hx : Mem p J x) : Mem p (hull I J) x := by
  unfold Mem hull at *
  dsimp only
  rw [imin_eq, imax_eq, min_cast_div, max_cast_div]
  exact ⟨(min_le_right _ _).trans hx.1, hx.2.trans (le_max_right _ _)⟩

theorem mem_ofInt (p : Nat) (n : Int) : Mem p (ofInt p n) n := by
  unfold Mem ofInt
  dsimp only
  push_cast
  rw [twoPow_cast, mul_div_assoc, div_self (twoPow_cast_pos p).ne', mul_one]
  exact ⟨le_rfl, le_rfl⟩

theorem mem_ofRat (p : Nat) (num : Int) {den : Nat} (hden : 0 < den) :
    Mem p (ofRat p num den) ((num : ℝ) / den) := by
  unfold Mem ofRat
  simp only
  have hd : (0 : Int) < den := by exact_mod_cast hden
  have h1 := fdiv_le (n := num * twoPow p) hd
  have h2 := le_cdiv (n := num * twoPow p) hd
  push_cast at h1 h2
  rw [twoPow_cast] at h1 h2
  have h2p := twoPow_cast_pos p
  constructor
  · rw [div_le_iff₀ h2p]
    calc ((fdiv (num * twoPow p) den : Int) : ℝ) ≤ (num : ℝ) * 2 ^ p / den := h1
      _ = (num : ℝ) / den * 2 ^ p := by ring
  · rw [le_div_iff₀ h2p]
    calc (num : ℝ) / den * 2 ^ p = (num : ℝ) * 2 ^ p / den := by ring
      _ ≤ _ := h2

/-! ### Multiplication and division -/

/-- The product of two real intervals lies between the extreme corner products. -/
theorem corner_bounds {a b c d X Y : ℝ} (ha : a ≤ X) (hb : X ≤ b) (hc : c ≤ Y) (hd : Y ≤ d) :
    min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ X * Y ∧
      X * Y ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
  constructor
  · rcases le_total 0 X with hx | hx
    · have h1 : X * c ≤ X * Y := mul_le_mul_of_nonneg_left hc hx
      rcases le_total 0 c with hc0 | hc0
      · have h2 : a * c ≤ X * c := mul_le_mul_of_nonneg_right ha hc0
        exact (min_le_left _ _).trans ((min_le_left _ _).trans (h2.trans h1))
      · have h2 : b * c ≤ X * c := mul_le_mul_of_nonpos_right hb hc0
        exact (min_le_right _ _).trans ((min_le_left _ _).trans (h2.trans h1))
    · have h1 : X * d ≤ X * Y := mul_le_mul_of_nonpos_left hd hx
      rcases le_total 0 d with hd0 | hd0
      · have h2 : a * d ≤ X * d := mul_le_mul_of_nonneg_right ha hd0
        exact (min_le_left _ _).trans ((min_le_right _ _).trans (h2.trans h1))
      · have h2 : b * d ≤ X * d := mul_le_mul_of_nonpos_right hb hd0
        exact (min_le_right _ _).trans ((min_le_right _ _).trans (h2.trans h1))
  · rcases le_total 0 X with hx | hx
    · have h1 : X * Y ≤ X * d := mul_le_mul_of_nonneg_left hd hx
      rcases le_total 0 d with hd0 | hd0
      · have h2 : X * d ≤ b * d := mul_le_mul_of_nonneg_right hb hd0
        exact (h1.trans h2).trans ((le_max_right _ _).trans (le_max_right _ _))
      · have h2 : X * d ≤ a * d := mul_le_mul_of_nonpos_right ha hd0
        exact (h1.trans h2).trans ((le_max_right _ _).trans (le_max_left _ _))
    · have h1 : X * Y ≤ X * c := mul_le_mul_of_nonpos_left hc hx
      rcases le_total 0 c with hc0 | hc0
      · have h2 : X * c ≤ b * c := mul_le_mul_of_nonneg_right hb hc0
        exact (h1.trans h2).trans ((le_max_left _ _).trans (le_max_right _ _))
      · have h2 : X * c ≤ a * c := mul_le_mul_of_nonpos_right ha hc0
        exact (h1.trans h2).trans ((le_max_left _ _).trans (le_max_left _ _))

/-- Interval product at scale `p`: the four corner products live at scale `2p`; round the
extremes back by one scale. -/
def mul (p : Nat) (I J : DI) : DI :=
  let a := I.lo * J.lo
  let b := I.lo * J.hi
  let c := I.hi * J.lo
  let d := I.hi * J.hi
  ⟨fdiv (imin (imin a b) (imin c d)) (twoPow p), cdiv (imax (imax a b) (imax c d)) (twoPow p)⟩

theorem mem_mul {p : Nat} {I J : DI} {x y : ℝ} (hx : Mem p I x) (hy : Mem p J y) :
    Mem p (mul p I J) (x * y) := by
  unfold Mem at hx hy
  have h2p := twoPow_cast_pos p
  -- scale up: X = x 2^p, Y = y 2^p
  set X : ℝ := x * 2 ^ p with hX
  set Y : ℝ := y * 2 ^ p with hY
  have ha : (I.lo : ℝ) ≤ X := by rw [hX]; have := hx.1; rwa [div_le_iff₀ h2p] at this
  have hb : X ≤ (I.hi : ℝ) := by rw [hX]; have := hx.2; rwa [le_div_iff₀ h2p] at this
  have hc : (J.lo : ℝ) ≤ Y := by rw [hY]; have := hy.1; rwa [div_le_iff₀ h2p] at this
  have hd : Y ≤ (J.hi : ℝ) := by rw [hY]; have := hy.2; rwa [le_div_iff₀ h2p] at this
  obtain ⟨hlo, hhi⟩ := corner_bounds ha hb hc hd
  have hXY : X * Y = x * y * (2 ^ p * 2 ^ p) := by rw [hX, hY]; ring
  unfold Mem mul
  simp only [imin_eq, imax_eq]
  have hpos := twoPow_pos p
  constructor
  · have h := fdiv_le (n := min (min (I.lo * J.lo) (I.lo * J.hi)) (min (I.hi * J.lo) (I.hi * J.hi)))
      hpos
    push_cast at h
    rw [twoPow_cast] at h
    rw [div_le_iff₀ h2p]
    calc _ ≤ _ := h
      _ ≤ X * Y / 2 ^ p := by
        apply div_le_div_of_nonneg_right _ h2p.le
        simpa using hlo
      _ = x * y * 2 ^ p := by rw [hXY]; field_simp
  · have h := le_cdiv (n := max (max (I.lo * J.lo) (I.lo * J.hi)) (max (I.hi * J.lo) (I.hi * J.hi)))
      hpos
    push_cast at h
    rw [twoPow_cast] at h
    rw [le_div_iff₀ h2p]
    calc x * y * 2 ^ p = X * Y / 2 ^ p := by rw [hXY]; field_simp
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ h2p.le
        simpa using hhi
      _ ≤ _ := h

/-- Interval quotient at scale `p`, for a divisor interval with `0 < J.lo`. The four corner
quotients `(I.* · 2^p) / J.*` are each rounded both ways; the extremes are taken. `mem_divPos`
carries the hypothesis `0 < J.lo`; checkers guard on it (for `J.lo ≤ 0` the value is unspecified
garbage, never claimed sound). -/
def divPos (p : Nat) (I J : DI) : DI :=
  let a := I.lo * twoPow p
  let b := I.hi * twoPow p
  ⟨imin (imin (fdiv a J.hi) (fdiv a J.lo)) (imin (fdiv b J.hi) (fdiv b J.lo)),
   imax (imax (cdiv a J.hi) (cdiv a J.lo)) (imax (cdiv b J.hi) (cdiv b J.lo))⟩

theorem mem_divPos {p : Nat} {I J : DI} {x y : ℝ} (hJ : 0 < J.lo) (hx : Mem p I x)
    (hy : Mem p J y) : Mem p (divPos p I J) (x / y) := by
  unfold Mem at hx hy
  have h2p := twoPow_cast_pos p
  have hJlo : (0 : ℝ) < J.lo := by exact_mod_cast hJ
  have hJhi : (0 : ℝ) < J.hi := by
    have : (J.lo : ℝ) ≤ J.hi := by
      have := hy.1.trans hy.2
      rwa [div_le_div_iff_of_pos_right h2p] at this
    linarith
  have hJhi' : (0 : Int) < J.hi := by exact_mod_cast hJhi
  have hy0 : 0 < y := (div_pos hJlo h2p).trans_le hy.1
  set X : ℝ := x * 2 ^ p with hX
  have ha : (I.lo : ℝ) ≤ X := by rw [hX]; have := hx.1; rwa [div_le_iff₀ h2p] at this
  have hb : X ≤ (I.hi : ℝ) := by rw [hX]; have := hx.2; rwa [le_div_iff₀ h2p] at this
  -- 1/y ∈ [2^p / J.hi, 2^p / J.lo]
  have hc : (2 : ℝ) ^ p / J.hi ≤ 1 / y := by
    rw [div_le_div_iff₀ hJhi hy0, one_mul]
    have := hy.2
    rw [le_div_iff₀ h2p] at this
    rw [mul_comm]; exact this
  have hd : 1 / y ≤ (2 : ℝ) ^ p / J.lo := by
    rw [div_le_div_iff₀ hy0 hJlo, one_mul]
    have := hy.1
    rw [div_le_iff₀ h2p] at this
    rw [mul_comm]; exact this
  obtain ⟨hlo, hhi⟩ := corner_bounds ha hb hc hd
  have hXY : X * (1 / y) = x / y * 2 ^ p := by rw [hX]; ring
  rw [hXY] at hlo hhi
  -- the eight rounded corners
  have f1 : ((fdiv (I.lo * twoPow p) J.hi : Int) : ℝ) ≤ (I.lo : ℝ) * (2 ^ p / J.hi) := by
    have := fdiv_le (n := I.lo * twoPow p) hJhi'
    push_cast at this; rw [twoPow_cast] at this
    rw [mul_div_assoc] at this; exact this
  have f2 : ((fdiv (I.lo * twoPow p) J.lo : Int) : ℝ) ≤ (I.lo : ℝ) * (2 ^ p / J.lo) := by
    have := fdiv_le (n := I.lo * twoPow p) hJ
    push_cast at this; rw [twoPow_cast] at this
    rw [mul_div_assoc] at this; exact this
  have f3 : ((fdiv (I.hi * twoPow p) J.hi : Int) : ℝ) ≤ (I.hi : ℝ) * (2 ^ p / J.hi) := by
    have := fdiv_le (n := I.hi * twoPow p) hJhi'
    push_cast at this; rw [twoPow_cast] at this
    rw [mul_div_assoc] at this; exact this
  have f4 : ((fdiv (I.hi * twoPow p) J.lo : Int) : ℝ) ≤ (I.hi : ℝ) * (2 ^ p / J.lo) := by
    have := fdiv_le (n := I.hi * twoPow p) hJ
    push_cast at this; rw [twoPow_cast] at this
    rw [mul_div_assoc] at this; exact this
  have c1 : (I.lo : ℝ) * (2 ^ p / J.hi) ≤ ((cdiv (I.lo * twoPow p) J.hi : Int) : ℝ) := by
    have := le_cdiv (n := I.lo * twoPow p) hJhi'
    push_cast at this; rw [twoPow_cast] at this
    rw [mul_div_assoc] at this; exact this
  have c2 : (I.lo : ℝ) * (2 ^ p / J.lo) ≤ ((cdiv (I.lo * twoPow p) J.lo : Int) : ℝ) := by
    have := le_cdiv (n := I.lo * twoPow p) hJ
    push_cast at this; rw [twoPow_cast] at this
    rw [mul_div_assoc] at this; exact this
  have c3 : (I.hi : ℝ) * (2 ^ p / J.hi) ≤ ((cdiv (I.hi * twoPow p) J.hi : Int) : ℝ) := by
    have := le_cdiv (n := I.hi * twoPow p) hJhi'
    push_cast at this; rw [twoPow_cast] at this
    rw [mul_div_assoc] at this; exact this
  have c4 : (I.hi : ℝ) * (2 ^ p / J.lo) ≤ ((cdiv (I.hi * twoPow p) J.lo : Int) : ℝ) := by
    have := le_cdiv (n := I.hi * twoPow p) hJ
    push_cast at this; rw [twoPow_cast] at this
    rw [mul_div_assoc] at this; exact this
  unfold Mem divPos
  simp only [imin_eq, imax_eq]
  constructor
  · rw [div_le_iff₀ h2p]
    refine le_trans ?_ hlo
    push_cast
    exact min_le_min (min_le_min f1 f2) (min_le_min f3 f4)
  · rw [le_div_iff₀ h2p]
    refine hhi.trans ?_
    push_cast
    exact max_le_max (max_le_max c1 c2) (max_le_max c3 c4)

/-- Exact division by a positive natural number (same scale). -/
def divNat (I : DI) (n : Nat) : DI := ⟨fdiv I.lo n, cdiv I.hi n⟩

theorem mem_divNat {p : Nat} {I : DI} {x : ℝ} {n : Nat} (hn : 0 < n) (hx : Mem p I x) :
    Mem p (divNat I n) (x / n) := by
  unfold Mem at hx
  unfold Mem divNat
  simp only
  have h2p := twoPow_cast_pos p
  have hn' : (0 : Int) < n := by exact_mod_cast hn
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  constructor
  · calc ((fdiv I.lo n : Int) : ℝ) / 2 ^ p ≤ ((I.lo : ℝ) / n) / 2 ^ p := by
          apply div_le_div_of_nonneg_right _ h2p.le
          have := fdiv_le (n := I.lo) hn'; push_cast at this; exact this
      _ = ((I.lo : ℝ) / 2 ^ p) / n := by ring
      _ ≤ x / n := div_le_div_of_nonneg_right hx.1 hnr.le
  · calc x / n ≤ ((I.hi : ℝ) / 2 ^ p) / n := div_le_div_of_nonneg_right hx.2 hnr.le
      _ = ((I.hi : ℝ) / n) / 2 ^ p := by ring
      _ ≤ ((cdiv I.hi n : Int) : ℝ) / 2 ^ p := by
          apply div_le_div_of_nonneg_right _ h2p.le
          have := le_cdiv (n := I.hi) hn'; push_cast at this; exact this

/-- Halving `k` times (argument reduction): `[lo / 2^k, hi / 2^k]`, rounded outward. -/
def halve (I : DI) (k : Nat) : DI := ⟨fdiv I.lo (twoPow k), cdiv I.hi (twoPow k)⟩

theorem mem_halve {p : Nat} {I : DI} {x : ℝ} (k : Nat) (hx : Mem p I x) :
    Mem p (halve I k) (x / 2 ^ k) := by
  have h := mem_divNat (p := p) (n := 2 ^ k) (by positivity) hx
  unfold divNat at h
  unfold halve
  push_cast at h
  exact h

/-- Natural-number power by repeated multiplication (sound for every sign). -/
def pow (p : Nat) (I : DI) : Nat → DI
  | 0 => ofInt p 1
  | n + 1 => mul p (pow p I n) I

theorem mem_pow {p : Nat} {I : DI} {x : ℝ} (hx : Mem p I x) (n : Nat) :
    Mem p (pow p I n) (x ^ n) := by
  induction n with
  | zero => simpa [pow] using mem_ofInt p 1
  | succ n ih => rw [pow_succ]; exact mem_mul ih hx

/-! ### Square roots: compute (Newton) then verify (`r * r ≤ n`) -/

/-- Newton's iteration for `⌊√n⌋`, descending from a start `≥ √n`, with explicit fuel. The
result is not trusted: `sqrtLo`/`sqrtHi` re-check it. -/
def sqrtIter (n : Nat) : Nat → Nat → Nat
  | 0, x => x
  | fuel + 1, x =>
    let y := (x + n / x) / 2
    if y < x then sqrtIter n fuel y else x

/-- A start above `√n`: `2^(⌊log₂ n⌋/2 + 1)`. -/
def sqrtStart (n : Nat) : Nat := 2 ^ (Nat.log2 n / 2 + 1)

/-- A certified lower bound for `√n`: the Newton value if `r * r ≤ n`, else `0`. -/
def sqrtLo (n : Nat) : Nat :=
  let r := sqrtIter n 64 (sqrtStart n)
  if r * r ≤ n then r else 0

/-- A certified upper bound for `√n`: the Newton value `+ 1` if `n ≤ r * r`, else `n`. -/
def sqrtHi (n : Nat) : Nat :=
  let r := sqrtIter n 64 (sqrtStart n) + 1
  if n ≤ r * r then r else n

theorem sqrtLo_mul_self_le (n : Nat) : sqrtLo n * sqrtLo n ≤ n := by
  simp only [sqrtLo]
  split_ifs with h
  · exact h
  · simp

theorem le_sqrtHi_mul_self (n : Nat) : n ≤ sqrtHi n * sqrtHi n := by
  simp only [sqrtHi]
  split_ifs with h
  · exact h
  · exact Nat.le_mul_self n

/-- `√` of a non-negative interval at scale `p`: `√(m / 2^p) = √(m · 2^p) / 2^p`. For `I.lo < 0`
the lower end is `0` (sound: `√` is non-negative). -/
def sqrtNN (p : Nat) (I : DI) : DI :=
  ⟨(sqrtLo ((imax I.lo 0).toNat * 2 ^ p) : Nat), (sqrtHi ((imax I.hi 0).toNat * 2 ^ p) : Nat)⟩

theorem mem_sqrtNN {p : Nat} {I : DI} {x : ℝ} (hx : Mem p I x) :
    Mem p (sqrtNN p I) (Real.sqrt x) := by
  unfold Mem at hx
  have h2p := twoPow_cast_pos p
  have hsq2 : (2 : ℝ) ^ p * 2 ^ p = (2 ^ p) ^ 2 := by ring
  have hcl : (((max I.lo 0).toNat : Nat) : ℝ) = max (I.lo : ℝ) 0 := by
    have hnn : (0 : Int) ≤ max I.lo 0 := le_max_right _ _
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hnn, Int.cast_max, Int.cast_zero]
  have hch : (((max I.hi 0).toNat : Nat) : ℝ) = max (I.hi : ℝ) 0 := by
    have hnn : (0 : Int) ≤ max I.hi 0 := le_max_right _ _
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hnn, Int.cast_max, Int.cast_zero]
  unfold Mem sqrtNN
  simp only [imax_eq, Int.cast_natCast]
  constructor
  · -- lower end
    set m : Nat := (max I.lo 0).toNat * 2 ^ p with hm
    have hm_le : (m : ℝ) ≤ max x 0 * (2 ^ p * 2 ^ p) := by
      rw [hm, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hcl]
      have h1 : max (I.lo : ℝ) 0 ≤ max x 0 * 2 ^ p := by
        rw [max_mul_of_nonneg _ _ h2p.le, zero_mul]
        apply max_le_max _ le_rfl
        have := hx.1; rwa [div_le_iff₀ h2p] at this
      calc max (I.lo : ℝ) 0 * 2 ^ p ≤ max x 0 * 2 ^ p * 2 ^ p :=
            mul_le_mul_of_nonneg_right h1 h2p.le
        _ = max x 0 * (2 ^ p * 2 ^ p) := by ring
    have hsq' : ((sqrtLo m : Nat) : ℝ) * (sqrtLo m : Nat) ≤ (m : ℝ) := by
      exact_mod_cast sqrtLo_mul_self_le m
    rw [div_le_iff₀ h2p]
    rcases le_or_gt x 0 with hx0 | hx0
    · have hmax : max x 0 = 0 := max_eq_right hx0
      rw [hmax, zero_mul] at hm_le
      have hm0 : (m : ℝ) = 0 := le_antisymm hm_le (by positivity)
      have h0 : ((sqrtLo m : Nat) : ℝ) * (sqrtLo m : Nat) ≤ 0 := hsq'.trans hm0.le
      have : ((sqrtLo m : Nat) : ℝ) = 0 := by nlinarith [sq_nonneg ((sqrtLo m : Nat) : ℝ)]
      rw [this]
      positivity
    · have hmax : max x 0 = x := max_eq_left hx0.le
      rw [hmax] at hm_le
      have hs : ((sqrtLo m : Nat) : ℝ) ≤ Real.sqrt (x * (2 ^ p * 2 ^ p)) := by
        rw [Real.le_sqrt (by positivity) (by positivity)]
        nlinarith
      rwa [Real.sqrt_mul hx0.le, hsq2, Real.sqrt_sq h2p.le] at hs
  · -- upper end
    set m : Nat := (max I.hi 0).toNat * 2 ^ p with hm
    have hm_ge : x * (2 ^ p * 2 ^ p) ≤ (m : ℝ) := by
      rw [hm, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hch]
      have h1 : x * 2 ^ p ≤ max (I.hi : ℝ) 0 := by
        have := hx.2
        rw [le_div_iff₀ h2p] at this
        exact this.trans (le_max_left _ _)
      calc x * (2 ^ p * 2 ^ p) = x * 2 ^ p * 2 ^ p := by ring
        _ ≤ max (I.hi : ℝ) 0 * 2 ^ p := mul_le_mul_of_nonneg_right h1 h2p.le
    have hsq' : (m : ℝ) ≤ ((sqrtHi m : Nat) : ℝ) * (sqrtHi m : Nat) := by
      exact_mod_cast le_sqrtHi_mul_self m
    rw [le_div_iff₀ h2p]
    rcases le_or_gt x 0 with hx0 | hx0
    · rw [Real.sqrt_eq_zero'.2 hx0, zero_mul]; positivity
    · have hs : Real.sqrt (x * (2 ^ p * 2 ^ p)) ≤ (sqrtHi m : Nat) := by
        rw [Real.sqrt_le_left (by positivity)]
        nlinarith
      rwa [Real.sqrt_mul hx0.le, hsq2, Real.sqrt_sq h2p.le] at hs

/-! ### `π` -/

/-- `π` at scale `p`, from Mathlib's 20-digit bounds `Real.pi_gt_d20`, `Real.pi_lt_d20`. -/
def piI (p : Nat) : DI :=
  ⟨fdiv (314159265358979323846 * twoPow p) (10 ^ 20),
   cdiv (314159265358979323847 * twoPow p) (10 ^ 20)⟩

theorem mem_piI (p : Nat) : Mem p (piI p) Real.pi := by
  have hlo := Real.pi_gt_d20
  have hhi := Real.pi_lt_d20
  have h1 := mem_ofRat p 314159265358979323846 (den := 10 ^ 20) (by positivity)
  have h2 := mem_ofRat p 314159265358979323847 (den := 10 ^ 20) (by positivity)
  unfold Mem ofRat at h1 h2
  unfold Mem piI
  simp only at h1 h2 ⊢
  push_cast at h1 h2 ⊢
  constructor
  · exact h1.1.trans (by norm_num at hlo ⊢; linarith)
  · exact le_trans (by norm_num at hhi ⊢; linarith) h2.2

end DI

end Sausage.Cert
