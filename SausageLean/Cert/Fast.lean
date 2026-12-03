module

public import SausageLean.Cert.Trig

@[expose] public section

/-!
# A cheaper verified `arccos` (and `sin/cos`) for the kernel

Faster alternatives to `sinCos` (`Trig.lean`) and to the `arccos` enclosure `M5.acosV` of the full
formalization (not part of this repository), which this file leaves unchanged.

Contents (every `mem_*` lemma has `mem_acosV`'s / `mem_sinCos`'s shape; axioms pinned under
`#guard_msgs` to `[propext, Classical.choice, Quot.sound]`, `tab_ok` to `[propext]`):

* (A) `acosChk p m sl Z y1 y2` — exactly `M5.acosV`'s verification with the two candidate
  angles passed in, so any candidate generator is sound by construction (`mem_acosChk`).
* the shift tool `shiftSC p S C t`: from enclosures `S ∋ sin y`, `C ∋ cos y` at a base point and a
  dyadic offset `t` with `|t| ≤ 1`, enclosures of `sin (y + t)`, `cos (y + t)` by the angle-addition
  formulas and Mathlib's fourth/fifth-order Taylor bounds `Real.cos_bound`
  (`|cos x − (1 − x²/2)| ≤ |x|⁴·5/96`) and `Real.sin_bound` (`|sin x − (x − x³/6)| ≤ |x|⁵/100`),
  both for `|x| ≤ 1`. No sign condition on `y` or `t`; `mem_shiftSC` has no side condition (a
  guard returns `[-1, 1]` for `|t| > 1`).
* (B) `acosFastG p sl ev Z` for any sound point evaluator `ev` of `(sin, cos)`: a table-free
  start accurate to `≤ 2.8·10⁻⁵` rad on `[-1, 1]` (floating-point sweep), one
  evaluation at the start point (the "base"), then Newton with the sine/cosine at each iterate
  obtained by rotating the base values (untrusted point arithmetic, no further evaluation) while
  the iterate stays within `2^-12` of the base (else re-base), first for `Z.hi` then for `Z.lo`
  from the first result; verification by `shiftSC` from the base: `cos (ylo) ≥ Z.hi`,
  `cos (yhi) ≤ Z.lo` with `ylo = y_hi_end − 2^-sl`, `yhi = y_lo_end + 2^-sl`, `0 ≤ ylo`,
  `yhi ≤ π`; an end outside `[0, π]` is clamped (`0` / `π.hi`), so `|z| → 1` succeeds where
  `acosV` fails. `acosFast p m sl` = `acosFastG` with `sinCos p ⟨y,y⟩ 2 m`. This replaces an
  earlier design (one `sinCos` per Newton step and the one-sided lemmas `cos (y ∓ h) ≷ cos y ∓ …`):
  the shift lemma is the two-sided generalisation of those two inequalities, and it lets the
  whole Newton run reuse one evaluation.
* (C) `tab` (404 nodes `j/64`, brackets at scale `2^64`, BST) certified by one kernel check
  `tab_ok`; `sinCosTab p X m` (interval `X`, one-run Leibniz brackets `sinU`/`cosU` for the
  offset); `sinCosPt p y` (point `y`, exact-`Int` Leibniz brackets `sinPt`/`cosPt`, the fastest);
  `acosFast'` (`acosFastG` with `sinCosTab`) and `acosFastPt`
  (`acosFastG` with `sinCosPt`, the fastest `arccos` here).

**Measured** (`decide +kernel`, toolchain v4.35.0-rc3; kernel time from Lean's
profiler — the cumulative `type checking took` over N theorems of the file, which excludes the
import baseline and the per-theorem elaboration overhead of ≈ 5 ms that a wall-minus-import
number includes; N = 100 theorems per number, two runs each, on a lightly loaded
machine; inputs `z = 0.62` = `⟨174514457413109, 174514513708104⟩` (+k·1000),
`z = 0.9999` (same width), `y = 0.9 rad` point; on the same machine
under heavy load every number moves by up to 2× and the ratios hold), ms per call:

| what (p = 48) | ms |
|---|---|
| `M5.acosV 48 3 30` (z = 0.62) | 97–99 |
| `acosChk 48 3 30` (two `cosAnti`, candidates given) | 15–16 |
| `acosFast 48 3 30` / `48 3 24` / `48 3 24` at z = 0.9999 | 16 / 17–20 / 17 |
| `acosFast' 48 2 30` / `48 2 24` / at z = 0.9999 | 15 / 14 / 14–15 |
| `acosFastPt 48 30` / `48 24` / `48 24` at z = 0.9999 | **10 / 10 / 11** |
| `sinCos 48 · 2 3` (point, both outputs) | 7.6–8.4 |
| `sinCosTab 48 · 2` (point, both outputs) | 5.1 |
| `sinCosPt 48 ·` | **2.0** |
| wide `X` (`2^-8` at 0.9 rad): `sinCos` / `sinCosTab`, raw under heavy load (†) | 18–19 / 10–11 |

(†) same run, points: `sinCos` 25–28, `sinCosTab` 19, `sinCosPt` 8 — i.e. ≈ 3.3× the quiet values.

Newton work (`acosRun`'s counters, `#eval`): One evaluation per `arccos` on a 41-point sweep of
`z ∈ [-1, 1]` (two at `z = -1`, a re-base); steps (run for `Z.hi`, total incl. `Z.lo`): z = 0.62
`(2, 4)`, z = 0.9999 `(1, 4)`, sweep `(1–3, 2–4)`. Of `acosFastPt`'s ≈ 10 ms, the evaluation is
≈ 2 ms; the start, Newton steps and the two `shiftSC` verifications are the rest. One
measurement under load attributed ≈ 3 ms to the final verification assembly, against ≈ 0.75 ms
for the same verification on literal inputs; the difference is unexplained.
-/

namespace Sausage.Cert.Fast

open Sausage.Cert Sausage.Cert.DI

/-! ### (A) `acosChk`: `acosV`'s verification with the candidates passed in -/

/-- `acosV`'s verification step on caller-supplied candidates: `y1` (for `arccos Z.hi`, the lower
end) and `y2` (for `arccos Z.lo`, the upper end); slack `2^(p − sl)` outward, then the checks
`cos yhi ≤ Z.lo`, `Z.hi ≤ cos ylo` with the interval `cos` (`cosAnti`, decreasing on `[0, π]`) and
`0 ≤ ylo ≤ π`, `0 ≤ yhi ≤ π`. -/
def acosChk (p m sl : Nat) (Z : DI) (y1 y2 : Int) : DI × Bool :=
  let s := twoPow (p - sl)
  let ylo := y1 - s
  let yhi := y2 + s
  let clo := cosAnti p ⟨yhi, yhi⟩ 2 m
  let chi := cosAnti p ⟨ylo, ylo⟩ 2 m
  (⟨ylo, yhi⟩, ile 0 ylo && ile ylo (piI p).lo && ile 0 yhi && ile yhi (piI p).lo &&
    ile clo.hi Z.lo && ile Z.hi chi.lo)

/-- The arccos sandwich from the two checked ends: if `ylo, yhi ∈ [0, π]` (as reals) and
`z ≤ cos ylo`, `cos yhi ≤ z`, then `ylo ≤ arccos z ≤ yhi`. -/
theorem arccos_mem_of_cos {ylo yhi z : ℝ} (h0 : 0 ≤ ylo) (h1 : ylo ≤ Real.pi) (h2 : 0 ≤ yhi)
    (h3 : yhi ≤ Real.pi) (hB : z ≤ Real.cos ylo) (hA : Real.cos yhi ≤ z) :
    ylo ≤ Real.arccos z ∧ Real.arccos z ≤ yhi := by
  constructor
  · calc ylo = Real.arccos (Real.cos ylo) := (Real.arccos_cos h0 h1).symm
      _ ≤ Real.arccos z := Real.arccos_le_arccos hB
  · calc Real.arccos z ≤ Real.arccos (Real.cos yhi) := Real.arccos_le_arccos hA
      _ = yhi := Real.arccos_cos h2 h3

/-- `ile 0 a` as a real inequality at scale `p`. -/
theorem nonneg_of_ile {p : Nat} {a : Int} (h : ile 0 a = true) : (0 : ℝ) ≤ (a : ℝ) / 2 ^ p :=
  div_nonneg (by exact_mod_cast (ile_iff _ _).1 h) (twoPow_cast_pos p).le

/-- `ile a π.lo` as `a / 2^p ≤ π`. -/
theorem le_pi_of_ile {p : Nat} {a : Int} (h : ile a (piI p).lo = true) :
    (a : ℝ) / 2 ^ p ≤ Real.pi := by
  have : (a : ℝ) / 2 ^ p ≤ ((piI p).lo : ℝ) / 2 ^ p :=
    div_le_div_of_nonneg_right (by exact_mod_cast (ile_iff _ _).1 h) (twoPow_cast_pos p).le
  exact this.trans (mem_piI p).1

theorem mem_acosChk {p m sl : Nat} {Z : DI} {z : ℝ} {y1 y2 : Int} (hZ : Mem p Z z)
    (hg : (acosChk p m sl Z y1 y2).2 = true) :
    Mem p (acosChk p m sl Z y1 y2).1 (Real.arccos z) := by
  unfold acosChk at hg ⊢
  simp only [Bool.and_eq_true] at hg
  obtain ⟨⟨⟨⟨⟨h0, hloπ⟩, hhi0⟩, hπ⟩, hclo⟩, hchi⟩ := hg
  set s := twoPow (p - sl)
  have hc1 := mem_cosAnti (m := m) (mem_point (p := p) (y2 + s)) 2
  have hc2 := mem_cosAnti (m := m) (mem_point (p := p) (y1 - s)) 2
  have hA : Real.cos (((y2 + s : Int) : ℝ) / 2 ^ p) ≤ z :=
    hc1.le_of_hi_le hZ ((ile_iff _ _).1 hclo)
  have hB : z ≤ Real.cos (((y1 - s : Int) : ℝ) / 2 ^ p) :=
    hZ.le_of_hi_le hc2 ((ile_iff _ _).1 hchi)
  exact arccos_mem_of_cos (nonneg_of_ile h0) (le_pi_of_ile hloπ) (nonneg_of_ile hhi0)
    (le_pi_of_ile hπ) hB hA

/-- info: 'Sausage.Cert.Fast.mem_acosChk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mem_acosChk

/-! ### The shift tool: `(sin, cos)` at `y + t` from enclosures at `y`

Mathlib (at the pinned version, `Mathlib/Analysis/Complex/Trigonometric.lean`, `namespace Real`):
`Real.cos_bound {x : ℝ} (hx : |x| ≤ 1) : |cos x - (1 - x ^ 2 / 2)| ≤ |x| ^ 4 * (5 / 96)` and
`Real.sin_bound {x : ℝ} (hx : |x| ≤ 1) : |sin x - (x - x ^ 3 / 6)| ≤ |x| ^ 5 / 100`.
For a dyadic point `t` (scale `p`, `x = t / 2^p`) the brackets are evaluated exactly in `Int`
over a common denominator and rounded outward once. At `|x| ≤ 2^-12` the `cos` remainder is
`≤ 0.05` ulp at `p = 48`. -/

/-- A pair of numerators over one denominator, rounded outward to scale `p`. -/
theorem mem_of_num {p : Nat} {nl nh d : Int} (hd : 0 < d) {x : ℝ}
    (hl : (nl : ℝ) / d / 2 ^ p ≤ x) (hh : x ≤ (nh : ℝ) / d / 2 ^ p) :
    Mem p ⟨fdiv nl d, cdiv nh d⟩ x := by
  have h2p := twoPow_cast_pos p
  constructor
  · exact (div_le_div_of_nonneg_right (fdiv_le hd) h2p.le).trans hl
  · exact hh.trans (div_le_div_of_nonneg_right (le_cdiv hd) h2p.le)

/-- `cos (t / 2^p)` for a dyadic point `t` with `|t| ≤ 2^p`: `1 − x²/2 ∓ 5x⁴/96`. -/
def cosT (p : Nat) (t : Int) : DI :=
  if t.natAbs ≤ 2 ^ p then
    let t2 := t * t
    let a := isub (96 * twoPow (4 * p)) (48 * t2 * twoPow (2 * p))
    let e := 5 * (t2 * t2)
    let d := 96 * twoPow (3 * p)
    ⟨fdiv (isub a e) d, cdiv (a + e) d⟩
  else ⟨-twoPow p, twoPow p⟩

/-- `sin (t / 2^p)` for a dyadic point `t` with `|t| ≤ 2^p`: `x − x³/6 ∓ |x|⁵/100`. -/
def sinT (p : Nat) (t : Int) : DI :=
  if t.natAbs ≤ 2 ^ p then
    let t2 := t * t
    let a := isub (600 * t * twoPow (4 * p)) (100 * (t2 * t) * twoPow (2 * p))
    let e := 6 * ((t.natAbs : Int) * (t2 * t2))
    let d := 600 * twoPow (4 * p)
    ⟨fdiv (isub a e) d, cdiv (a + e) d⟩
  else ⟨-twoPow p, twoPow p⟩

theorem abs_div_le_one {p : Nat} {t : Int} (h : t.natAbs ≤ 2 ^ p) :
    |(t : ℝ) / 2 ^ p| ≤ 1 := by
  have h2p := twoPow_cast_pos p
  rw [abs_div, abs_of_pos h2p, div_le_one h2p]
  have : ((t.natAbs : ℕ) : ℝ) ≤ ((2 ^ p : ℕ) : ℝ) := by exact_mod_cast h
  rw [Nat.cast_natAbs, Int.cast_abs] at this
  simpa using this

theorem mem_cosT (p : Nat) (t : Int) : Mem p (cosT p t) (Real.cos ((t : ℝ) / 2 ^ p)) := by
  unfold cosT
  split_ifs with h
  · set x : ℝ := (t : ℝ) / 2 ^ p with hx
    have hb := Real.cos_bound (abs_div_le_one h)
    rw [← hx] at hb
    have h4 : |x| ^ 4 = x ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]
    rw [h4] at hb
    obtain ⟨hb1, hb2⟩ := abs_le.1 hb
    have h2p := twoPow_cast_pos p
    have hd : (0 : Int) < 96 * twoPow (3 * p) := by have := twoPow_pos (3 * p); omega
    refine mem_of_num hd ?_ ?_
    · have : ((isub (isub (96 * twoPow (4 * p)) (48 * (t * t) * twoPow (2 * p)))
          (5 * (t * t * (t * t))) : Int) : ℝ) / ((96 * twoPow (3 * p) : Int) : ℝ) / 2 ^ p =
          1 - x ^ 2 / 2 - x ^ 4 * (5 / 96) := by
        simp only [isub_eq]
        push_cast
        simp only [twoPow_cast]
        rw [hx]
        field_simp
        ring
      rw [this]; linarith
    · have : ((isub (96 * twoPow (4 * p)) (48 * (t * t) * twoPow (2 * p)) +
          5 * (t * t * (t * t)) : Int) : ℝ) / ((96 * twoPow (3 * p) : Int) : ℝ) / 2 ^ p =
          1 - x ^ 2 / 2 + x ^ 4 * (5 / 96) := by
        simp only [isub_eq]
        push_cast
        simp only [twoPow_cast]
        rw [hx]
        field_simp
        ring
      rw [this]; linarith
  · exact mem_trivial_unit p (Real.neg_one_le_cos _) (Real.cos_le_one _)

theorem mem_sinT (p : Nat) (t : Int) : Mem p (sinT p t) (Real.sin ((t : ℝ) / 2 ^ p)) := by
  unfold sinT
  split_ifs with h
  · set x : ℝ := (t : ℝ) / 2 ^ p with hx
    have hb := Real.sin_bound (abs_div_le_one h)
    rw [← hx] at hb
    obtain ⟨hb1, hb2⟩ := abs_le.1 hb
    have h2p := twoPow_cast_pos p
    have hd : (0 : Int) < 600 * twoPow (4 * p) := by have := twoPow_pos (4 * p); omega
    have hax : |x| = |(t : ℝ)| / 2 ^ p := by rw [hx, abs_div, abs_of_pos h2p]
    refine mem_of_num hd ?_ ?_
    · have : ((isub (isub (600 * t * twoPow (4 * p)) (100 * (t * t * t) * twoPow (2 * p)))
          (6 * ((t.natAbs : Int) * (t * t * (t * t)))) : Int) : ℝ) /
          ((600 * twoPow (4 * p) : Int) : ℝ) / 2 ^ p = x - x ^ 3 / 6 - |x| ^ 5 / 100 := by
        simp only [isub_eq]
        push_cast
        simp only [twoPow_cast]
        rw [hax, hx]
        field_simp
        rw [show |(t : ℝ)| ^ 5 = |(t : ℝ)| * (t ^ 2) ^ 2 by
          rw [← sq_abs (t : ℝ)]; ring]
        ring
      rw [this]; linarith
    · have : ((isub (600 * t * twoPow (4 * p)) (100 * (t * t * t) * twoPow (2 * p)) +
          6 * ((t.natAbs : Int) * (t * t * (t * t))) : Int) : ℝ) /
          ((600 * twoPow (4 * p) : Int) : ℝ) / 2 ^ p = x - x ^ 3 / 6 + |x| ^ 5 / 100 := by
        simp only [isub_eq]
        push_cast
        simp only [twoPow_cast]
        rw [hax, hx]
        field_simp
        rw [show |(t : ℝ)| ^ 5 = |(t : ℝ)| * (t ^ 2) ^ 2 by
          rw [← sq_abs (t : ℝ)]; ring]
        ring
      rw [this]; linarith
  · exact mem_trivial_unit p (Real.neg_one_le_sin _) (Real.sin_le_one _)

/-- **The shift.** From `S ∋ sin y`, `C ∋ cos y`: `(sin (y + t/2^p), cos (y + t/2^p))` by
`Real.sin_add`, `Real.cos_add` in interval arithmetic. -/
def shiftSC (p : Nat) (S C : DI) (t : Int) : DI × DI :=
  let st := sinT p t
  let ct := cosT p t
  (add (mul p S ct) (mul p C st), sub (mul p C ct) (mul p S st))

theorem mem_shiftSC {p : Nat} {S C : DI} {y : ℝ} (hS : Mem p S (Real.sin y))
    (hC : Mem p C (Real.cos y)) (t : Int) :
    Mem p (shiftSC p S C t).1 (Real.sin (y + (t : ℝ) / 2 ^ p)) ∧
      Mem p (shiftSC p S C t).2 (Real.cos (y + (t : ℝ) / 2 ^ p)) := by
  have hs := mem_sinT p t
  have hc := mem_cosT p t
  refine ⟨?_, ?_⟩
  · rw [Real.sin_add]; exact mem_add (mem_mul hS hc) (mem_mul hC hs)
  · rw [Real.cos_add]; exact mem_sub (mem_mul hC hc) (mem_mul hS hs)

/-- info: 'Sausage.Cert.Fast.mem_shiftSC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mem_shiftSC

/-! ### (B) `acosFast`

Everything up to the verification is untrusted (a candidate generator); soundness rests on
`mem_shiftSC` and on the invariant that the Newton state's `sc` encloses `(sin, cos)` of its
`base` (`NS.Good`, established by `mem_sinCos` at every re-base). -/

/-- Horner for a polynomial with rational coefficients `num_k / den_k` at scale `p`, in a
variable `u` at scale `p` (untrusted). -/
def hornerQ (P u : Int) : List (Int × Int) → Int
  | [] => 0
  | (n, d) :: cs => n * P / d + u * hornerQ P u cs / P

/-- A start for `arccos z` (`z` at scale `p`), untrusted, accurate to `2.8·10⁻⁵` rad on
`[-1, 1]` (20 000-point floating-point sweep, break 0.5, five terms each):
`|z| ≤ 1/2`: `π/2 − Σ_{k<5} (2k)!/(4^k k!² (2k+1)) z^{2k+1}`;
`|z| > 1/2`: `√(2w) Σ_{k<5} (2k)!/(8^k k!² (2k+1)) w^k` with `w = 1 − |z|`, reflected for
`z < 0` (`π − ·`). -/
def acosStart (p : Nat) (z : Int) : Int :=
  let P := twoPow p
  if 2 * z.natAbs ≤ 2 ^ p then
    let u := z * z / P
    let q := hornerQ P u [(1, 1), (1, 6), (3, 40), (5, 112), (35, 1152)]
    isub ((piI p).lo / 2) (z * q / P)
  else
    let w := (isub P (z.natAbs : Int)).toNat
    let n := 2 * w * 2 ^ p
    let r : Int := (sqrtIter n 64 (sqrtStart n) : Nat)
    let q := hornerQ P (w : Int) [(1, 1), (1, 12), (3, 160), (5, 896), (35, 18432)]
    let v := r * q / P
    if ile 0 z then v else isub (piI p).lo v

/-- Untrusted point rotation: `(sin, cos)` at `y + t` from point values `(sb, cb)` at `y`, with
`cos t ≈ 1 − t²/2 + t⁴/24`, `sin t ≈ t − t³/6` (all at scale `p`). -/
def rot (p : Nat) (sb cb t : Int) : Int × Int :=
  let P := twoPow p
  let t2 := t * t / P
  let ct := isub P (t2 / 2) + t2 * t2 / (24 * P)
  let st := isub t (t * t2 / (6 * P))
  ((sb * ct + cb * st) / P, isub (cb * ct) (sb * st) / P)

/-- Newton state: the `base` point where `sc` was evaluated (by the caller's `(sin, cos)`
evaluator), the current iterate `y`, and counters (Newton steps taken, evaluations). -/
structure NS where
  base : Int
  sc : DI × DI
  y : Int
  steps : Nat
  evals : Nat

/-- The soundness invariant: `sc` encloses `(sin, cos)` at `base`. -/
def NS.Good (p : Nat) (s : NS) : Prop :=
  Mem p s.sc.1 (Real.sin ((s.base : ℝ) / 2 ^ p)) ∧ Mem p s.sc.2 (Real.cos ((s.base : ℝ) / 2 ^ p))

/-- A sound point evaluator of `(sin, cos)` at scale `p`. -/
def EvGood (p : Nat) (ev : Int → DI × DI) : Prop :=
  ∀ y : Int, Mem p (ev y).1 (Real.sin ((y : ℝ) / 2 ^ p)) ∧
    Mem p (ev y).2 (Real.cos ((y : ℝ) / 2 ^ p))

/-- A fresh base at `y` (one evaluation). -/
def NS.rebase (ev : Int → DI × DI) (s : NS) : NS :=
  ⟨s.y, ev s.y, s.y, s.steps, s.evals + 1⟩

/-- Newton for `cos y = z`: while `|y − base| ≤ R` the sine/cosine at `y` come from `rot` of the
base values (no evaluation); otherwise re-base. Stops after a step `|δ| ≤ tol` (returning the
updated iterate) or when the fuel runs out. -/
def nwt (p : Nat) (ev : Int → DI × DI) (z : Int) (R tol : Nat) : Nat → NS → NS
  | 0, s => s
  | f + 1, s =>
    let d := isub s.y s.base
    if d.natAbs ≤ R then
      let sc := rot p s.sc.1.lo s.sc.2.lo d
      if ile sc.1 0 then s
      else
        let δ := fdiv (isub sc.2 z * twoPow p) sc.1
        if δ.natAbs ≤ tol then ⟨s.base, s.sc, s.y + δ, s.steps + 1, s.evals⟩
        else nwt p ev z R tol f ⟨s.base, s.sc, s.y + δ, s.steps + 1, s.evals⟩
    else nwt p ev z R tol f (s.rebase ev)

theorem nwt_good {p : Nat} {ev : Int → DI × DI} (hev : EvGood p ev) {z : Int} {R tol : Nat}
    (f : Nat) : ∀ s : NS, s.Good p → (nwt p ev z R tol f s).Good p := by
  induction f with
  | zero => intro s hs; simpa [nwt] using hs
  | succ f ih =>
    intro s hs
    simp only [nwt]
    split_ifs
    · exact hs
    · exact hs
    · exact ih _ hs
    · exact ih _ (hev s.y)

/-- The two Newton runs: `Z.hi` from `acosStart`, then `Z.lo` from the first result (same base
unless it drifts beyond `R = 2^(p−12)`); step tolerance `2^(p − sl − 4)`, fuel 8 each. Only the
bases matter for soundness (`acosRun_good`); the iterates are candidates. -/
def acosRun (p sl : Nat) (ev : Int → DI × DI) (Z : DI) : NS × NS :=
  let R := 2 ^ (p - 12)
  let tol := 2 ^ (p - sl - 4)
  let y0 := acosStart p Z.hi
  let s0 : NS := ⟨y0, ev y0, y0, 0, 1⟩
  let s1 := nwt p ev Z.hi R tol 8 s0
  -- the second run starts from the first result, unless that is stuck at `0` (`Z.hi ≥ 1`:
  -- `sin 0 = 0` stops Newton), where it restarts from `acosStart p Z.lo`
  let s1' : NS := if ile s1.y 0 then ⟨s1.base, s1.sc, acosStart p Z.lo, s1.steps, s1.evals⟩
    else s1
  let s2 := nwt p ev Z.lo R tol 8 s1'
  (s1, s2)

/-- The verified `arccos` enclosure for any sound point evaluator `ev`: `[y₁ − 2^(p−sl),
y₂ + 2^(p−sl)]` with `y₁ ≈ arccos Z.hi`, `y₂ ≈ arccos Z.lo` from `acosRun`, verified by
`shiftSC` from each run's base: `Z.hi ≤ cos ylo` with `0 ≤ ylo ≤ π`, `cos yhi ≤ Z.lo` with
`0 ≤ yhi ≤ π`. An end that falls outside `[0, π]` is clamped instead (`0`, resp. `π.hi`:
`0 ≤ arccos ≤ π` holds for every real argument), so `|z| → 1` succeeds where `acosV` fails. -/
def acosFastG (p sl : Nat) (ev : Int → DI × DI) (Z : DI) : DI × Bool :=
  let r := acosRun p sl ev Z
  let s1 := r.1
  let s2 := r.2
  let h := twoPow (p - sl)
  let ylo := isub s1.y h
  let yhi := s2.y + h
  let pl := (piI p).lo
  -- lower end: `ylo` verified, or `0` when `ylo < 0` (`arccos ≥ 0` needs no check)
  let lo := if ile 0 ylo then ylo else 0
  let okLo := if ile 0 ylo then
      ile ylo pl && ile Z.hi (shiftSC p s1.sc.1 s1.sc.2 (isub ylo s1.base)).2.lo
    else true
  -- upper end: `yhi` verified, or `π.hi` when `yhi > π.lo` (`arccos ≤ π` needs no check)
  let hi := if ile yhi pl then yhi else (piI p).hi
  let okHi := if ile yhi pl then
      ile 0 yhi && ile (shiftSC p s2.sc.1 s2.sc.2 (isub yhi s2.base)).2.hi Z.lo
    else true
  (⟨lo, hi⟩, okLo && okHi)

theorem acosRun_good {p : Nat} (sl : Nat) {ev : Int → DI × DI} (hev : EvGood p ev) (Z : DI) :
    (acosRun p sl ev Z).1.Good p ∧ (acosRun p sl ev Z).2.Good p := by
  have h0 : NS.Good p ⟨acosStart p Z.hi, ev (acosStart p Z.hi), acosStart p Z.hi, 0, 1⟩ :=
    hev _
  have h1 := nwt_good hev (z := Z.hi) (R := 2 ^ (p - 12)) (tol := 2 ^ (p - sl - 4)) 8 _ h0
  refine ⟨h1, nwt_good hev 8 _ ?_⟩
  split_ifs
  · exact h1
  · exact h1

/-- `cos` at the point `a` from a good state, through the shift by `a − base`. -/
theorem mem_cos_of_good {p : Nat} {s : NS} (hs : s.Good p) (a : Int) :
    Mem p (shiftSC p s.sc.1 s.sc.2 (isub a s.base)).2 (Real.cos ((a : ℝ) / 2 ^ p)) := by
  have h := (mem_shiftSC hs.1 hs.2 (isub a s.base)).2
  have e : ((s.base : Int) : ℝ) / 2 ^ p + ((isub a s.base : Int) : ℝ) / 2 ^ p =
      (a : ℝ) / 2 ^ p := by
    rw [isub_eq, Int.cast_sub, sub_div, add_sub_cancel]
  rwa [e] at h

theorem mem_acosFastG {p sl : Nat} {ev : Int → DI × DI} (hev : EvGood p ev) {Z : DI} {z : ℝ}
    (hZ : Mem p Z z) (hg : (acosFastG p sl ev Z).2 = true) :
    Mem p (acosFastG p sl ev Z).1 (Real.arccos z) := by
  obtain ⟨g1, g2⟩ := acosRun_good sl hev Z
  unfold acosFastG at hg ⊢
  simp only [Bool.and_eq_true] at hg
  obtain ⟨hgl, hgh⟩ := hg
  constructor
  · dsimp only
    split_ifs at hgl ⊢ with h0
    · simp only [Bool.and_eq_true] at hgl
      obtain ⟨hloπ, hchi⟩ := hgl
      have hc2 := mem_cos_of_good g1 (isub (acosRun p sl ev Z).1.y (twoPow (p - sl)))
      have hB := hZ.le_of_hi_le hc2 ((ile_iff _ _).1 hchi)
      calc _ = Real.arccos (Real.cos (((isub (acosRun p sl ev Z).1.y (twoPow (p - sl)) : Int) :
            ℝ) / 2 ^ p)) := (Real.arccos_cos (nonneg_of_ile h0) (le_pi_of_ile hloπ)).symm
        _ ≤ Real.arccos z := Real.arccos_le_arccos hB
    · simpa using Real.arccos_nonneg z
  · dsimp only
    split_ifs at hgh ⊢ with hπ
    · simp only [Bool.and_eq_true] at hgh
      obtain ⟨hhi0, hclo⟩ := hgh
      have hc1 := mem_cos_of_good g2 ((acosRun p sl ev Z).2.y + twoPow (p - sl))
      have hA := hc1.le_of_hi_le hZ ((ile_iff _ _).1 hclo)
      calc Real.arccos z ≤ Real.arccos (Real.cos ((((acosRun p sl ev Z).2.y + twoPow (p - sl) :
            Int) : ℝ) / 2 ^ p)) := Real.arccos_le_arccos hA
        _ = _ := Real.arccos_cos (nonneg_of_ile hhi0) (le_pi_of_ile hπ)
    · exact (Real.arccos_le_pi z).trans (mem_piI p).2

/-- **`acosFast`** — `acosFastG` with `sinCos p ⟨y, y⟩ 2 m` as the evaluator (`m` term pairs, as
`acosV`'s `m`). Typically one `sinCos` per call (the `evals` counter of `acosRun`). -/
def acosFast (p m sl : Nat) (Z : DI) : DI × Bool :=
  acosFastG p sl (fun y => sinCos p ⟨y, y⟩ 2 m) Z

theorem evGood_sinCos (p m : Nat) : EvGood p (fun y => sinCos p ⟨y, y⟩ 2 m) :=
  fun y => mem_sinCos (mem_point (p := p) y) 2 m

theorem mem_acosFast {p m sl : Nat} {Z : DI} {z : ℝ} (hZ : Mem p Z z)
    (hg : (acosFast p m sl Z).2 = true) : Mem p (acosFast p m sl Z).1 (Real.arccos z) :=
  mem_acosFastG (evGood_sinCos p m) hZ hg

/-- info: 'Sausage.Cert.Fast.mem_acosFast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mem_acosFast

/-! ### (C) `sinCosTab`: a kernel-checked table of `(sin, cos)(j/64)` plus angle addition

The table holds, for `j = 0, …, 403` (`403/64 > 2π`), brackets of `sin (j/64)`, `cos (j/64)` at
scale `2^64`, as a balanced binary search tree on `j` (kernel lookup `O(log n)`). It is trusted
only through one kernel check, `tab_ok`: every entry contains `sinCos 64 ⟨j·2^58, j·2^58⟩ 3 6`
(so `mem_sinCos` gives the real bracket). Generator: with
`mpmath` at 60 digits,
`lo = ⌊sin(j/64)·2^64⌋ − 1024`, `hi = ⌈sin(j/64)·2^64⌉ + 1024`, likewise for `cos`; a node is
`(.node left j sinLo sinHi cosLo cosHi right)`, negative values written as `.negSucc` so the
kernel never negates a literal. Measured `sinCos 64 · 3 6` errors are ≤ 175 units of `2^-64`,
so the `1024` slack is ample; `tab_ok` would fail otherwise. -/

/-- One table entry: node index `j` (angle `j/64`) and the brackets at scale `2^64`. -/
structure Ent where
  j : Nat
  sl : Int
  sh : Int
  cl : Int
  ch : Int

inductive Tab where
  | nil : Tab
  | node : Tab → Nat → Int → Int → Int → Int → Tab → Tab

/-- BST lookup by node index. Soundness does not depend on the tree being a search tree: any
entry returned is a checked one, and the caller uses the returned `j`. -/
def Tab.find (i : Nat) : Tab → Option Ent
  | .nil => none
  | .node l j a b c d r =>
    if i < j then l.find i else if j < i then r.find i else some ⟨j, a, b, c, d⟩

/-- One entry against `sinCos` at scale 64 (`k = 3` halvings, `mT` term pairs). -/
def entOK (mT : Nat) (e : Ent) : Bool :=
  let n : Int := (e.j : Int) * twoPow 58
  let sc := sinCos 64 ⟨n, n⟩ 3 mT
  ile e.sl sc.1.lo && ile sc.1.hi e.sh && ile e.cl sc.2.lo && ile sc.2.hi e.ch

def checkTab (mT : Nat) : Tab → Bool
  | .nil => true
  | .node l j a b c d r => entOK mT ⟨j, a, b, c, d⟩ && checkTab mT l && checkTab mT r

/-- What a checked entry means. -/
def Ent.Good (e : Ent) : Prop :=
  Mem 64 ⟨e.sl, e.sh⟩ (Real.sin ((e.j : ℝ) / 64)) ∧ Mem 64 ⟨e.cl, e.ch⟩ (Real.cos ((e.j : ℝ) / 64))

theorem mem_widen {p : Nat} {I : DI} {x : ℝ} (h : Mem p I x) {a b : Int} (ha : a ≤ I.lo)
    (hb : I.hi ≤ b) : Mem p ⟨a, b⟩ x := by
  have h2p := twoPow_cast_pos p
  exact ⟨(div_le_div_of_nonneg_right (by exact_mod_cast ha) h2p.le).trans h.1,
    h.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast hb) h2p.le)⟩

theorem entOK_good {mT : Nat} {e : Ent} (h : entOK mT e = true) : e.Good := by
  unfold entOK at h
  simp only [Bool.and_eq_true, ile_iff] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have hsc := mem_sinCos (mem_point (p := 64) ((e.j : Int) * twoPow 58)) 3 mT
  have hj : (((e.j : Int) * twoPow 58 : Int) : ℝ) / 2 ^ 64 = (e.j : ℝ) / 64 := by
    push_cast; rw [twoPow_cast]; norm_num; ring
  rw [hj] at hsc
  exact ⟨mem_widen hsc.1 h1 h2, mem_widen hsc.2 h3 h4⟩

theorem find_good {mT : Nat} {i : Nat} (t : Tab) :
    checkTab mT t = true → ∀ e, t.find i = some e → e.Good := by
  induction t with
  | nil => intro _ e he; simp [Tab.find] at he
  | node l j a b c d r ihl ihr =>
    intro h e he
    simp only [checkTab, Bool.and_eq_true] at h
    obtain ⟨⟨h0, hl⟩, hr⟩ := h
    simp only [Tab.find] at he
    split_ifs at he
    · exact ihl hl e he
    · exact ihr hr e he
    · cases he; exact entOK_good h0

def tab : Tab :=
  (.node
    (.node
     (.node
      (.node
       (.node
        (.node
         (.node
          (.node
           .nil
           0 (.negSucc 1023) (.ofNat 1024)
           (.ofNat 18446744073709550592) (.ofNat 18446744073709552640)
           (.node
            .nil
            1 (.ofNat 288218648170845853) (.ofNat 288218648170847902)
            (.ofNat 18444492319708477009) (.ofNat 18444492319708479058)
            .nil))
          2 (.ofNat 576366931892377507) (.ofNat 576366931892379556)
          (.ofNat 18437737607438700937) (.ofNat 18437737607438702986)
          (.node
           .nil
           3 (.ofNat 864374503893749844) (.ofNat 864374503893751893)
           (.ofNat 18426481585966346868) (.ofNat 18426481585966348917)
           (.node
            .nil
            4 (.ofNat 1152171051256867162) (.ofNat 1152171051256869211)
            (.ofNat 18410727003287623269) (.ofNat 18410727003287625318)
            .nil)))
         5 (.ofNat 1439686312582272667) (.ofNat 1439686312582274716)
         (.ofNat 18390477705657938714) (.ofNat 18390477705657940763)
         (.node
          (.node
           .nil
           6 (.ofNat 1726850095142461466) (.ofNat 1726850095142463515)
           (.ofNat 18365738636652893795) (.ofNat 18365738636652895844)
           (.node
            .nil
            7 (.ofNat 2013592292018428282) (.ofNat 2013592292018430331)
            (.ofNat 18336515835961378037) (.ofNat 18336515835961380086)
            .nil))
          8 (.ofNat 2299842899215266250) (.ofNat 2299842899215268299)
          (.ofNat 18302816437911066477) (.ofNat 18302816437911068526)
          (.node
           .nil
           9 (.ofNat 2585532032752638280) (.ofNat 2585532032752640329)
           (.ofNat 18264648669726675883) (.ofNat 18264648669726677932)
           (.node
            .nil
            10 (.ofNat 2870589945725948579) (.ofNat 2870589945725950628)
            (.ofNat 18222021849521405835) (.ofNat 18222021849521407884)
            .nil))))
        11 (.ofNat 3154947045334049096) (.ofNat 3154947045334051145)
        (.ofNat 18174946384022055027) (.ofNat 18174946384022057076)
        (.node
         (.node
          (.node
           .nil
           12 (.ofNat 3438533909869323819) (.ofNat 3438533909869325868)
           (.ofNat 18123433766028368172) (.ofNat 18123433766028370221)
           (.node
            .nil
            13 (.ofNat 3721281305666003047) (.ofNat 3721281305666005096)
            (.ofNat 18067496571607233777) (.ofNat 18067496571607235826)
            .nil))
          14 (.ofNat 4003120204002569934) (.ofNat 4003120204002571983)
          (.ofNat 18007148457022417775) (.ofNat 18007148457022419824)
          (.node
           .nil
           15 (.ofNat 4283981797954132838) (.ofNat 4283981797954134887)
           (.ofNat 17942404155400582585) (.ofNat 17942404155400584634)
           (.node
            .nil
            16 (.ofNat 4563797519190649205) (.ofNat 4563797519190651254)
            (.ofNat 17873279473134405543) (.ofNat 17873279473134407592)
            .nil)))
         17 (.ofNat 4842499054716899936) (.ofNat 4842499054716901985)
         (.ofNat 17799791286023674824) (.ofNat 17799791286023676873)
         (.node
          (.node
           .nil
           18 (.ofNat 5120018363550127430) (.ofNat 5120018363550129479)
           (.ofNat 17721957535155304954) (.ofNat 17721957535155307003)
           (.node
            .nil
            19 (.ofNat 5396287693331265674) (.ofNat 5396287693331267723)
            (.ofNat 17639797222523277755) (.ofNat 17639797222523279804)
            .nil))
          20 (.ofNat 5671239596865707010) (.ofNat 5671239596865709059)
          (.ofNat 17553330406389578039) (.ofNat 17553330406389580088)
          (.node
           (.node
            .nil
            21 (.ofNat 5944806948589567362) (.ofNat 5944806948589569411)
            (.ofNat 17462578196387256622) (.ofNat 17462578196387258671)
            .nil)
           22 (.ofNat 6216922960957429950) (.ofNat 6216922960957431999)
           (.ofNat 17367562748366816166) (.ofNat 17367562748366818215)
           (.node
            .nil
            23 (.ofNat 6487521200747566631) (.ofNat 6487521200747568680)
            (.ofNat 17268307258987178042) (.ofNat 17268307258987180091)
            .nil)))))
       24 (.ofNat 6756535605280656200) (.ofNat 6756535605280658249)
       (.ofNat 17164835960052550738) (.ofNat 17164835960052552787)
       (.node
        (.node
         (.node
          (.node
           .nil
           25 (.ofNat 7023900498548040074) (.ofNat 7023900498548042123)
           (.ofNat 17057174112596582398) (.ofNat 17057174112596584447)
           (.node
            .nil
            26 (.ofNat 7289550607245577878) (.ofNat 7289550607245579927)
            (.ofNat 16945348000715241747) (.ofNat 16945348000715243796)
            .nil))
          27 (.ofNat 7553421076709188503) (.ofNat 7553421076709190552)
          (.ofNat 16829384925149933030) (.ofNat 16829384925149935079)
          (.node
           .nil
           28 (.ofNat 7815447486748186193) (.ofNat 7815447486748188242)
           (.ofNat 16709313196622411542) (.ofNat 16709313196622413591)
           (.node
            .nil
            29 (.ofNat 8075565867372546188) (.ofNat 8075565867372548237)
            (.ofNat 16585162128923126951) (.ofNat 16585162128923129000)
            .nil)))
         30 (.ofNat 8333712714410260328) (.ofNat 8333712714410262377)
         (.ofNat 16456962031754681771) (.ofNat 16456962031754683820)
         (.node
          (.node
           .nil
           31 (.ofNat 8589825005010969869) (.ofNat 8589825005010971918)
           (.ofNat 16324744203332152178) (.ofNat 16324744203332154227)
           (.node
            .nil
            32 (.ofNat 8843840213032090529) (.ofNat 8843840213032092578)
            (.ofNat 16188540922742077677) (.ofNat 16188540922742079726)
            .nil))
          33 (.ofNat 9095696324303673447) (.ofNat 9095696324303675496)
          (.ofNat 16048385442061985073) (.ofNat 16048385442061987122)
          (.node
           .nil
           34 (.ofNat 9345331851768275364) (.ofNat 9345331851768277413)
           (.ofNat 15904311978242370641) (.ofNat 15904311978242372690)
           (.node
            .nil
            35 (.ofNat 9592685850492141857) (.ofNat 9592685850492143906)
            (.ofNat 15756355704753122403) (.ofNat 15756355704753124452)
            .nil))))
        36 (.ofNat 9837697932544038834) (.ofNat 9837697932544040883)
        (.ofNat 15604552742996421917) (.ofNat 15604552742996423966)
        (.node
         (.node
          (.node
           .nil
           37 (.ofNat 10080308281738099866) (.ofNat 10080308281738101915)
           (.ofNat 15448940153488221983) (.ofNat 15448940153488224032)
           (.node
            .nil
            38 (.ofNat 10320457668237090082) (.ofNat 10320457668237092131)
            (.ofNat 15289555926810453197) (.ofNat 15289555926810455246)
            .nil))
          39 (.ofNat 10558087463012521450) (.ofNat 10558087463012523499)
          (.ofNat 15126438974336168238) (.ofNat 15126438974336170287)
          (.node
           .nil
           40 (.ofNat 10793139652158089227) (.ofNat 10793139652158091276)
           (.ofNat 14959629118729888197) (.ofNat 14959629118729890246)
           (.node
            .nil
            41 (.ofNat 11025556851052935149) (.ofNat 11025556851052937198)
            (.ofNat 14789167084225470180) (.ofNat 14789167084225472229)
            .nil)))
         42 (.ofNat 11255282318371279599) (.ofNat 11255282318371281648)
         (.ofNat 14615094486683869672) (.ofNat 14615094486683871721)
         (.node
          (.node
           .nil
           43 (.ofNat 11482259969935002512) (.ofNat 11482259969935004561)
           (.ofNat 14437453823433224944) (.ofNat 14437453823433226993)
           (.node
            .nil
            44 (.ofNat 11706434392405791106) (.ofNat 11706434392405793155)
            (.ofNat 14256288462893743884) (.ofNat 14256288462893745933)
            .nil))
          45 (.ofNat 11927750856813511688) (.ofNat 11927750856813513737)
          (.ofNat 14071642633989926195) (.ofNat 14071642633989928244)
          (.node
           (.node
            .nil
            46 (.ofNat 12146155331917502791) (.ofNat 12146155331917504840)
            (.ofNat 13883561415352705808) (.ofNat 13883561415352707857)
            .nil)
           47 (.ofNat 12361594497397527666) (.ofNat 12361594497397529715)
           (.ofNat 13692090724314149660) (.ofNat 13692090724314151709)
           (.node
            .nil
            48 (.ofNat 12574015756871165741) (.ofNat 12574015756871167790)
            (.ofNat 13497277305697399614) (.ofNat 13497277305697401663)
            .nil))))))
      49 (.ofNat 12783367250734465060) (.ofNat 12783367250734467109)
      (.ofNat 13299168720404594308) (.ofNat 13299168720404596357)
      (.node
       (.node
        (.node
         (.node
          (.node
           .nil
           50 (.ofNat 12989597868822720809) (.ofNat 12989597868822722858)
           (.ofNat 13097813333805557013) (.ofNat 13097813333805559062)
           (.node
            .nil
            51 (.ofNat 13192657262888289009) (.ofNat 13192657262888291058)
            (.ofNat 12893260303930084250) (.ofNat 12893260303930086299)
            .nil))
          52 (.ofNat 13392495858892389085) (.ofNat 13392495858892391134)
          (.ofNat 12685559569466717837) (.ofNat 12685559569466719886)
          (.node
           .nil
           53 (.ofNat 13589064869107894440) (.ofNat 13589064869107896489)
           (.ofNat 12474761837570930309) (.ofNat 12474761837570932358)
           (.node
            .nil
            54 (.ofNat 13782316304030156317) (.ofNat 13782316304030158366)
            (.ofNat 12260918571485700144) (.ofNat 12260918571485702193)
            .nil)))
         55 (.ofNat 13972202984092953100) (.ofNat 13972202984092955149)
         (.ofNat 12044081977977499084) (.ofNat 12044081977977501133)
         (.node
          (.node
           .nil
           56 (.ofNat 14158678551186704748) (.ofNat 14158678551186706797)
           (.ofNat 11824304994590758846) (.ofNat 11824304994590760895)
           (.node
            .nil
            57 (.ofNat 14341697479976140388) (.ofNat 14341697479976142437)
            (.ofNat 11601641276723928882) (.ofNat 11601641276723930931)
            .nil))
          58 (.ofNat 14521215089014655991) (.ofNat 14521215089014658040)
          (.ofNat 11376145184530280373) (.ofNat 11376145184530282422)
          (.node
           .nil
           59 (.ofNat 14697187551652648742) (.ofNat 14697187551652650791)
           (.ofNat 11147871769646654442) (.ofNat 11147871769646656491)
           (.node
            .nil
            60 (.ofNat 14869571906737164976) (.ofNat 14869571906737167025)
            (.ofNat 10916876761753394574) (.ofNat 10916876761753396623)
            .nil))))
        61 (.ofNat 15038326069100249524) (.ofNat 15038326069100251573)
        (.ofNat 10683216554968744428) (.ofNat 10683216554968746477)
        (.node
         (.node
          (.node
           .nil
           62 (.ofNat 15203408839833435881) (.ofNat 15203408839833437930)
           (.ofNat 10446948194081032683) (.ofNat 10446948194081034732)
           (.node
            .nil
            63 (.ofNat 15364779916345868834) (.ofNat 15364779916345870883)
            (.ofNat 10208129360622006096) (.ofNat 10208129360622008145)
            .nil))
          64 (.ofNat 15522399902203604000) (.ofNat 15522399902203606049)
          (.ofNat 9966818358784710801) (.ofNat 9966818358784712850)
          (.node
           .nil
           65 (.ofNat 15676230316747682149) (.ofNat 15676230316747684198)
           (.ofNat 9723074101189359774) (.ofNat 9723074101189361823)
           (.node
            .nil
            66 (.ofNat 15826233604488630196) (.ofNat 15826233604488632245)
            (.ofNat 9476956094500661532) (.ofNat 9476956094500663581)
            .nil)))
         67 (.ofNat 15972373144275095338) (.ofNat 15972373144275097387)
         (.ofNat 9228524424900121394) (.ofNat 9228524424900123443)
         (.node
          (.node
           .nil
           68 (.ofNat 16114613258234373934) (.ofNat 16114613258234375983)
           (.ofNat 8977839743416862020) (.ofNat 8977839743416864069)
           (.node
            .nil
            69 (.ofNat 16252919220482652435) (.ofNat 16252919220482654484)
            (.ofNat 8724963251120544509) (.ofNat 8724963251120546558)
            .nil))
          70 (.ofNat 16387257265602833873) (.ofNat 16387257265602835922)
          (.ofNat 8469956684180004989) (.ofNat 8469956684180007038)
          (.node
           (.node
            .nil
            71 (.ofNat 16517594596887880188) (.ofNat 16517594596887882237)
            (.ofNat 8212882298791254416) (.ofNat 8212882298791256465)
            .nil)
           72 (.ofNat 16643899394347657876) (.ofNat 16643899394347659925)
           (.ofNat 7953802855978521196) (.ofNat 7953802855978523245)
           (.node
            .nil
            73 (.ofNat 16766140822477332219) (.ofNat 16766140822477334268)
            (.ofNat 7692781606272047242) (.ofNat 7692781606272049291)
            .nil)))))
       74 (.ofNat 16884289037785413545) (.ofNat 16884289037785415594)
       (.ofNat 7429882274266378151) (.ofNat 7429882274266380200)
       (.node
        (.node
         (.node
          (.node
           .nil
           75 (.ofNat 16998315196079617662) (.ofNat 16998315196079619711)
           (.ofNat 7165169043062917388) (.ofNat 7165169043062919437)
           (.node
            .nil
            76 (.ofNat 17108191459508761722) (.ofNat 17108191459508763771)
            (.ofNat 6898706538600542595) (.ofNat 6898706538600544644)
            .nil))
          77 (.ofNat 17213891003358976331) (.ofNat 17213891003358978380)
          (.ofNat 6630559813878109473) (.ofNat 6630559813878111522)
          (.node
           .nil
           78 (.ofNat 17315388022602574723) (.ofNat 17315388022602576772)
           (.ofNat 6360794333072695111) (.ofNat 6360794333072697160)
           (.node
            .nil
            79 (.ofNat 17412657738197980175) (.ofNat 17412657738197982224)
            (.ofNat 6089475955557458034) (.ofNat 6089475955557460083)
            .nil)))
         80 (.ofNat 17505676403139173625) (.ofNat 17505676403139175674)
         (.ofNat 5816670919823016805) (.ofNat 5816670919823018854)
         (.node
          (.node
           .nil
           81 (.ofNat 17594421308253184610) (.ofNat 17594421308253186659)
           (.ofNat 5542445827306272535) (.ofNat 5542445827306274584)
           (.node
            .nil
            82 (.ofNat 17678870787744210155) (.ofNat 17678870787744212204)
            (.ofNat 5266867626130623261) (.ofNat 5266867626130625310)
            .nil))
          83 (.ofNat 17759004224483008086) (.ofNat 17759004224483010135)
          (.ofNat 4990003594761539789) (.ofNat 4990003594761541838)
          (.node
           (.node
            .nil
            84 (.ofNat 17834802055040273440) (.ofNat 17834802055040275489)
            (.ofNat 4711921325581493256) (.ofNat 4711921325581495305)
            .nil)
           85 (.ofNat 17906245774462769157) (.ofNat 17906245774462771206)
           (.ofNat 4432688708388244366) (.ofNat 4432688708388246415)
           (.node
            .nil
            86 (.ofNat 17973317940791045008) (.ofNat 17973317940791047057)
            (.ofNat 4152373913820522939) (.ofNat 4152373913820524988)
            .nil))))
        87 (.ofNat 18036002179317641847) (.ofNat 18036002179317643896)
        (.ofNat 3871045376715144169) (.ofNat 3871045376715146218)
        (.node
         (.node
          (.node
           .nil
           88 (.ofNat 18094283186584741590) (.ofNat 18094283186584743639)
           (.ofNat 3588771779399624710) (.ofNat 3588771779399626759)
           (.node
            .nil
            89 (.ofNat 18148146734120286955) (.ofNat 18148146734120289004)
            (.ofNat 3305622034924377458) (.ofNat 3305622034924379507)
            .nil))
          90 (.ofNat 18197579671911658854) (.ofNat 18197579671911660903)
          (.ofNat 3021665270238578639) (.ofNat 3021665270238580688)
          (.node
           .nil
           91 (.ofNat 18242569931616063377) (.ofNat 18242569931616065426)
           (.ofNat 2736970809313814594) (.ofNat 2736970809313816643)
           (.node
            .nil
            92 (.ofNat 18283106529506844595) (.ofNat 18283106529506846644)
            (.ofNat 2451608156219628356) (.ofNat 2451608156219630405)
            .nil)))
         93 (.ofNat 18319179569155003902) (.ofNat 18319179569155005951)
         (.ofNat 2165646978155097901) (.ofNat 2165646978155099950)
         (.node
          (.node
           .nil
           94 (.ofNat 18350780243845271214) (.ofNat 18350780243845273263)
           (.ofNat 1879157088440588663) (.ofNat 1879157088440590712)
           (.node
            .nil
            95 (.ofNat 18377900838726138200) (.ofNat 18377900838726140249)
            (.ofNat 1592208429473832628) (.ofNat 1592208429473834677)
            .nil))
          96 (.ofNat 18400534732693328627) (.ofNat 18400534732693330676)
          (.ofNat 1304871055654495043) (.ofNat 1304871055654497092)
          (.node
           (.node
            .nil
            97 (.ofNat 18418676400006246016) (.ofNat 18418676400006248065)
            (.ofNat 1017215116281397461) (.ofNat 1017215116281399510)
            .nil)
           98 (.ofNat 18432321411637003951) (.ofNat 18432321411637006000)
           (.ofNat 729310838426572512) (.ofNat 729310838426574561)
           (.node
            .nil
            99 (.ofNat 18441466436351709721) (.ofNat 18441466436351711770)
            (.ofNat 441228509790331466) (.ofNat 441228509790333515)
            .nil)))))))
     100 (.ofNat 18446109241523737298) (.ofNat 18446109241523739347)
     (.ofNat 153038461541530270) (.ofNat 153038461541532319)
     (.node
      (.node
       (.node
        (.node
         (.node
          (.node
           .nil
           101 (.ofNat 18446248693678791104) (.ofNat 18446248693678793153)
           (.negSucc 135188948852776637) (.negSucc 135188948852774588)
           (.node
            .nil
            102 (.ofNat 18441884758771627508) (.ofNat 18441884758771629557)
            (.negSucc 423383354804102844) (.negSucc 423383354804100795)
            .nil))
          103 (.ofNat 18433018502194366480) (.ofNat 18433018502194368529)
          (.negSucc 711474397781523339) (.negSucc 711474397781521290)
          (.node
           .nil
           104 (.ofNat 18419652088516391390) (.ofNat 18419652088516393439)
           (.negSucc 999391744488700757) (.negSucc 999391744488698708)
           (.node
            .nil
            105 (.ofNat 18401788780955900432) (.ofNat 18401788780955902481)
            (.negSucc 1287065104034750961) (.negSucc 1287065104034748912)
            .nil)))
         106 (.ofNat 18379432940583238705) (.ofNat 18379432940583240754)
         (.negSucc 1574424245094755932) (.negSucc 1574424245094753883)
         (.node
          (.node
           .nil
           107 (.ofNat 18352590025256205434) (.ofNat 18352590025256207483)
           (.negSucc 1861399013055734497) (.negSucc 1861399013055732448)
           (.node
            .nil
            108 (.ofNat 18321266588287596267) (.ofNat 18321266588287598316)
            (.negSucc 2147919347143884924) (.negSucc 2147919347143882875)
            .nil))
          109 (.ofNat 18285470276845305938) (.ofNat 18285470276845307987)
          (.negSucc 2433915297528918036) (.negSucc 2433915297528915987)
          (.node
           .nil
           110 (.ofNat 18245209830085381907) (.ofNat 18245209830085383956)
           (.negSucc 2719317042401305055) (.negSucc 2719317042401303006)
           (.node
            .nil
            111 (.ofNat 18200495077018484748) (.ofNat 18200495077018486797)
            (.negSucc 3004054905018271010) (.negSucc 3004054905018268961)
            .nil))))
        112 (.ofNat 18151336934110276159) (.ofNat 18151336934110278208)
        (.negSucc 3288059370714372184) (.negSucc 3288059370714370135)
        (.node
         (.node
          (.node
           .nil
           113 (.ofNat 18097747402616320440) (.ofNat 18097747402616322489)
           (.negSucc 3571261103872504702) (.negSucc 3571261103872502653)
           (.node
            .nil
            114 (.ofNat 18039739565652150065) (.ofNat 18039739565652152114)
            (.negSucc 3853590964851201031) (.negSucc 3853590964851198982)
            .nil))
          115 (.ofNat 17977327584999210668) (.ofNat 17977327584999212717)
          (.negSucc 4134980026864081847) (.negSucc 4134980026864079798)
          (.node
           .nil
           116 (.ofNat 17910526697647465206) (.ofNat 17910526697647467255)
           (.negSucc 4415359592807342378) (.negSucc 4415359592807340329)
           (.node
            .nil
            117 (.ofNat 17839353212075501392) (.ofNat 17839353212075503441)
            (.negSucc 4694661212031165042) (.negSucc 4694661212031162993)
            .nil)))
         118 (.ofNat 17763824504269050545) (.ofNat 17763824504269052594)
         (.negSucc 4972816697050963884) (.negSucc 4972816697050961835)
         (.node
          (.node
           .nil
           119 (.ofNat 17683959013478889876) (.ofNat 17683959013478891925)
           (.negSucc 5249758140194380988) (.negSucc 5249758140194378939)
           (.node
            .nil
            120 (.ofNat 17599776237719163871) (.ofNat 17599776237719165920)
            (.negSucc 5525417930179970752) (.negSucc 5525417930179968703)
            .nil))
          121 (.ofNat 17511296729007223777) (.ofNat 17511296729007225826)
          (.negSucc 5799728768623524571) (.negSucc 5799728768623522522)
          (.node
           (.node
            .nil
            122 (.ofNat 17418542088346147323) (.ofNat 17418542088346149372)
            (.negSucc 6072623686468006149) (.negSucc 6072623686468004100)
            .nil)
           123 (.ofNat 17321534960451163619) (.ofNat 17321534960451165668)
           (.negSucc 6344036060333086297) (.negSucc 6344036060333084248)
           (.node
            .nil
            124 (.ofNat 17220299028221270707) (.ofNat 17220299028221272756)
            (.negSucc 6613899628780285736) (.negSucc 6613899628780283687)
            .nil)))))
       125 (.ofNat 17114859006957395427) (.ofNat 17114859006957397476)
       (.negSucc 6882148508489754972) (.negSucc 6882148508489752923)
       (.node
        (.node
         (.node
          (.node
           .nil
           126 (.ofNat 17005240638328507166) (.ofNat 17005240638328509215)
           (.negSucc 7148717210344741941) (.negSucc 7148717210344739892)
           (.node
            .nil
            127 (.ofNat 16891470684087158566) (.ofNat 16891470684087160615)
            (.negSucc 7413540655419820618) (.negSucc 7413540655419818569)
            .nil))
          128 (.ofNat 16773576919535987453) (.ofNat 16773576919535989502)
          (.negSucc 7676554190868977296) (.negSucc 7676554190868975247)
          (.node
           .nil
           129 (.ofNat 16651588126746775056) (.ofNat 16651588126746777105)
           (.negSucc 7937693605709675690) (.negSucc 7937693605709673641)
           (.node
            .nil
            130 (.ofNat 16525534087533715972) (.ofNat 16525534087533718021)
            (.negSucc 8196895146499047407) (.negSucc 8196895146499045358)
            .nil)))
         131 (.ofNat 16395445576182615360) (.ofNat 16395445576182617409)
         (.negSucc 8454095532898380669) (.negSucc 8454095532898378620)
         (.node
          (.node
           .nil
           132 (.ofNat 16261354351937788430) (.ofNat 16261354351937790479)
           (.negSucc 8709231973122107444) (.negSucc 8709231973122105395)
           (.node
            .nil
            133 (.ofNat 16123293151248496435) (.ofNat 16123293151248498484)
            (.negSucc 8962242179267517330) (.negSucc 8962242179267515281)
            .nil))
          134 (.ofNat 15981295679776812087) (.ofNat 15981295679776814136)
          (.negSucc 9213064382521455670) (.negSucc 9213064382521453621)
          (.node
           .nil
           135 (.ofNat 15835396604168865572) (.ofNat 15835396604168867621)
           (.negSucc 9461637348240293392) (.negSucc 9461637348240291343)
           (.node
            .nil
            136 (.ofNat 15685631543591480086) (.ofNat 15685631543591482135)
            (.negSucc 9707900390899487024) (.negSucc 9707900390899484975)
            .nil))))
        137 (.ofNat 15532037061036263105) (.ofNat 15532037061036265154)
        (.negSucc 9951793388909079161) (.negSucc 9951793388909077112)
        (.node
         (.node
          (.node
           .nil
           138 (.ofNat 15374650654393276373) (.ofNat 15374650654393278422)
           (.negSucc 10193256799291522382) (.negSucc 10193256799291520333)
           (.node
            .nil
            139 (.ofNat 15213510747296463836) (.ofNat 15213510747296465885)
            (.negSucc 10432231672218243261) (.negSucc 10432231672218241212)
            .nil))
          140 (.ofNat 15048656679743072489) (.ofNat 15048656679743074538)
          (.negSucc 10668659665401397547) (.negSucc 10668659665401395498)
          (.node
           .nil
           141 (.ofNat 14880128698489356261) (.ofNat 14880128698489358310)
           (.negSucc 10902483058337302997) (.negSucc 10902483058337300948)
           (.node
            .nil
            142 (.ofNat 14707967947224907697) (.ofNat 14707967947224909746)
            (.negSucc 11133644766398072524) (.negSucc 11133644766398070475)
            .nil)))
         143 (.ofNat 14532216456528016226) (.ofNat 14532216456528018275)
         (.negSucc 11362088354768007384) (.negSucc 11362088354768005335)
         (.node
          (.node
           .nil
           144 (.ofNat 14352917133604505275) (.ofNat 14352917133604507324)
           (.negSucc 11587758052221348043) (.negSucc 11587758052221345994)
           (.node
            .nil
            145 (.ofNat 14170113751812553344) (.ofNat 14170113751812555393)
            (.negSucc 11810598764738019072) (.negSucc 11810598764738017023)
            .nil))
          146 (.ofNat 13983850939976056403) (.ofNat 13983850939976058452)
          (.negSucc 12030556088954043991) (.negSucc 12030556088954041942)
          (.node
           (.node
            .nil
            147 (.ofNat 13794174171489140606) (.ofNat 13794174171489142655)
            (.negSucc 12247576325443346328) (.negSucc 12247576325443344279)
            .nil)
           148 (.ofNat 13601129753214485296) (.ofNat 13601129753214487345)
           (.negSucc 12461606491827694341) (.negSucc 12461606491827692292)
           (.node
            .nil
            149 (.ofNat 13404764814178166613) (.ofNat 13404764814178168662)
            (.negSucc 12672594335711588785) (.negSucc 12672594335711586736)
            .nil))))))
      150 (.ofNat 13205127294063781706) (.ofNat 13205127294063783755)
      (.negSucc 12880488347438935874) (.negSucc 12880488347438933825)
      (.node
       (.node
        (.node
         (.node
          (.node
           .nil
           151 (.ofNat 13002265931508662532) (.ofNat 13002265931508664581)
           (.negSucc 13085237772668391058) (.negSucc 13085237772668389009)
           (.node
            .nil
            152 (.ofNat 12796230252205036560) (.ofNat 12796230252205038609)
            (.negSucc 13286792624764303548) (.negSucc 13286792624764301499)
            .nil))
          153 (.ofNat 12587070556809039316) (.ofNat 12587070556809041365)
          (.negSucc 13485103697000236499) (.negSucc 13485103697000234450)
          (.node
           .nil
           154 (.ofNat 12374837908660530599) (.ofNat 12374837908660532648)
           (.negSucc 13680122574572083543) (.negSucc 13680122574572081494)
           (.node
            .nil
            155 (.ofNat 12159584121316712401) (.ofNat 12159584121316714450)
            (.negSucc 13871801646417848854) (.negSucc 13871801646417846805)
            .nil)))
         156 (.ofNat 11941361745902592033) (.ofNat 11941361745902594082)
         (.negSucc 14060094116841205086) (.negSucc 14060094116841203037)
         (.node
          (.node
           .nil
           157 (.ofNat 11720224058281378639) (.ofNat 11720224058281380688)
           (.negSucc 14244954016935991494) (.negSucc 14244954016935989445)
           (.node
            .nil
            158 (.ofNat 11496225046047945281) (.ofNat 11496225046047947330)
            (.negSucc 14426336215808863084) (.negSucc 14426336215808861035)
            .nil))
          159 (.ofNat 11269419395348531936) (.ofNat 11269419395348533985)
          (.negSucc 14604196431597350955) (.negSucc 14604196431597348906)
          (.node
           .nil
           160 (.ofNat 11039862477529907205) (.ofNat 11039862477529909254)
           (.negSucc 14778491242280643928) (.negSucc 14778491242280641879)
           (.node
            .nil
            161 (.ofNat 10807610335621248134) (.ofNat 10807610335621250183)
            (.negSucc 14949178096280452173) (.negSucc 14949178096280450124)
            .nil))))
        162 (.ofNat 10572719670652038412) (.ofNat 10572719670652040461)
        (.negSucc 15116215322849364769) (.negSucc 15116215322849362720)
        (.node
         (.node
          (.node
           .nil
           163 (.ofNat 10335247827809325229) (.ofNat 10335247827809327278)
           (.negSucc 15279562142244165041) (.negSucc 15279562142244162992)
           (.node
            .nil
            164 (.ofNat 10095252782437714301) (.ofNat 10095252782437716350)
            (.negSucc 15439178675681620008) (.negSucc 15439178675681617959)
            .nil))
          165 (.ofNat 9852793125885520974) (.ofNat 9852793125885523023)
          (.negSucc 15595025955074313362) (.negSucc 15595025955074311313)
          (.node
           .nil
           166 (.ofNat 9607928051200532844) (.ofNat 9607928051200534893)
           (.negSucc 15747065932544145131) (.negSucc 15747065932544143082)
           (.node
            .nil
            167 (.ofNat 9360717338678876089) (.ofNat 9360717338678878138)
            (.negSucc 15895261489711175438) (.negSucc 15895261489711173389)
            .nil)))
         168 (.ofNat 9111221341270513545) (.ofNat 9111221341270515594)
         (.negSucc 16039576446755544604) (.negSucc 16039576446755542555)
         (.node
          (.node
           .nil
           169 (.ofNat 8859500969844937546) (.ofNat 8859500969844939595)
           (.negSucc 16179975571250257282) (.negSucc 16179975571250255233)
           (.node
            .nil
            170 (.ofNat 8605617678320654731) (.ofNat 8605617678320656780)
            (.negSucc 16316424586762674199) (.negSucc 16316424586762672150)
            .nil))
          171 (.ofNat 8349633448662093206) (.ofNat 8349633448662095255)
          (.negSucc 16448890181222611596) (.negSucc 16448890181222609547)
          (.node
           (.node
            .nil
            172 (.ofNat 8091610775747594881) (.ofNat 8091610775747596930)
            (.negSucc 16577340015055005398) (.negSucc 16577340015055003349)
            .nil)
           173 (.ofNat 7831612652112187221) (.ofNat 7831612652112189270)
           (.negSucc 16701742729075154653) (.negSucc 16701742729075152604)
           (.node
            .nil
            174 (.ofNat 7569702552568859261) (.ofNat 7569702552568861310)
            (.negSucc 16822067952144616720) (.negSucc 16822067952144614671)
            .nil)))))
       175 (.ofNat 7305944418712096372) (.ofNat 7305944418712098421)
       (.negSucc 16938286308585885142) (.negSucc 16938286308585883093)
       (.node
        (.node
         (.node
          (.node
           .nil
           176 (.ofNat 7040402643307457016) (.ofNat 7040402643307459065)
           (.negSucc 17050369425354039997) (.negSucc 17050369425354037948)
           (.node
            .nil
            177 (.ofNat 6773142054571002558) (.ofNat 6773142054571004607)
            (.negSucc 17158289938963619894) (.negSucc 17158289938963617845)
            .nil))
          178 (.ofNat 6504227900342418083) (.ofNat 6504227900342420132)
          (.negSucc 17262021502169024496) (.negSucc 17262021502169022447)
          (.node
           .nil
           179 (.ofNat 6233725832155688122) (.ofNat 6233725832155690171)
           (.negSucc 17361538790396816663) (.negSucc 17361538790396814614)
           (.node
            .nil
            180 (.ofNat 5961701889211216201) (.ofNat 5961701889211218250)
            (.negSucc 17456817507928353852) (.negSucc 17456817507928351803)
            .nil)))
         181 (.ofNat 5688222482253301203) (.ofNat 5688222482253303252)
         (.negSucc 17547834393831239374) (.negSucc 17547834393831237325)
         (.node
          (.node
           .nil
           182 (.ofNat 5413354377356906610) (.ofNat 5413354377356908659)
           (.negSucc 17634567227638145428) (.negSucc 17634567227638143379)
           (.node
            .nil
            183 (.ofNat 5137164679627680856) (.ofNat 5137164679627682905)
            (.negSucc 17716994834771621514) (.negSucc 17716994834771619465)
            .nil))
          184 (.ofNat 4859720816819208212) (.ofNat 4859720816819210261)
          (.negSucc 17795097091713563833) (.negSucc 17795097091713561784)
          (.node
           (.node
            .nil
            185 (.ofNat 4581090522871489794) (.ofNat 4581090522871491843)
            (.negSucc 17868854930918083619) (.negSucc 17868854930918081570)
            .nil)
           186 (.ofNat 4301341821374673552) (.ofNat 4301341821374675601)
           (.negSucc 17938250345466574999) (.negSucc 17938250345466572950)
           (.node
            .nil
            187 (.ofNat 4020543008962070333) (.ofNat 4020543008962072382)
            (.negSucc 18003266393463845918) (.negSucc 18003266393463843869)
            .nil))))
        188 (.ofNat 3738762638636510371) (.ofNat 3738762638636512420)
        (.negSucc 18063887202174238869) (.negSucc 18063887202174236820)
        (.node
         (.node
          (.node
           .nil
           189 (.ofNat 3456069503034110829) (.ofNat 3456069503034112878)
           (.negSucc 18120097971896731653) (.negSucc 18120097971896729604)
           (.node
            .nil
            190 (.ofNat 3172532617629540320) (.ofNat 3172532617629542369)
            (.negSucc 18171884979578072133) (.negSucc 18171884979578070084)
            .nil))
          191 (.ofNat 2888221203886880584) (.ofNat 2888221203886882633)
          (.negSucc 18219235582163064863) (.negSucc 18219235582163062814)
          (.node
           .nil
           192 (.ofNat 2603204672360198814) (.ofNat 2603204672360200863)
           (.negSucc 18262138219681191687) (.negSucc 18262138219681189638)
           (.node
            .nil
            193 (.ofNat 2317552605747956359) (.ofNat 2317552605747958408)
            (.negSucc 18300582418068812756) (.negSucc 18300582418068810707)
            .nil)))
         194 (.ofNat 2031334741905390857) (.ofNat 2031334741905392906)
         (.negSucc 18334558791726258935) (.negSucc 18334558791726256886)
         (.node
          (.node
           .nil
           195 (.ofNat 1744620956819019058) (.ofNat 1744620956819021107)
           (.negSucc 18364059045809191362) (.negSucc 18364059045809189313)
           (.node
            .nil
            196 (.ofNat 1457481247547416878) (.ofNat 1457481247547418927)
            (.negSucc 18389075978253668726) (.negSucc 18389075978253666677)
            .nil))
          197 (.ofNat 1169985715132441446) (.ofNat 1169985715132443495)
          (.negSucc 18409603481534427887) (.negSucc 18409603481534425838)
          (.node
           (.node
            .nil
            198 (.ofNat 882204547485067128) (.ofNat 882204547485069177)
            (.negSucc 18425636544155948571) (.negSucc 18425636544155946522)
            .nil)
           199 (.ofNat 594208002250013691) (.ofNat 594208002250015740)
           (.negSucc 18437171251875938133) (.negSucc 18437171251875936084)
           (.node
            .nil
            200 (.ofNat 306066389653349990) (.ofNat 306066389653352039)
            (.negSucc 18444204788660937667) (.negSucc 18444204788660935618)
            .nil))))))))
    201 (.ofNat 17850055337260658) (.ofNat 17850055337262707)
    (.negSucc 18446735437373816196) (.negSucc 18446735437373814147)
    (.node
     (.node
      (.node
       (.node
        (.node
         (.node
          (.node
           .nil
           202 (.negSucc 270370636813833535) (.negSucc 270370636813831486)
           (.negSucc 18444762580192985067) (.negSucc 18444762580192983018)
           (.node
            .nil
            203 (.negSucc 558525321851608903) (.negSucc 558525321851606854)
            (.negSucc 18438286698763230236) (.negSucc 18438286698763228187)
            .nil))
          204 (.negSucc 846543650942431801) (.negSucc 846543650942429752)
          (.negSucc 18427309374078125601) (.negSucc 18427309374078123552)
          (.node
           .nil
           205 (.negSucc 1134355308542017413) (.negSucc 1134355308542015364)
           (.negSucc 18411833286094056092) (.negSucc 18411833286094054043)
           (.node
            .nil
            206 (.negSucc 1421890029561961425) (.negSucc 1421890029561959376)
            (.negSucc 18391862213075944760) (.negSucc 18391862213075942711)
            .nil)))
         207 (.negSucc 1709077616523953612) (.negSucc 1709077616523951563)
         (.negSucc 18367401030674843582) (.negSucc 18367401030674841533)
         (.node
          (.node
           .nil
           208 (.negSucc 1995847956697485400) (.negSucc 1995847956697483351)
           (.negSucc 18338455710737613184) (.negSucc 18338455710737611135)
           (.node
            .nil
            209 (.negSucc 2282131039216867456) (.negSucc 2282131039216865407)
            (.negSucc 18305033319848982077) (.negSucc 18305033319848980028)
            .nil))
          210 (.negSucc 2567856972173378452) (.negSucc 2567856972173376403)
          (.negSucc 18267142017606341345) (.negSucc 18267142017606339296)
          (.node
           .nil
           211 (.negSucc 2852955999678372189) (.negSucc 2852955999678370140)
           (.negSucc 18224791054627695967) (.negSucc 18224791054627693918)
           (.node
            .nil
            212 (.negSucc 3137358518893177371) (.negSucc 3137358518893175322)
            (.negSucc 18177990770293259105) (.negSucc 18177990770293257056)
            .nil))))
        213 (.negSucc 3420995097021632419) (.negSucc 3420995097021630370)
        (.negSucc 18126752590221240711) (.negSucc 18126752590221238662)
        (.node
         (.node
          (.node
           .nil
           214 (.negSucc 3703796488261106848) (.negSucc 3703796488261104799)
           (.negSucc 18071089023478446708) (.negSucc 18071089023478444659)
           (.node
            .nil
            215 (.negSucc 3985693650707870859) (.negSucc 3985693650707868810)
            (.negSucc 18011013659526369734) (.negSucc 18011013659526367685)
            .nil))
          216 (.negSucc 4266617763212685929) (.negSucc 4266617763212683880)
          (.negSucc 17946541164903517019) (.negSucc 17946541164903514970)
          (.node
           .nil
           217 (.negSucc 4546500242182501369) (.negSucc 4546500242182499320)
           (.negSucc 17877687279644785356) (.negSucc 17877687279644783307)
           (.node
            .nil
            218 (.negSucc 4825272758324154936) (.negSucc 4825272758324152887)
            (.negSucc 17804468813438757327) (.negSucc 17804468813438755278)
            .nil)))
         219 (.negSucc 5102867253325989782) (.negSucc 5102867253325987733)
         (.negSucc 17726903641523856916) (.negSucc 17726903641523854867)
         (.node
          (.node
           .nil
           220 (.negSucc 5379215956473315152) (.negSucc 5379215956473313103)
           (.negSucc 17645010700324366418) (.negSucc 17645010700324364369)
           (.node
            .nil
            221 (.negSucc 5654251401193654405) (.negSucc 5654251401193652356)
            (.negSucc 17558809982827370036) (.negSucc 17558809982827367987)
            .nil))
          222 (.negSucc 5927906441527741078) (.negSucc 5927906441527739029)
          (.negSucc 17468322533701752823) (.negSucc 17468322533701750774)
          (.node
           (.node
            .nil
            223 (.negSucc 6200114268522241835) (.negSucc 6200114268522239786)
            (.negSucc 17373570444160446601) (.negSucc 17373570444160444552)
            .nil)
           224 (.negSucc 6470808426540204247) (.negSucc 6470808426540202198)
           (.negSucc 17274576846567177149) (.negSucc 17274576846567175100)
           (.node
            .nil
            225 (.negSucc 6739922829485247444) (.negSucc 6739922829485245395)
            (.negSucc 17171365908789029370) (.negSucc 17171365908789027321)
            .nil)))))
       226 (.negSucc 7007391776935534744) (.negSucc 7007391776935532695)
       (.negSucc 17063962828296209156) (.negSucc 17063962828296207107)
       (.node
        (.node
         (.node
          (.node
           .nil
           227 (.negSucc 7273149970183589362) (.negSucc 7273149970183587313)
           (.negSucc 16952393826010442418) (.negSucc 16952393826010440369)
           (.node
            .nil
            228 (.negSucc 7537132528178037332) (.negSucc 7537132528178035283)
            (.negSucc 16836686139903513110) (.negSucc 16836686139903511061)
            .nil))
          229 (.negSucc 7799275003363385668) (.negSucc 7799275003363383619)
          (.negSucc 16716868018347503066) (.negSucc 16716868018347501017)
          (.node
           .nil
           230 (.negSucc 8059513397413968737) (.negSucc 8059513397413966688)
           (.negSucc 16592968713218357092) (.negSucc 16592968713218355043)
           (.node
            .nil
            231 (.negSucc 8317784176858221599) (.negSucc 8317784176858219550)
            (.negSucc 16465018472754456984) (.negSucc 16465018472754454935)
            .nil)))
         232 (.negSucc 8574024288589465896) (.negSucc 8574024288589463847)
         (.negSucc 16333048534171947953) (.negSucc 16333048534171945904)
         (.node
          (.node
           .nil
           233 (.negSucc 8828171175259421538) (.negSucc 8828171175259419489)
           (.negSucc 16197091116038620302) (.negSucc 16197091116038618253)
           (.node
            .nil
            234 (.negSucc 9080162790550686087) (.negSucc 9080162790550684038)
            (.negSucc 16057179410408208184) (.negSucc 16057179410408206135)
            .nil))
          235 (.negSucc 9329937614324453280) (.negSucc 9329937614324451231)
          (.negSucc 15913347574717025718) (.negSucc 15913347574717023669)
          (.node
           .nil
           236 (.negSucc 9577434667639772599) (.negSucc 9577434667639770550)
           (.negSucc 15765630723444918806) (.negSucc 15765630723444916757)
           (.node
            .nil
            237 (.negSucc 9822593527640683142) (.negSucc 9822593527640681093)
            (.negSucc 15614064919542568485) (.negSucc 15614064919542566436)
            .nil))))
        238 (.negSucc 10065354342307587319) (.negSucc 10065354342307585270)
        (.negSucc 15458687165627238737) (.negSucc 15458687165627236688)
        (.node
         (.node
          (.node
           .nil
           239 (.negSucc 10305657845069263041) (.negSucc 10305657845069260992)
           (.negSucc 15299535394949118175) (.negSucc 15299535394949116126)
           (.node
            .nil
            240 (.negSucc 10543445369271947079) (.negSucc 10543445369271945030)
            (.negSucc 15136648462130461049) (.negSucc 15136648462130459000)
            .nil))
          241 (.negSucc 10778658862501957186) (.negSucc 10778658862501955137)
          (.negSucc 14970066133679788477) (.negSucc 14970066133679786428)
          (.node
           .nil
           242 (.negSucc 11011240900758356304) (.negSucc 11011240900758354255)
           (.negSucc 14799829078283465717) (.negSucc 14799829078283463668)
           (.node
            .nil
            243 (.negSucc 11241134702472198822) (.negSucc 11241134702472196773)
            (.negSucc 14625978856877025667) (.negSucc 14625978856877023618)
            .nil)))
         244 (.negSucc 11468284142368936270) (.negSucc 11468284142368934221)
         (.negSucc 14448557912498662522) (.negSucc 14448557912498660473)
         (.node
          (.node
           .nil
           245 (.negSucc 11692633765170598149) (.negSucc 11692633765170596100)
           (.negSucc 14267609559927372712) (.negSucc 14267609559927370663)
           (.node
            .nil
            246 (.negSucc 11914128799134402709) (.negSucc 11914128799134400660)
            (.negSucc 14083177975108272838) (.negSucc 14083177975108270789)
            .nil))
          247 (.negSucc 12132715169424492413) (.negSucc 12132715169424490364)
          (.negSucc 13895308184367676237) (.negSucc 13895308184367674188)
          (.node
           (.node
            .nil
            248 (.negSucc 12348339511313529568) (.negSucc 12348339511313527519)
            (.negSucc 13704046053420561188) (.negSucc 13704046053420559139)
            .nil)
           249 (.negSucc 12560949183210929145) (.negSucc 12560949183210927096)
           (.negSucc 13509438276173114401) (.negSucc 13509438276173112352)
           (.node
            .nil
            250 (.negSucc 12770492279514548140) (.negSucc 12770492279514546091)
            (.negSucc 13311532363323083508) (.negSucc 13311532363323081459)
            .nil))))))
      251 (.negSucc 12976917643282693899) (.negSucc 12976917643282691850)
      (.negSucc 13110376630760721609) (.negSucc 13110376630760719560)
      (.node
       (.node
        (.node
         (.node
          (.node
           .nil
           252 (.negSucc 13180174878723357745) (.negSucc 13180174878723355696)
           (.negSucc 12906020187773155611) (.negSucc 12906020187773153562)
           (.node
            .nil
            253 (.negSucc 13380214363497624815) (.negSucc 13380214363497622766)
            (.negSucc 12698512925055058103) (.negSucc 12698512925055056054)
            .nil))
          254 (.negSucc 13576987260834256425) (.negSucc 13576987260834254376)
          (.negSucc 12487905502528549784) (.negSucc 12487905502528547735)
          (.node
           .nil
           255 (.negSucc 13770445531452487349) (.negSucc 13770445531452485300)
           (.negSucc 12274249336975306044) (.negSucc 12274249336975303995)
           (.node
            .nil
            256 (.negSucc 13960541945290127238) (.negSucc 13960541945290125189)
            (.negSucc 12057596589483887139) (.negSucc 12057596589483885090)
            .nil)))
         257 (.negSucc 14147230093034102929) (.negSucc 14147230093034100880)
         (.negSucc 11838000152715356509) (.negSucc 11838000152715354460)
         (.node
          (.node
           .nil
           258 (.negSucc 14330464397450626631) (.negSucc 14330464397450624582)
           (.negSucc 11615513637990296173) (.negSucc 11615513637990294124)
           (.node
            .nil
            259 (.negSucc 14510200124512223882) (.negSucc 14510200124512221833)
            (.negSucc 11390191362200371699) (.negSucc 11390191362200369650)
            .nil))
          260 (.negSucc 14686393394318904782) (.negSucc 14686393394318902733)
          (.negSucc 11162088334547642118) (.negSucc 11162088334547640069)
          (.node
           .nil
           261 (.negSucc 14859001191810812252) (.negSucc 14859001191810810203)
           (.negSucc 10931260243114852187) (.negSucc 10931260243114850138)
           (.node
            .nil
            262 (.negSucc 15027981377269731970) (.negSucc 15027981377269729921)
            (.negSucc 10697763441269985661) (.negSucc 10697763441269983612)
            .nil))))
        263 (.negSucc 15193292696606900211) (.negSucc 15193292696606898162)
        (.negSucc 10461654933908398724) (.negSucc 10461654933908396675)
        (.node
         (.node
          (.node
           .nil
           264 (.negSucc 15354894791434597947) (.negSucc 15354894791434595898)
           (.negSucc 10222992363535892353) (.negSucc 10222992363535890304)
           (.node
            .nil
            265 (.negSucc 15512748208919072391) (.negSucc 15512748208919070342)
            (.negSucc 9981833996196121234) (.negSucc 9981833996196119185)
            .nil))
          266 (.negSucc 15666814411412380521) (.negSucc 15666814411412378472)
          (.negSucc 9738238707245774860) (.negSucc 9738238707245772811)
          (.node
           .nil
           267 (.negSucc 15817055785860803125) (.negSucc 15817055785860801076)
           (.negSucc 9492265966981003580) (.negSucc 9492265966981001531)
           (.node
            .nil
            268 (.negSucc 15963435652987532412) (.negSucc 15963435652987530363)
            (.negSucc 9243975826118598723) (.negSucc 9243975826118596674)
            .nil)))
         269 (.negSucc 16105918276247391393) (.negSucc 16105918276247389344)
         (.negSucc 8993428901135471342) (.negSucc 8993428901135469293)
         (.node
          (.node
           .nil
           270 (.negSucc 16244468870551398852) (.negSucc 16244468870551396803)
           (.negSucc 8740686359470008733) (.negSucc 8740686359470006684)
           (.node
            .nil
            271 (.negSucc 16379053610759049935) (.negSucc 16379053610759047886)
            (.negSucc 8485809904588921623) (.negSucc 8485809904588919574)
            .nil))
          272 (.negSucc 16509639639936239078) (.negSucc 16509639639936237029)
          (.negSucc 8228861760923227722) (.negSucc 8228861760923225673)
          (.node
           (.node
            .nil
            273 (.negSucc 16636195077376809239) (.negSucc 16636195077376807190)
            (.negSucc 7969904658677049312) (.negSucc 7969904658677047263)
            .nil)
           274 (.negSucc 16758689026385769071) (.negSucc 16758689026385767022)
           (.negSucc 7709001818512933590) (.negSucc 7709001818512931541)
           (.node
            .nil
            275 (.negSucc 16877091581822277883) (.negSucc 16877091581822275834)
            (.negSucc 7446216936117434620) (.negSucc 7446216936117432571)
            .nil)))))
       276 (.negSucc 16991373837400556879) (.negSucc 16991373837400554830)
       (.negSucc 7181614166650724981) (.negSucc 7181614166650722932)
       (.node
        (.node
         (.node
          (.node
           .nil
           277 (.negSucc 17101507892746944250) (.negSucc 17101507892746942201)
           (.negSucc 6915258109084033530) (.negSucc 6915258109084031481)
           (.node
            .nil
            278 (.negSucc 17207466860211371266) (.negSucc 17207466860211369217)
            (.negSucc 6647213790428733051) (.negSucc 6647213790428731002)
            .nil))
          279 (.negSucc 17309224871431596406) (.negSucc 17309224871431594357)
          (.negSucc 6377546649860928051) (.negSucc 6377546649860926002)
          (.node
           .nil
           280 (.negSucc 17406757083648595006) (.negSucc 17406757083648592957)
           (.negSucc 6106322522745418439) (.negSucc 6106322522745416390)
           (.node
            .nil
            281 (.negSucc 17500039685771562569) (.negSucc 17500039685771560520)
            (.negSucc 5833607624562939426) (.negSucc 5833607624562937377)
            .nil)))
         282 (.negSucc 17589049904191051096) (.negSucc 17589049904191049047)
         (.negSucc 5559468534744601566) (.negSucc 5559468534744599517)
         (.node
          (.node
           .nil
           283 (.negSucc 17673766008338819204) (.negSucc 17673766008338817155)
           (.negSucc 5283972180417477531) (.negSucc 5283972180417475482)
           (.node
            .nil
            284 (.negSucc 17754167315993038710) (.negSucc 17754167315993036661)
            (.negSucc 5007185820065303907) (.negSucc 5007185820065301858)
            .nil))
          285 (.negSucc 17830234198327562461) (.negSucc 17830234198327560412)
          (.negSucc 4729177027108287014) (.negSucc 4729177027108284965)
          (.node
           (.node
            .nil
            286 (.negSucc 17901948084704020721) (.negSucc 17901948084704018672)
            (.negSucc 4450013673406021499) (.negSucc 4450013673406019450)
            .nil)
           287 (.negSucc 17969291467205576191) (.negSucc 17969291467205574142)
           (.negSucc 4169763912687549235) (.negSucc 4169763912687547186)
           (.node
            .nil
            288 (.negSucc 18032247904911230804) (.negSucc 18032247904911228755)
            (.negSucc 3888496163912603839) (.negSucc 3888496163912601790)
            .nil))))
        289 (.negSucc 18090802027909640792) (.negSucc 18090802027909638743)
        (.negSucc 3606279094568102918) (.negSucc 3606279094568100869)
        (.node
         (.node
          (.node
           .nil
           290 (.negSucc 18144939541051460105) (.negSucc 18144939541051458056)
           (.negSucc 3323181603903965966) (.negSucc 3323181603903963917)
           (.node
            .nil
            291 (.negSucc 18194647227439296101) (.negSucc 18194647227439294052)
            (.negSucc 3039272806112350655) (.negSucc 3039272806112348606)
            .nil))
          292 (.negSucc 18239912951654425491) (.negSucc 18239912951654423442)
          (.negSucc 2754622013454414050) (.negSucc 2754622013454412001)
          (.node
           .nil
           293 (.negSucc 18280725662719482769) (.negSucc 18280725662719480720)
           (.negSucc 2469298719338718129) (.negSucc 2469298719338716080)
           (.node
            .nil
            294 (.negSucc 18317075396796397848) (.negSucc 18317075396796395799)
            (.negSucc 2183372581355410759) (.negSucc 2183372581355408710)
            .nil)))
         295 (.negSucc 18348953279618924217) (.negSucc 18348953279618922168)
         (.negSucc 1896913404270324086) (.negSucc 1896913404270322037)
         (.node
          (.node
           .nil
           296 (.negSucc 18376351528659163778) (.negSucc 18376351528659161729)
           (.negSucc 1609991122983142105) (.negSucc 1609991122983140056)
           (.node
            .nil
            297 (.negSucc 18399263455027559407) (.negSucc 18399263455027557358)
            (.negSucc 1322675785453797905) (.negSucc 1322675785453795856)
            .nil))
          298 (.negSucc 18417683465105891415) (.negSucc 18417683465105889366)
          (.negSucc 1035037535601268878) (.negSucc 1035037535601266829)
          (.node
           (.node
            .nil
            299 (.negSucc 18431607061912879205) (.negSucc 18431607061912877156)
            (.negSucc 747146596178944914) (.negSucc 747146596178942865)
            .nil)
           300 (.negSucc 18441030846202054764) (.negSucc 18441030846202052715)
           (.negSucc 459073251630750287) (.negSucc 459073251630748238)
           (.node
            .nil
            301 (.negSucc 18445952517291639927) (.negSucc 18445952517291637878)
            (.negSucc 170887830932204697) (.negSucc 170887830932202648)
            .nil)))))))
     302 (.negSucc 18446370873626224846) (.negSucc 18446370873626222797)
     (.ofNat 117339309579387443) (.ofNat 117339309579389492)
     (.node
      (.node
       (.node
        (.node
         (.node
          (.node
           .nil
           303 (.negSucc 18442285813070110504) (.negSucc 18442285813070108455)
           (.ofNat 405537803381427716) (.ofNat 405537803381429765)
           (.node
            .nil
            304 (.negSucc 18433698332932243682) (.negSucc 18433698332932241633)
            (.ofNat 693637290945000988) (.ofNat 693637290945003037)
            .nil))
          305 (.negSucc 18420610529722738287) (.negSucc 18420610529722736238)
          (.ofNat 981567436912145295) (.ofNat 981567436912147344)
          (.node
           .nil
           306 (.negSucc 18403025598641042471) (.negSucc 18403025598641040422)
           (.ofNat 1269257947267220747) (.ofNat 1269257947267222796)
           (.node
            .nil
            307 (.negSucc 18380947832795876515) (.negSucc 18380947832795874466)
            (.ofNat 1556638586498185279) (.ofNat 1556638586498187328)
            .nil)))
         308 (.negSucc 18354382622157131906) (.negSucc 18354382622157129857)
         (.ofNat 1843639194743587604) (.ofNat 1843639194743589653)
         (.node
          (.node
           .nil
           309 (.negSucc 18323336452239987486) (.negSucc 18323336452239985437)
           (.ofNat 2130189704921091151) (.ofNat 2130189704921093200)
           (.node
            .nil
            310 (.negSucc 18287816902521563946) (.negSucc 18287816902521561897)
            (.ofNat 2416220159833347314) (.ofNat 2416220159833349363)
            .nil))
          311 (.negSucc 18247832644590503184) (.negSucc 18247832644590501135)
          (.ofNat 2701660729247041855) (.ofNat 2701660729247043904)
          (.node
           .nil
           312 (.negSucc 18203393440029924308) (.negSucc 18203393440029922259)
           (.ofNat 2986441726940944867) (.ofNat 2986441726940946916)
           (.node
            .nil
            313 (.negSucc 18154510138034273121) (.negSucc 18154510138034271072)
            (.ofNat 3270493627718802243) (.ofNat 3270493627718804292)
            .nil))))
        314 (.negSucc 18101194672760646893) (.negSucc 18101194672760644844)
        (.ofNat 3553747084382915210) (.ofNat 3553747084382917259)
        (.node
         (.node
          (.node
           .nil
           315 (.negSucc 18043460060415241067) (.negSucc 18043460060415239018)
           (.ofNat 3836132944664264072) (.ofNat 3836132944664266121)
           (.node
            .nil
            316 (.negSucc 17981320396075629196) (.negSucc 17981320396075627147)
            (.ofNat 4117582268105042902) (.ofNat 4117582268105044951)
            .nil))
          317 (.negSucc 17914790850249651903) (.negSucc 17914790850249649854)
          (.ofNat 4398026342889483578) (.ofNat 4398026342889485627)
          (.node
           .nil
           318 (.negSucc 17843887665171754968) (.negSucc 17843887665171752919)
           (.ofNat 4677396702618860131) (.ofNat 4677396702618862180)
           (.node
            .nil
            319 (.negSucc 17768628150837680736) (.negSucc 17768628150837678687)
            (.ofNat 4955625143026578051) (.ofNat 4955625143026580100)
            .nil)))
         320 (.negSucc 17689030680778480915) (.negSucc 17689030680778478866)
         (.ofNat 5232643738629267791) (.ofNat 5232643738629269840)
         (.node
          (.node
           .nil
           321 (.negSucc 17605114687574882483) (.negSucc 17605114687574880434)
           (.ofNat 5508384859309817338) (.ofNat 5508384859309819387)
           (.node
            .nil
            322 (.negSucc 17516900658113101808) (.negSucc 17516900658113099759)
            (.ofNat 5782781186828295358) (.ofNat 5782781186828297407)
            .nil))
          323 (.negSucc 17424410128583265199) (.negSucc 17424410128583263150)
          (.ofNat 6055765731256733998) (.ofNat 6055765731256736047)
          (.node
           (.node
            .nil
            324 (.negSucc 17327665679221656960) (.negSucc 17327665679221654911)
            (.ofNat 6327271847333759022) (.ofNat 6327271847333761071)
            .nil)
           325 (.negSucc 17226690928798078547) (.negSucc 17226690928798076498)
           (.ofNat 6597233250735074555) (.ofNat 6597233250735076604)
           (.node
            .nil
            326 (.negSucc 17121510528849664662) (.negSucc 17121510528849662613)
            (.ofNat 6865584034255830208) (.ofNat 6865584034255832257)
            .nil)))))
       327 (.negSucc 17012150157662564015) (.negSucc 17012150157662561966)
       (.ofNat 7132258683900919896) (.ofNat 7132258683900921945)
       (.node
        (.node
         (.node
          (.node
           .nil
           328 (.negSucc 16898636514002954037) (.negSucc 16898636514002951988)
           (.ofNat 7397192094879284146) (.ofNat 7397192094879286195)
           (.node
            .nil
            329 (.negSucc 16780997310598920034) (.negSucc 16780997310598917985)
            (.ofNat 7660319587498311095) (.ofNat 7660319587498313144)
            .nil))
          330 (.negSucc 16659261267374790080) (.negSucc 16659261267374788031)
          (.ofNat 7921576922954455810) (.ofNat 7921576922954457859)
          (.node
           .nil
           331 (.negSucc 16533458104439577393) (.negSucc 16533458104439575344)
           (.ofNat 8180900319016222856) (.ofNat 8180900319016224905)
           (.node
            .nil
            332 (.negSucc 16403618534831241970) (.negSucc 16403618534831239921)
            (.ofNat 8438226465595683349) (.ofNat 8438226465595685398)
            .nil)))
         333 (.negSucc 16269774257018542849) (.negSucc 16269774257018540800)
         (.ofNat 8693492540204724934) (.ofNat 8693492540204726983)
         (.node
          (.node
           .nil
           334 (.negSucc 16131957947162311587) (.negSucc 16131957947162309538)
           (.ofNat 8946636223292261252) (.ofNat 8946636223292263301)
           (.node
            .nil
            335 (.negSucc 15990203251138036234) (.negSucc 15990203251138034185)
            (.ofNat 9197595713458656555) (.ofNat 9197595713458658604)
            .nil))
          336 (.negSucc 15844544776321703377) (.negSucc 15844544776321701328)
          (.ofNat 9446309742543651063) (.ofNat 9446309742543653112)
          (.node
           (.node
            .nil
            337 (.negSucc 15695018083140903642) (.negSucc 15695018083140901593)
            (.ofNat 9692717590584103592) (.ofNat 9692717590584105641)
            .nil)
           338 (.negSucc 15541659676393263297) (.negSucc 15541659676393261248)
           (.ofNat 9936759100637899700) (.ofNat 9936759100637901749)
           (.node
            .nil
            339 (.negSucc 15384506996334321466) (.negSucc 15384506996334319417)
            (.ofNat 10178374693470406340) (.ofNat 10178374693470408389)
            .nil))))
        340 (.negSucc 15223598409537028712) (.negSucc 15223598409537026663)
        (.ofNat 10417505382099887502) (.ofNat 10417505382099889551)
        (.node
         (.node
          (.node
           .nil
           341 (.negSucc 15058973199525098501) (.negSucc 15058973199525096452)
           (.ofNat 10654092786198329818) (.ofNat 10654092786198331867)
           (.node
            .nil
            342 (.negSucc 14890671557182498291) (.negSucc 14890671557182496242)
            (.ofNat 10888079146344162351) (.ofNat 10888079146344164400)
            .nil))
          343 (.negSucc 14718734570941421635) (.negSucc 14718734570941419586)
          (.ofNat 11119407338123390989) (.ofNat 11119407338123393038)
          (.node
           .nil
           344 (.negSucc 14543204216751136746) (.negSucc 14543204216751134697)
           (.ofNat 11348020886075704837) (.ofNat 11348020886075706886)
           (.node
            .nil
            345 (.negSucc 14364123347830160506) (.negSucc 14364123347830158457)
            (.ofNat 11573863977482149886) (.ofNat 11573863977482151935)
            .nil)))
         346 (.negSucc 14181535684204259767) (.negSucc 14181535684204257718)
         (.ofNat 11796881475991003874) (.ofNat 11796881475991005923)
         (.node
          (.node
           .nil
           347 (.negSucc 13995485802032834089) (.negSucc 13995485802032832040)
           (.ofNat 12017018935078525798) (.ofNat 12017018935078527847)
           (.node
            .nil
            348 (.negSucc 13806019122726285740) (.negSucc 13806019122726283691)
            (.ofNat 12234222611341293807) (.ofNat 12234222611341295856)
            .nil))
          349 (.negSucc 13613181901857033778) (.negSucc 13613181901857031729)
          (.ofNat 12448439477616886361) (.ofNat 12448439477616888410)
          (.node
           (.node
            .nil
            350 (.negSucc 13417021217866879442) (.negSucc 13417021217866877393)
            (.ofNat 12659617235929703422) (.ofNat 12659617235929705471)
            .nil)
           351 (.negSucc 13217584960573479788) (.negSucc 13217584960573477739)
           (.ofNat 12867704330258767137) (.ofNat 12867704330258769186)
           (.node
            .nil
            352 (.negSucc 13014921819478735542) (.negSucc 13014921819478733493)
            (.ofNat 13072649959124384940) (.ofNat 13072649959124386989)
            .nil))))))
      353 (.negSucc 12809081271881947520) (.negSucc 12809081271881945471)
      (.ofNat 13274404087990602229) (.ofNat 13274404087990604278)
      (.node
       (.node
        (.node
         (.node
          (.node
           .nil
           354 (.negSucc 12600113570800643605) (.negSucc 12600113570800641556)
           (.ofNat 13472917461480416716) (.ofNat 13472917461480418765)
           (.node
            .nil
            355 (.negSucc 12388069732702025246) (.negSucc 12388069732702023197)
            (.ofNat 13668141615400772310) (.ofNat 13668141615400774359)
            .nil))
          356 (.negSucc 12173001525048028672) (.negSucc 12173001525048026623)
          (.ofNat 13860028888574396769) (.ofNat 13860028888574398818)
          (.node
           .nil
           357 (.negSucc 11954961453657041511) (.negSucc 11954961453657039462)
           (.ofNat 14048532434475594578) (.ofNat 14048532434475596627)
           (.node
            .nil
            358 (.negSucc 11734002749885360267) (.negSucc 11734002749885358218)
            (.ofNat 14233606232667154324) (.ofNat 14233606232667156373)
            .nil)))
         359 (.negSucc 11510179357631518124) (.negSucc 11510179357631516075)
         (.ofNat 14415205100035578415) (.ofNat 14415205100035580464)
         (.node
          (.node
           .nil
           360 (.negSucc 11283545920166655787) (.negSucc 11283545920166653738)
           (.ofNat 14593284701821892223) (.ofNat 14593284701821894272)
           (.node
            .nil
            361 (.negSucc 11054157766794150527) (.negSucc 11054157766794148478)
            (.ofNat 14767801562445339638) (.ofNat 14767801562445341687)
            .nil))
          362 (.negSucc 10822070899341760292) (.negSucc 10822070899341758243)
          (.ofNat 14938713076117322583) (.ofNat 14938713076117324632)
          (.node
           .nil
           363 (.negSucc 10587341978489580641) (.negSucc 10587341978489578592)
           (.ofNat 15105977517242993247) (.ofNat 15105977517242995296)
           (.node
            .nil
            364 (.negSucc 10350028309937152326) (.negSucc 10350028309937150277)
            (.ofNat 15269554050607959640) (.ofNat 15269554050607961689)
            .nil))))
        365 (.negSucc 10110187830413096631) (.negSucc 10110187830413094582)
        (.ofNat 15429402741347617523) (.ofNat 15429402741347619572)
        (.node
         (.node
          (.node
           .nil
           366 (.negSucc 9867879093530694003) (.negSucc 9867879093530691954)
           (.ofNat 15585484564696674858) (.ofNat 15585484564696676907)
           (.node
            .nil
            367 (.negSucc 9623161255492859152) (.negSucc 9623161255492857103)
            (.ofNat 15737761415516488561) (.ofNat 15737761415516490610)
            .nil))
          368 (.negSucc 9376094060650002525) (.negSucc 9376094060650000476)
          (.ofNat 15886196117597887595) (.ofNat 15886196117597889644)
          (.node
           .nil
           369 (.negSucc 9126737826914304009) (.negSucc 9126737826914301960)
           (.ofNat 16030752432737211261) (.ofNat 16030752432737213310)
           (.node
            .nil
            370 (.negSucc 8875153431033959751) (.negSucc 8875153431033957702)
            (.ofNat 16171395069583346888) (.ofNat 16171395069583348937)
            .nil)))
         371 (.negSucc 8621402293730997185) (.negSucc 8621402293730995136)
         (.ofNat 16308089692253607060) (.ofNat 16308089692253609109)
         (.node
          (.node
           .nil
           372 (.negSucc 8365546364706286638) (.negSucc 8365546364706284589)
           (.ofNat 16440802928716342933) (.ofNat 16440802928716344982)
           (.node
            .nil
            373 (.negSucc 8107648107515410355) (.negSucc 8107648107515408306)
            (.ofNat 16569502378938247133) (.ofNat 16569502378938249182)
            .nil))
          374 (.negSucc 7847770484319081252) (.negSucc 7847770484319079203)
          (.ofNat 16694156622794357209) (.ofNat 16694156622794359258)
          (.node
           (.node
            .nil
            375 (.negSucc 7585976940511834381) (.negSucc 7585976940511832332)
            (.ofNat 16814735227738828517) (.ofNat 16814735227738830566)
            .nil)
           376 (.negSucc 7322331389232743792) (.negSucc 7322331389232741743)
           (.ofNat 16931208756234603821) (.ofNat 16931208756234605870)
           (.node
            .nil
            377 (.negSucc 7056898195761946270) (.negSucc 7056898195761944221)
            (.ofNat 17043548772940165775) (.ofNat 17043548772940167824)
            .nil)))))
       378 (.negSucc 6789742161806781316) (.negSucc 6789742161806779267)
       (.ofNat 17151727851651617728) (.ofNat 17151727851651619777)
       (.node
        (.node
         (.node
          (.node
           .nil
           379 (.negSucc 6520928509681383689) (.negSucc 6520928509681381640)
           (.ofNat 17255719581998398068) (.ofNat 17255719581998400117)
           (.node
            .nil
            380 (.negSucc 6250522866383590828) (.negSucc 6250522866383588779)
            (.ofNat 17355498575890993407) (.ofNat 17355498575890995456)
            .nil))
          381 (.negSucc 5978591247573052555) (.negSucc 5978591247573050506)
          (.ofNat 17451040473719076529) (.ofNat 17451040473719078578)
          (.node
           .nil
           382 (.negSucc 5705200041454454566) (.negSucc 5705200041454452517)
           (.ofNat 17542321950298555876) (.ofNat 17542321950298557925)
           (.node
            .nil
            383 (.negSucc 5430415992569790400) (.negSucc 5430415992569788351)
            (.ofNat 17629320720566084721) (.ofNat 17629320720566086770)
            .nil)))
         384 (.negSucc 5154306185503638761) (.negSucc 5154306185503636712)
         (.ofNat 17712015545019639767) (.ofNat 17712015545019641816)
         (.node
          (.node
           .nil
           385 (.negSucc 4876938028505424323) (.negSucc 4876938028505422274)
           (.ofNat 17790386234903840952) (.ofNat 17790386234903843001)
           (.node
            .nil
            386 (.negSucc 4598379237032660399) (.negSucc 4598379237032658350)
            (.ofNat 17864413657138746525) (.ofNat 17864413657138748574)
            .nil))
          387 (.negSucc 4318697817219191172) (.negSucc 4318697817219189123)
          (.ofNat 17934079738990920111) (.ofNat 17934079738990922160)
          (.node
           (.node
            .nil
            388 (.negSucc 4037962049272469453) (.negSucc 4037962049272467404)
            (.ofNat 17999367472485629372) (.ofNat 17999367472485631421)
            .nil)
           389 (.negSucc 3756240470803923315) (.negSucc 3756240470803921266)
           (.ofNat 18060260918559099119) (.ofNat 18060260918559101168)
           (.node
            .nil
            390 (.negSucc 3473601860096481225) (.negSucc 3473601860096479176)
            (.ofNat 18116745210949805128) (.ofNat 18116745210949807177)
            .nil))))
        391 (.negSucc 3190115219313340689) (.negSucc 3190115219313338640)
        (.ofNat 18168806559827858682) (.ofNat 18168806559827860731)
        (.node
         (.node
          (.node
           .nil
           392 (.negSucc 2905849757652079736) (.negSucc 2905849757652077687)
           (.ofNat 18216432255161595763) (.ofNat 18216432255161597812)
           (.node
            .nil
            393 (.negSucc 2620874874448223926) (.negSucc 2620874874448221877)
            (.ofNat 18259610669820548994) (.ofNat 18259610669820551043)
            .nil))
          394 (.negSucc 2335260142232393915) (.negSucc 2335260142232391866)
          (.ofNat 18298331262414044790) (.ofNat 18298331262414046839)
          (.node
           .nil
           395 (.negSucc 2049075289745169906) (.negSucc 2049075289745167857)
           (.ofNat 18332584579864732703) (.ofNat 18332584579864734752)
           (.node
            .nil
            396 (.negSucc 1762390184913819692) (.negSucc 1762390184913817643)
            (.ofNat 18362362259716418684) (.ofNat 18362362259716420733)
            .nil)))
         397 (.negSucc 1475274817795046258) (.negSucc 1475274817795044209)
         (.ofNat 18387657032175638822) (.ofNat 18387657032175640871)
         (.node
          (.node
           .nil
           398 (.negSucc 1187799283487919235) (.negSucc 1187799283487917186)
           (.ofNat 18408462721886475164) (.ofNat 18408462721886477213)
           (.node
            .nil
            399 (.negSucc 900033765021161769) (.negSucc 900033765021159720)
            (.ofNat 18424774249438180286) (.ofNat 18424774249438182335)
            .nil))
          400 (.negSucc 612048516218970625) (.negSucc 612048516218968576)
          (.ofNat 18436587632605242586) (.ofNat 18436587632605244635)
          (.node
           (.node
            .nil
            401 (.negSucc 323913844549552584) (.negSucc 323913844549550535)
            (.ofNat 18443899987319589524) (.ofNat 18443899987319591573)
            .nil)
           402 (.negSucc 35700093960564440) (.negSucc 35700093960562391)
           (.ofNat 18446709528374691481) (.ofNat 18446709528374693530)
           (.node
            .nil
            403 (.ofNat 252522372294352952) (.ofNat 252522372294355001)
            (.ofNat 18445015569861394328) (.ofNat 18445015569861396377)
            .nil)))))))))

/-- **The table check**: every entry contains `sinCos 64 ⟨j·2^58, j·2^58⟩ 3 6`. -/
theorem tab_ok : checkTab 6 tab = true := by decide +kernel

/-- info: 'Sausage.Cert.Fast.tab_ok' depends on axioms: [propext] -/
#guard_msgs in
#print axioms tab_ok

/-! #### Leibniz brackets on `[0, 1]` from one partial-sum run

`Trig.lean`'s `sinUnit`/`cosUnit` evaluate `S_{2m}` and `S_{2m+1}` by two separate runs. Here one
run of `2m` steps gives `S_{2m+1}` and its last term `x^{4m+1}/(4m+1)!` (`sinPSAux_mem`), and
`S_{2m} = S_{2m+1} − term`: half the work, same bracket `S_{2m} ≤ sin ≤ S_{2m+1}`. -/

theorem sinPartial_odd (x : ℝ) (m : Nat) : sinPartial x (0 + 1 + 2 * m) =
    sinPartial x (2 * m) + x ^ (2 * (0 + 2 * m) + 1) / ((2 * (0 + 2 * m) + 1).factorial : ℝ) := by
  rw [show 0 + 1 + 2 * m = 2 * m + 1 by ring, show 0 + 2 * m = 2 * m by ring]
  unfold sinPartial
  rw [Finset.sum_range_succ, pow_mul]
  simp

theorem cosPartial_odd (x : ℝ) (m : Nat) : cosPartial x (0 + 1 + 2 * m) =
    cosPartial x (2 * m) + x ^ (2 * (0 + 2 * m)) / ((2 * (0 + 2 * m)).factorial : ℝ) := by
  rw [show 0 + 1 + 2 * m = 2 * m + 1 by ring, show 0 + 2 * m = 2 * m by ring]
  unfold cosPartial
  rw [Finset.sum_range_succ, pow_mul]
  simp

/-- `sin` on `X ⊆ [0, 1]` with `m` term pairs, one run; `[-1, 1]` outside. -/
def sinU (p : Nat) (X : DI) (m : Nat) : DI :=
  if 0 ≤ X.lo ∧ X.hi ≤ twoPow p then
    let r := sinPSAux p (mul p X X) (2 * m) 0 (X, X)
    ⟨isub r.1.lo r.2.hi, r.1.hi⟩
  else ⟨-twoPow p, twoPow p⟩

/-- `cos` on `X ⊆ [0, 1]` with `m` term pairs, one run; `[-1, 1]` outside. -/
def cosU (p : Nat) (X : DI) (m : Nat) : DI :=
  if 0 ≤ X.lo ∧ X.hi ≤ twoPow p then
    let r := cosPSAux p (mul p X X) (2 * m) 0 (ofInt p 1, ofInt p 1)
    ⟨isub r.1.lo r.2.hi, r.1.hi⟩
  else ⟨-twoPow p, twoPow p⟩

theorem unit_bounds {p : Nat} {X : DI} {x : ℝ} (hX : Mem p X x)
    (h : 0 ≤ X.lo ∧ X.hi ≤ twoPow p) : 0 ≤ x ∧ x ≤ 1 := by
  refine ⟨hX.nonneg_of_lo_nonneg h.1, hX.2.trans ?_⟩
  rw [div_le_one (twoPow_cast_pos p), ← twoPow_cast]
  exact_mod_cast h.2

theorem mem_sinU {p : Nat} {X : DI} {x : ℝ} (hX : Mem p X x) (m : Nat) :
    Mem p (sinU p X m) (Real.sin x) := by
  unfold sinU
  split_ifs with h
  · obtain ⟨h0, h1⟩ := unit_bounds hX h
    have hX2 : Mem p (mul p X X) (x ^ 2) := by rw [sq]; exact mem_mul hX hX
    have h0s : Mem p X (sinPartial x (0 + 1)) := by simpa [sinPartial] using hX
    have h0t : Mem p X (x ^ (2 * 0 + 1) / ((2 * 0 + 1).factorial : ℝ)) := by simpa using hX
    have hr := sinPSAux_mem hX2 (2 * m) 0 X X h0s h0t
    rw [sinPartial_odd] at hr
    have hlo := (mem_sub hr.1 hr.2).1
    simp only [add_sub_cancel_right] at hlo
    refine ⟨?_, (sin_le_sinPartial h0 h1 m).trans ?_⟩
    · exact hlo.trans (sinPartial_le_sin h0 h1 m)
    · have := hr.1.2
      rwa [← sinPartial_odd, show 0 + 1 + 2 * m = 2 * m + 1 by ring] at this
  · exact mem_trivial_unit p (Real.neg_one_le_sin x) (Real.sin_le_one x)

theorem mem_cosU {p : Nat} {X : DI} {x : ℝ} (hX : Mem p X x) (m : Nat) :
    Mem p (cosU p X m) (Real.cos x) := by
  unfold cosU
  split_ifs with h
  · obtain ⟨h0, h1⟩ := unit_bounds hX h
    have hX2 : Mem p (mul p X X) (x ^ 2) := by rw [sq]; exact mem_mul hX hX
    have h0s : Mem p (ofInt p 1) (cosPartial x (0 + 1)) := by
      simpa [cosPartial] using mem_ofInt p 1
    have h0t : Mem p (ofInt p 1) (x ^ (2 * 0) / ((2 * 0).factorial : ℝ)) := by
      simpa using mem_ofInt p 1
    have hr := cosPSAux_mem hX2 (2 * m) 0 _ _ h0s h0t
    rw [cosPartial_odd] at hr
    have hlo := (mem_sub hr.1 hr.2).1
    simp only [add_sub_cancel_right] at hlo
    refine ⟨?_, (cos_le_cosPartial h0 h1 m).trans ?_⟩
    · exact hlo.trans (cosPartial_le_cos h0 h1 m)
    · have := hr.1.2
      rwa [← cosPartial_odd, show 0 + 1 + 2 * m = 2 * m + 1 by ring] at this
  · exact mem_trivial_unit p (Real.neg_one_le_cos x) (Real.cos_le_one x)

/-- Rescale an enclosure from scale `64` to scale `p ≤ 64`, outward. -/
theorem mem_rescale {p : Nat} (hp : p ≤ 64) {I : DI} {x : ℝ} (h : Mem 64 I x) :
    Mem p (halve I (64 - p)) x := by
  have h2 : (2 : ℝ) ^ 64 = 2 ^ p * 2 ^ (64 - p) := by
    rw [← pow_add, Nat.add_sub_cancel' hp]
  have h2p := twoPow_cast_pos p
  have h2k := twoPow_cast_pos (64 - p)
  have hI : Mem p I (x * 2 ^ (64 - p)) := by
    obtain ⟨h1, h3⟩ := h
    rw [h2] at h1 h3
    constructor
    · rw [div_le_iff₀ h2p]
      rw [div_le_iff₀ (by positivity)] at h1
      linarith
    · rw [le_div_iff₀ h2p]
      rw [le_div_iff₀ (by positivity)] at h3
      linarith
  have := mem_halve (64 - p) hI
  rwa [mul_div_assoc, div_self h2k.ne', mul_one] at this

/-- **`sinCosTab`** — `(sin x, cos x)` for `x ∈ X`: the table node `j/64 ≤ X.lo` below `X.lo`,
`h = x − j/64 ∈ [X.lo − n_j, X.hi − n_j]` (`⊆ [0, 2^-6 + width]`), `sin h`, `cos h` from the
one-run Leibniz brackets with `m` term pairs (`m = 2` suffices at `p = 48`: the bracket widths
are `h⁹/9!`, `h⁸/8!` `≤ 10⁻¹⁹` at `h = 2^-6`), and `sin (n + h)`, `cos (n + h)` by angle addition
with the table bracket rescaled from 64 to `p` outward. Needs `6 ≤ p ≤ 64` and `X.lo ≥ 0`; the
trivial pair otherwise, and wherever the lookup or `h ≤ 1` fails, so `mem_sinCosTab` has no side
condition. Accurate for `X ⊆ [0, 404/64)`; wider/farther `X` give sound but trivial results. -/
def sinCosTab (p : Nat) (X : DI) (m : Nat) : DI × DI :=
  if 6 ≤ p ∧ p ≤ 64 ∧ 0 ≤ X.lo then
    match tab.find (fdiv X.lo (twoPow (p - 6))).toNat with
    | some e =>
      let n : Int := (e.j : Int) * twoPow (p - 6)
      let H : DI := ⟨isub X.lo n, isub X.hi n⟩
      let sh := sinU p H m
      let ch := cosU p H m
      let sn := halve ⟨e.sl, e.sh⟩ (64 - p)
      let cn := halve ⟨e.cl, e.ch⟩ (64 - p)
      (add (mul p sn ch) (mul p cn sh), sub (mul p cn ch) (mul p sn sh))
    | none => (⟨-twoPow p, twoPow p⟩, ⟨-twoPow p, twoPow p⟩)
  else (⟨-twoPow p, twoPow p⟩, ⟨-twoPow p, twoPow p⟩)

theorem mem_sinCosTab {p : Nat} {X : DI} {x : ℝ} (hX : Mem p X x) (m : Nat) :
    Mem p (sinCosTab p X m).1 (Real.sin x) ∧ Mem p (sinCosTab p X m).2 (Real.cos x) := by
  unfold sinCosTab
  split_ifs with hp
  · obtain ⟨hp6, hp64, -⟩ := hp
    split
    · next e he =>
      have hg := find_good tab tab_ok e he
      have h2p := twoPow_cast_pos p
      -- the node as a real number
      have hn : (((e.j : Int) * twoPow (p - 6) : Int) : ℝ) / 2 ^ p = (e.j : ℝ) / 64 := by
        have h26 : (2 : ℝ) ^ p = 2 ^ (p - 6) * 64 := by
          rw [show (64 : ℝ) = 2 ^ 6 by norm_num, ← pow_add, Nat.sub_add_cancel hp6]
        push_cast
        rw [twoPow_cast, h26]
        field_simp
      have hH : Mem p ⟨isub X.lo ((e.j : Int) * twoPow (p - 6)),
          isub X.hi ((e.j : Int) * twoPow (p - 6))⟩ (x - (e.j : ℝ) / 64) := by
        have := mem_sub hX (mem_point (p := p) ((e.j : Int) * twoPow (p - 6)))
        rw [hn] at this
        exact this
      have hs := mem_sinU hH m
      have hc := mem_cosU hH m
      have hsn := mem_rescale hp64 hg.1
      have hcn := mem_rescale hp64 hg.2
      have hx : x = (e.j : ℝ) / 64 + (x - (e.j : ℝ) / 64) := by ring
      constructor
      · rw [hx, Real.sin_add]; exact mem_add (mem_mul hsn hc) (mem_mul hcn hs)
      · rw [hx, Real.cos_add]; exact mem_sub (mem_mul hcn hc) (mem_mul hsn hs)
    · exact ⟨mem_trivial_unit p (Real.neg_one_le_sin x) (Real.sin_le_one x),
        mem_trivial_unit p (Real.neg_one_le_cos x) (Real.cos_le_one x)⟩
  · exact ⟨mem_trivial_unit p (Real.neg_one_le_sin x) (Real.sin_le_one x),
      mem_trivial_unit p (Real.neg_one_le_cos x) (Real.cos_le_one x)⟩

/-- info: 'Sausage.Cert.Fast.mem_sinCosTab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mem_sinCosTab

/-- **`acosFast'`** — `acosFastG` with `sinCosTab p ⟨y, y⟩ m` as the evaluator (`m = 2` term
pairs suffice at `p = 48`). -/
def acosFast' (p m sl : Nat) (Z : DI) : DI × Bool :=
  acosFastG p sl (fun y => sinCosTab p ⟨y, y⟩ m) Z

theorem mem_acosFast' {p m sl : Nat} {Z : DI} {z : ℝ} (hZ : Mem p Z z)
    (hg : (acosFast' p m sl Z).2 = true) : Mem p (acosFast' p m sl Z).1 (Real.arccos z) :=
  mem_acosFastG (fun y => mem_sinCosTab (mem_point (p := p) y) m) hZ hg

/-- info: 'Sausage.Cert.Fast.mem_acosFast'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mem_acosFast'

/-! #### Point evaluation: the Leibniz brackets `S₄ ≤ sin ≤ S₅`, `C₄ ≤ cos ≤ C₅` in exact `Int`

For a dyadic point `x = t/2^p ∈ [0, 1]` the partial sums are evaluated exactly over a common
denominator (`9!·2^{9p}`, `8!·2^{8p}`) and rounded outward once: no interval products, about a
dozen big-integer operations instead of `sinU`/`cosU`'s interval recursions. -/

theorem sinPartial_five (x : ℝ) :
    sinPartial x 5 = x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 := by
  simp [sinPartial, Finset.sum_range_succ, Nat.factorial]; ring

theorem sinPartial_four (x : ℝ) :
    sinPartial x 4 = x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 := by
  simp [sinPartial, Finset.sum_range_succ, Nat.factorial]; ring

theorem cosPartial_five (x : ℝ) :
    cosPartial x 5 = 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 := by
  simp [cosPartial, Finset.sum_range_succ, Nat.factorial]; ring

theorem cosPartial_four (x : ℝ) :
    cosPartial x 4 = 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 := by
  simp [cosPartial, Finset.sum_range_succ, Nat.factorial]; ring

/-- `sin (t/2^p)` for a point `0 ≤ t ≤ 2^p`: `[S₄, S₅]`, exact numerators over `9!·2^{8p}` (at
scale `p`); `[-1, 1]` outside. -/
def sinPt (p : Nat) (t : Int) : DI :=
  if ile 0 t && ile t (twoPow p) then
    let u := t * t
    let u2 := u * u
    let pos := 362880 * twoPow (8 * p) + 3024 * u2 * twoPow (4 * p)
    let neg := 60480 * u * twoPow (6 * p) + 72 * (u2 * u) * twoPow (2 * p)
    let d := 362880 * twoPow (8 * p)
    ⟨fdiv (t * isub pos neg) d, cdiv (t * (isub pos neg + u2 * u2)) d⟩
  else ⟨-twoPow p, twoPow p⟩

/-- `cos (t/2^p)` for a point `0 ≤ t ≤ 2^p`: `[C₄, C₅]`, exact numerators over `8!·2^{7p}`. -/
def cosPt (p : Nat) (t : Int) : DI :=
  if ile 0 t && ile t (twoPow p) then
    let u := t * t
    let u2 := u * u
    let pos := 40320 * twoPow (8 * p) + 1680 * u2 * twoPow (4 * p)
    let neg := 20160 * u * twoPow (6 * p) + 56 * (u2 * u) * twoPow (2 * p)
    let d := 40320 * twoPow (7 * p)
    ⟨fdiv (isub pos neg) d, cdiv (isub pos neg + u2 * u2) d⟩
  else ⟨-twoPow p, twoPow p⟩

theorem pt_bounds {p : Nat} {t : Int} (h : (ile 0 t && ile t (twoPow p)) = true) :
    0 ≤ (t : ℝ) / 2 ^ p ∧ (t : ℝ) / 2 ^ p ≤ 1 := by
  simp only [Bool.and_eq_true, ile_iff] at h
  have h2p := twoPow_cast_pos p
  refine ⟨div_nonneg (by exact_mod_cast h.1) h2p.le, ?_⟩
  rw [div_le_one h2p, ← twoPow_cast]
  exact_mod_cast h.2

theorem mem_sinPt (p : Nat) (t : Int) : Mem p (sinPt p t) (Real.sin ((t : ℝ) / 2 ^ p)) := by
  unfold sinPt
  split_ifs with h
  · obtain ⟨h0, h1⟩ := pt_bounds h
    have hd : (0 : Int) < 362880 * twoPow (8 * p) := by have := twoPow_pos (8 * p); omega
    have h2p := twoPow_cast_pos p
    refine mem_of_num hd ?_ ?_
    · refine le_trans (le_of_eq ?_) ((sinPartial_le_sin h0 h1 2).trans_eq' rfl)
      rw [show 2 * 2 = 4 from rfl, sinPartial_four]
      simp only [isub_eq]; push_cast; simp only [twoPow_cast]
      field_simp; ring
    · refine (sin_le_sinPartial h0 h1 2).trans (le_of_eq ?_)
      rw [show 2 * 2 + 1 = 5 from rfl, sinPartial_five]
      simp only [isub_eq]; push_cast; simp only [twoPow_cast]
      field_simp; ring
  · exact mem_trivial_unit p (Real.neg_one_le_sin _) (Real.sin_le_one _)

theorem mem_cosPt (p : Nat) (t : Int) : Mem p (cosPt p t) (Real.cos ((t : ℝ) / 2 ^ p)) := by
  unfold cosPt
  split_ifs with h
  · obtain ⟨h0, h1⟩ := pt_bounds h
    have hd : (0 : Int) < 40320 * twoPow (7 * p) := by have := twoPow_pos (7 * p); omega
    have h2p := twoPow_cast_pos p
    refine mem_of_num hd ?_ ?_
    · refine le_trans (le_of_eq ?_) (cosPartial_le_cos h0 h1 2)
      rw [show 2 * 2 = 4 from rfl, cosPartial_four]
      simp only [isub_eq]; push_cast; simp only [twoPow_cast]
      field_simp; ring
    · refine (cos_le_cosPartial h0 h1 2).trans (le_of_eq ?_)
      rw [show 2 * 2 + 1 = 5 from rfl, cosPartial_five]
      simp only [isub_eq]; push_cast; simp only [twoPow_cast]
      field_simp; ring
  · exact mem_trivial_unit p (Real.neg_one_le_cos _) (Real.cos_le_one _)

/-- **`sinCosPt`** — `(sin, cos)` at the dyadic point `y/2^p ∈ [0, 404/64)`: table node `j/64`
below it, `t = y − j·2^{p−6}` (`h = t/2^p ∈ [0, 2^-6)`), `sinPt`/`cosPt` for `h` (bracket widths
`h⁹/9!`, `h⁸/8!`), angle addition with the rescaled table bracket. Needs `6 ≤ p ≤ 64`, `y ≥ 0`;
the trivial pair otherwise (no side condition in `mem_sinCosPt`). -/
def sinCosPt (p : Nat) (y : Int) : DI × DI :=
  if 6 ≤ p ∧ p ≤ 64 ∧ 0 ≤ y then
    match tab.find (fdiv y (twoPow (p - 6))).toNat with
    | some e =>
      let t := isub y ((e.j : Int) * twoPow (p - 6))
      let sh := sinPt p t
      let ch := cosPt p t
      let sn := halve ⟨e.sl, e.sh⟩ (64 - p)
      let cn := halve ⟨e.cl, e.ch⟩ (64 - p)
      (add (mul p sn ch) (mul p cn sh), sub (mul p cn ch) (mul p sn sh))
    | none => (⟨-twoPow p, twoPow p⟩, ⟨-twoPow p, twoPow p⟩)
  else (⟨-twoPow p, twoPow p⟩, ⟨-twoPow p, twoPow p⟩)

theorem mem_sinCosPt (p : Nat) (y : Int) :
    Mem p (sinCosPt p y).1 (Real.sin ((y : ℝ) / 2 ^ p)) ∧
      Mem p (sinCosPt p y).2 (Real.cos ((y : ℝ) / 2 ^ p)) := by
  unfold sinCosPt
  split_ifs with hp
  · obtain ⟨hp6, hp64, -⟩ := hp
    split
    · next e he =>
      have hg := find_good tab tab_ok e he
      have hn : (((e.j : Int) * twoPow (p - 6) : Int) : ℝ) / 2 ^ p = (e.j : ℝ) / 64 := by
        have h26 : (2 : ℝ) ^ p = 2 ^ (p - 6) * 64 := by
          rw [show (64 : ℝ) = 2 ^ 6 by norm_num, ← pow_add, Nat.sub_add_cancel hp6]
        push_cast
        rw [twoPow_cast, h26]
        field_simp
      have ht : ((isub y ((e.j : Int) * twoPow (p - 6)) : Int) : ℝ) / 2 ^ p =
          (y : ℝ) / 2 ^ p - (e.j : ℝ) / 64 := by
        rw [isub_eq, Int.cast_sub, sub_div, hn]
      have hs := mem_sinPt p (isub y ((e.j : Int) * twoPow (p - 6)))
      have hc := mem_cosPt p (isub y ((e.j : Int) * twoPow (p - 6)))
      rw [ht] at hs hc
      have hsn := mem_rescale hp64 hg.1
      have hcn := mem_rescale hp64 hg.2
      have hx : (y : ℝ) / 2 ^ p = (e.j : ℝ) / 64 + ((y : ℝ) / 2 ^ p - (e.j : ℝ) / 64) := by ring
      constructor
      · rw [hx, Real.sin_add]; exact mem_add (mem_mul hsn hc) (mem_mul hcn hs)
      · rw [hx, Real.cos_add]; exact mem_sub (mem_mul hcn hc) (mem_mul hsn hs)
    · exact ⟨mem_trivial_unit p (Real.neg_one_le_sin _) (Real.sin_le_one _),
        mem_trivial_unit p (Real.neg_one_le_cos _) (Real.cos_le_one _)⟩
  · exact ⟨mem_trivial_unit p (Real.neg_one_le_sin _) (Real.sin_le_one _),
      mem_trivial_unit p (Real.neg_one_le_cos _) (Real.cos_le_one _)⟩

/-- info: 'Sausage.Cert.Fast.mem_sinCosPt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mem_sinCosPt

/-- **`acosFastPt`** — `acosFastG` with the table point evaluator `sinCosPt p` (the fastest
variant; `acosFast'` below uses the interval `sinCosTab`). -/
def acosFastPt (p sl : Nat) (Z : DI) : DI × Bool :=
  acosFastG p sl (sinCosPt p) Z

theorem mem_acosFastPt {p sl : Nat} {Z : DI} {z : ℝ} (hZ : Mem p Z z)
    (hg : (acosFastPt p sl Z).2 = true) : Mem p (acosFastPt p sl Z).1 (Real.arccos z) :=
  mem_acosFastG (mem_sinCosPt p) hZ hg

/-- info: 'Sausage.Cert.Fast.mem_acosFastPt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mem_acosFastPt

end Sausage.Cert.Fast
