module

public import SausageLean.Cert.Dyadic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

/-!
# Verified enclosures of `sin`, `cos`

For `0 ≤ x ≤ 1` the Taylor series of `sin` and `cos` are alternating with antitone terms, so
Mathlib's `Antitone.tendsto_le_alternating_series` / `Antitone.alternating_series_le_tendsto`
give, with no remainder term,

  `S_{2m}(x) ≤ sin x ≤ S_{2m+1}(x)`,  `C_{2m}(x) ≤ cos x ≤ C_{2m+1}(x)`

for the partial sums `S_n(x) = Σ_{k<n} (-1)^k x^{2k+1}/(2k+1)!` and
`C_n(x) = Σ_{k<n} (-1)^k x^{2k}/(2k)!`.
The checker evaluates the two partial sums in interval arithmetic (`Dyadic.lean`), which is sound
for every `x` in the input interval, and takes the lower end of the even one and the upper end
of the odd one. Arguments in `[0, 2^k]` are reduced by `k` halvings and recovered by `k`
double-angle steps (`Real.sin_two_mul`, `Real.cos_two_mul`).

Every function here carries its validity guard inside (an out-of-range input returns the
trivial enclosure `[-1, 1]`), so the `Mem` lemmas have no side conditions.
-/

namespace Sausage.Cert

open Finset

/-! ### The partial sums over the reals and their bracketing of `sin`/`cos` -/

/-- `S_n(x) = Σ_{k<n} (-1)^k x^{2k+1}/(2k+1)!`. -/
noncomputable def sinPartial (x : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ range n, (-1 : ℝ) ^ k * (x ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ))

/-- `C_n(x) = Σ_{k<n} (-1)^k x^{2k}/(2k)!`. -/
noncomputable def cosPartial (x : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ range n, (-1 : ℝ) ^ k * (x ^ (2 * k) / ((2 * k).factorial : ℝ))

/-- The odd-power terms are antitone in `k` for `0 ≤ x ≤ 1`. -/
theorem sinTerm_antitone {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    Antitone fun k : ℕ => x ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) := by
  refine antitone_nat_of_succ_le fun k => ?_
  have hfpos : (0 : ℝ) < ((2 * k + 1).factorial : ℝ) := by positivity
  have hfpos' : (0 : ℝ) < ((2 * (k + 1) + 1).factorial : ℝ) := by positivity
  have hfle : ((2 * k + 1).factorial : ℝ) ≤ ((2 * (k + 1) + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (by omega)
  have hxle : x ^ (2 * (k + 1) + 1) ≤ x ^ (2 * k + 1) :=
    pow_le_pow_of_le_one h0 h1 (by omega)
  calc x ^ (2 * (k + 1) + 1) / ((2 * (k + 1) + 1).factorial : ℝ)
      ≤ x ^ (2 * k + 1) / ((2 * (k + 1) + 1).factorial : ℝ) :=
        div_le_div_of_nonneg_right hxle hfpos'.le
    _ ≤ x ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hfpos hfle

/-- The even-power terms are antitone in `k` for `0 ≤ x ≤ 1`. -/
theorem cosTerm_antitone {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    Antitone fun k : ℕ => x ^ (2 * k) / ((2 * k).factorial : ℝ) := by
  refine antitone_nat_of_succ_le fun k => ?_
  have hfpos : (0 : ℝ) < ((2 * k).factorial : ℝ) := by positivity
  have hfpos' : (0 : ℝ) < ((2 * (k + 1)).factorial : ℝ) := by positivity
  have hfle : ((2 * k).factorial : ℝ) ≤ ((2 * (k + 1)).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (by omega)
  have hxle : x ^ (2 * (k + 1)) ≤ x ^ (2 * k) := pow_le_pow_of_le_one h0 h1 (by omega)
  calc x ^ (2 * (k + 1)) / ((2 * (k + 1)).factorial : ℝ)
      ≤ x ^ (2 * k) / ((2 * (k + 1)).factorial : ℝ) := div_le_div_of_nonneg_right hxle hfpos'.le
    _ ≤ x ^ (2 * k) / ((2 * k).factorial : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hfpos hfle

/-- The partial sums converge to `sin x` (restated from `Real.hasSum_sin`). -/
theorem tendsto_sinPartial (x : ℝ) :
    Filter.Tendsto (fun n => ∑ i ∈ range n,
      (-1 : ℝ) ^ i * (x ^ (2 * i + 1) / ((2 * i + 1).factorial : ℝ)))
      Filter.atTop (nhds (Real.sin x)) := by
  have h := (Real.hasSum_sin x).tendsto_sum_nat
  refine h.congr fun n => ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem tendsto_cosPartial (x : ℝ) :
    Filter.Tendsto (fun n => ∑ i ∈ range n,
      (-1 : ℝ) ^ i * (x ^ (2 * i) / ((2 * i).factorial : ℝ)))
      Filter.atTop (nhds (Real.cos x)) := by
  have h := (Real.hasSum_cos x).tendsto_sum_nat
  refine h.congr fun n => ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- **The Leibniz bracket for `sin`** on `[0, 1]`: `S_{2m} ≤ sin x ≤ S_{2m+1}`. -/
theorem sinPartial_le_sin {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) (m : ℕ) :
    sinPartial x (2 * m) ≤ Real.sin x :=
  (sinTerm_antitone h0 h1).alternating_series_le_tendsto (tendsto_sinPartial x) m

theorem sin_le_sinPartial {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) (m : ℕ) :
    Real.sin x ≤ sinPartial x (2 * m + 1) :=
  (sinTerm_antitone h0 h1).tendsto_le_alternating_series (tendsto_sinPartial x) m

/-- **The Leibniz bracket for `cos`** on `[0, 1]`: `C_{2m} ≤ cos x ≤ C_{2m+1}`. -/
theorem cosPartial_le_cos {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) (m : ℕ) :
    cosPartial x (2 * m) ≤ Real.cos x :=
  (cosTerm_antitone h0 h1).alternating_series_le_tendsto (tendsto_cosPartial x) m

theorem cos_le_cosPartial {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) (m : ℕ) :
    Real.cos x ≤ cosPartial x (2 * m + 1) :=
  (cosTerm_antitone h0 h1).tendsto_le_alternating_series (tendsto_cosPartial x) m

/-! ### Interval evaluation of the partial sums -/

namespace DI

/-- `sinPS p X n` encloses `S_n(x)` for every `x ∈ X`: the terms are built by
`t_{k+1} = t_k · X² / ((2k+2)(2k+3))`, `t_0 = X`, and summed with alternating signs. The
accumulator pair is `(sum, term)`; `k` counts the terms already added. -/
def sinPSAux (p : Nat) (X2 : DI) : Nat → Nat → DI × DI → DI × DI
  | 0, _, acc => acc
  | n + 1, k, (s, t) =>
    let t' := divNat (mul p t X2) ((2 * k + 2) * (2 * k + 3))
    let s' := if k % 2 = 0 then sub s t' else add s t'
    sinPSAux p X2 n (k + 1) (s', t')

def sinPS (p : Nat) (X : DI) (n : Nat) : DI :=
  match n with
  | 0 => ofInt p 0
  | n + 1 => (sinPSAux p (mul p X X) n 0 (X, X)).1

/-- `cosPS p X n` encloses `C_n(x)`: `t_0 = 1`, `t_{k+1} = t_k · X² / ((2k+1)(2k+2))`. -/
def cosPSAux (p : Nat) (X2 : DI) : Nat → Nat → DI × DI → DI × DI
  | 0, _, acc => acc
  | n + 1, k, (s, t) =>
    let t' := divNat (mul p t X2) ((2 * k + 1) * (2 * k + 2))
    let s' := if k % 2 = 0 then sub s t' else add s t'
    cosPSAux p X2 n (k + 1) (s', t')

def cosPS (p : Nat) (X : DI) (n : Nat) : DI :=
  match n with
  | 0 => ofInt p 0
  | n + 1 => (cosPSAux p (mul p X X) n 0 (ofInt p 1, ofInt p 1)).1

/-- The invariant of `sinPSAux`: if `(s, t)` encloses `(S_{k+1}(x), x^{2k+1}/(2k+1)!)` then after
`n` more steps the pair encloses `(S_{k+1+n}(x), x^{2(k+n)+1}/(2(k+n)+1)!)`. -/
theorem sinPSAux_mem {p : Nat} {X2 : DI} {x : ℝ} (hX2 : Mem p X2 (x ^ 2)) (n : Nat) :
    ∀ (k : Nat) (s t : DI), Mem p s (sinPartial x (k + 1)) →
      Mem p t (x ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) →
      Mem p (sinPSAux p X2 n k (s, t)).1 (sinPartial x (k + 1 + n)) ∧
        Mem p (sinPSAux p X2 n k (s, t)).2
          (x ^ (2 * (k + n) + 1) / ((2 * (k + n) + 1).factorial : ℝ)) := by
  induction n with
  | zero =>
    intro k s t hs ht
    simpa [sinPSAux] using ⟨hs, ht⟩
  | succ n ih =>
    intro k s t hs ht
    -- the next term
    have hfac : ((2 * (k + 1) + 1).factorial : ℝ) =
        ((2 * k + 1).factorial : ℝ) * (((2 * k + 2) * (2 * k + 3) : ℕ) : ℝ) := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by ring, Nat.factorial_succ,
        show 2 * k + 2 = (2 * k + 1) + 1 by ring, Nat.factorial_succ]
      push_cast
      ring
    have ht' : Mem p (divNat (mul p t X2) ((2 * k + 2) * (2 * k + 3)))
        (x ^ (2 * (k + 1) + 1) / ((2 * (k + 1) + 1).factorial : ℝ)) := by
      have h := mem_divNat (p := p) (n := (2 * k + 2) * (2 * k + 3)) (by positivity)
        (mem_mul ht hX2)
      convert h using 1
      rw [hfac]
      have h1 : ((2 * k + 1).factorial : ℝ) ≠ 0 := by positivity
      have h2 : (((2 * k + 2) * (2 * k + 3) : ℕ) : ℝ) ≠ 0 := by positivity
      rw [show x ^ (2 * (k + 1) + 1) = x ^ (2 * k + 1) * x ^ 2 by ring]
      field_simp
    -- the next partial sum
    have hs' : Mem p (if k % 2 = 0 then sub s (divNat (mul p t X2) ((2 * k + 2) * (2 * k + 3)))
        else add s (divNat (mul p t X2) ((2 * k + 2) * (2 * k + 3))))
        (sinPartial x (k + 1 + 1)) := by
      have hstep : sinPartial x (k + 1 + 1) = sinPartial x (k + 1) +
          (-1 : ℝ) ^ (k + 1) * (x ^ (2 * (k + 1) + 1) / ((2 * (k + 1) + 1).factorial : ℝ)) := by
        unfold sinPartial
        rw [Finset.sum_range_succ]
      rw [hstep]
      rcases Nat.even_or_odd k with hk | hk
      · have hk2 : k % 2 = 0 := Nat.even_iff.1 hk
        simp only [hk2, ↓reduceIte, (hk.add_one).neg_one_pow, neg_one_mul, ← sub_eq_add_neg]
        exact mem_sub hs ht'
      · have hk2 : ¬ k % 2 = 0 := by rw [Nat.odd_iff] at hk; omega
        simp only [hk2, ↓reduceIte, (hk.add_one).neg_one_pow, one_mul]
        exact mem_add hs ht'
    have := ih (k + 1) _ _ hs' ht'
    simp only [sinPSAux]
    rw [show k + 1 + (n + 1) = k + 1 + 1 + n by ring,
      show k + (n + 1) = k + 1 + n by ring]
    exact this

theorem mem_sinPS {p : Nat} {X : DI} {x : ℝ} (hX : Mem p X x) (n : Nat) :
    Mem p (sinPS p X n) (sinPartial x n) := by
  cases n with
  | zero => simpa [sinPS, sinPartial] using mem_ofInt p 0
  | succ n =>
    have hX2 : Mem p (mul p X X) (x ^ 2) := by rw [sq]; exact mem_mul hX hX
    have h0s : Mem p X (sinPartial x (0 + 1)) := by
      simpa [sinPartial] using hX
    have h0t : Mem p X (x ^ (2 * 0 + 1) / ((2 * 0 + 1).factorial : ℝ)) := by simpa using hX
    have := (sinPSAux_mem hX2 n 0 X X h0s h0t).1
    rw [show 0 + 1 + n = n + 1 by ring] at this
    simpa [sinPS] using this

theorem cosPSAux_mem {p : Nat} {X2 : DI} {x : ℝ} (hX2 : Mem p X2 (x ^ 2)) (n : Nat) :
    ∀ (k : Nat) (s t : DI), Mem p s (cosPartial x (k + 1)) →
      Mem p t (x ^ (2 * k) / ((2 * k).factorial : ℝ)) →
      Mem p (cosPSAux p X2 n k (s, t)).1 (cosPartial x (k + 1 + n)) ∧
        Mem p (cosPSAux p X2 n k (s, t)).2
          (x ^ (2 * (k + n)) / ((2 * (k + n)).factorial : ℝ)) := by
  induction n with
  | zero =>
    intro k s t hs ht
    simpa [cosPSAux] using ⟨hs, ht⟩
  | succ n ih =>
    intro k s t hs ht
    have hfac : ((2 * (k + 1)).factorial : ℝ) =
        ((2 * k).factorial : ℝ) * (((2 * k + 1) * (2 * k + 2) : ℕ) : ℝ) := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      ring
    have ht' : Mem p (divNat (mul p t X2) ((2 * k + 1) * (2 * k + 2)))
        (x ^ (2 * (k + 1)) / ((2 * (k + 1)).factorial : ℝ)) := by
      have h := mem_divNat (p := p) (n := (2 * k + 1) * (2 * k + 2)) (by positivity)
        (mem_mul ht hX2)
      convert h using 1
      rw [hfac]
      have h1 : ((2 * k).factorial : ℝ) ≠ 0 := by positivity
      have h2 : (((2 * k + 1) * (2 * k + 2) : ℕ) : ℝ) ≠ 0 := by positivity
      rw [show x ^ (2 * (k + 1)) = x ^ (2 * k) * x ^ 2 by ring]
      field_simp
    have hs' : Mem p (if k % 2 = 0 then sub s (divNat (mul p t X2) ((2 * k + 1) * (2 * k + 2)))
        else add s (divNat (mul p t X2) ((2 * k + 1) * (2 * k + 2))))
        (cosPartial x (k + 1 + 1)) := by
      have hstep : cosPartial x (k + 1 + 1) = cosPartial x (k + 1) +
          (-1 : ℝ) ^ (k + 1) * (x ^ (2 * (k + 1)) / ((2 * (k + 1)).factorial : ℝ)) := by
        unfold cosPartial
        rw [Finset.sum_range_succ]
      rw [hstep]
      rcases Nat.even_or_odd k with hk | hk
      · have hk2 : k % 2 = 0 := Nat.even_iff.1 hk
        simp only [hk2, ↓reduceIte, (hk.add_one).neg_one_pow, neg_one_mul, ← sub_eq_add_neg]
        exact mem_sub hs ht'
      · have hk2 : ¬ k % 2 = 0 := by rw [Nat.odd_iff] at hk; omega
        simp only [hk2, ↓reduceIte, (hk.add_one).neg_one_pow, one_mul]
        exact mem_add hs ht'
    have := ih (k + 1) _ _ hs' ht'
    simp only [cosPSAux]
    rw [show k + 1 + (n + 1) = k + 1 + 1 + n by ring,
      show k + (n + 1) = k + 1 + n by ring]
    exact this

theorem mem_cosPS {p : Nat} {X : DI} {x : ℝ} (hX : Mem p X x) (n : Nat) :
    Mem p (cosPS p X n) (cosPartial x n) := by
  cases n with
  | zero => simpa [cosPS, cosPartial] using mem_ofInt p 0
  | succ n =>
    have hX2 : Mem p (mul p X X) (x ^ 2) := by rw [sq]; exact mem_mul hX hX
    have h0s : Mem p (ofInt p 1) (cosPartial x (0 + 1)) := by
      simpa [cosPartial] using mem_ofInt p 1
    have h0t : Mem p (ofInt p 1) (x ^ (2 * 0) / ((2 * 0).factorial : ℝ)) := by
      simpa using mem_ofInt p 1
    have := (cosPSAux_mem hX2 n 0 _ _ h0s h0t).1
    rw [show 0 + 1 + n = n + 1 by ring] at this
    simpa [cosPS] using this

/-! ### Enclosures of `sin`, `cos` on `[0, 1]`, then on `[0, 2^k]` by halving and doubling -/

/-- `sin` on an interval `X ⊆ [0, 1]`, with `m` pairs of terms: `[S_{2m}.lo, S_{2m+1}.hi]`. The
guard returns `[-1, 1]` outside `[0, 1]`. -/
def sinUnit (p : Nat) (X : DI) (m : Nat) : DI :=
  if 0 ≤ X.lo ∧ X.hi ≤ twoPow p then
    ⟨(sinPS p X (2 * m)).lo, (sinPS p X (2 * m + 1)).hi⟩
  else ⟨-twoPow p, twoPow p⟩

def cosUnit (p : Nat) (X : DI) (m : Nat) : DI :=
  if 0 ≤ X.lo ∧ X.hi ≤ twoPow p then
    ⟨(cosPS p X (2 * m)).lo, (cosPS p X (2 * m + 1)).hi⟩
  else ⟨-twoPow p, twoPow p⟩

theorem mem_trivial_unit (p : Nat) {y : ℝ} (h1 : -1 ≤ y) (h2 : y ≤ 1) :
    Mem p ⟨-twoPow p, twoPow p⟩ y := by
  unfold Mem
  dsimp only
  push_cast
  rw [twoPow_cast, neg_div, div_self (twoPow_cast_pos p).ne']
  exact ⟨h1, h2⟩

theorem mem_sinUnit {p : Nat} {X : DI} {x : ℝ} (hX : Mem p X x) (m : Nat) :
    Mem p (sinUnit p X m) (Real.sin x) := by
  unfold sinUnit
  split_ifs with h
  · have h0 : 0 ≤ x := hX.nonneg_of_lo_nonneg h.1
    have h1 : x ≤ 1 := by
      have := hX.2
      have h2 : (X.hi : ℝ) / 2 ^ p ≤ 1 := by
        rw [div_le_one (twoPow_cast_pos p)]
        have := h.2; rw [← twoPow_cast]; exact_mod_cast this
      exact this.trans h2
    exact ⟨(mem_sinPS hX (2 * m)).1.trans (sinPartial_le_sin h0 h1 m),
      (sin_le_sinPartial h0 h1 m).trans (mem_sinPS hX (2 * m + 1)).2⟩
  · exact mem_trivial_unit p (Real.neg_one_le_sin x) (Real.sin_le_one x)

theorem mem_cosUnit {p : Nat} {X : DI} {x : ℝ} (hX : Mem p X x) (m : Nat) :
    Mem p (cosUnit p X m) (Real.cos x) := by
  unfold cosUnit
  split_ifs with h
  · have h0 : 0 ≤ x := hX.nonneg_of_lo_nonneg h.1
    have h1 : x ≤ 1 := by
      have := hX.2
      have h2 : (X.hi : ℝ) / 2 ^ p ≤ 1 := by
        rw [div_le_one (twoPow_cast_pos p)]
        have := h.2; rw [← twoPow_cast]; exact_mod_cast this
      exact this.trans h2
    exact ⟨(mem_cosPS hX (2 * m)).1.trans (cosPartial_le_cos h0 h1 m),
      (cos_le_cosPartial h0 h1 m).trans (mem_cosPS hX (2 * m + 1)).2⟩
  · exact mem_trivial_unit p (Real.neg_one_le_cos x) (Real.cos_le_one x)

/-- One double-angle step on an enclosure pair `(sin y, cos y) ↦ (sin 2y, cos 2y)`:
`sin 2y = 2 sin y cos y`, `cos 2y = 1 - 2 sin² y`. -/
def dbl (p : Nat) (sc : DI × DI) : DI × DI :=
  (mul p (ofInt p 2) (mul p sc.1 sc.2),
   sub (ofInt p 1) (mul p (ofInt p 2) (mul p sc.1 sc.1)))

theorem mem_one (p : Nat) : Mem p (ofInt p 1) 1 := by simpa using mem_ofInt p 1
theorem mem_two (p : Nat) : Mem p (ofInt p 2) 2 := by simpa using mem_ofInt p 2

theorem mem_dbl {p : Nat} {sc : DI × DI} {y : ℝ} (hs : Mem p sc.1 (Real.sin y))
    (hc : Mem p sc.2 (Real.cos y)) :
    Mem p (dbl p sc).1 (Real.sin (2 * y)) ∧ Mem p (dbl p sc).2 (Real.cos (2 * y)) := by
  constructor
  · rw [Real.sin_two_mul, mul_assoc]
    exact mem_mul (mem_two p) (mem_mul hs hc)
  · rw [Real.cos_two_mul, Real.cos_sq', show (2 : ℝ) * (1 - Real.sin y ^ 2) - 1 =
      1 - 2 * (Real.sin y * Real.sin y) by ring]
    exact mem_sub (mem_one p) (mem_mul (mem_two p) (mem_mul hs hs))

/-- `k` doublings. -/
def dblIter (p : Nat) : Nat → DI × DI → DI × DI
  | 0, sc => sc
  | k + 1, sc => dblIter p k (dbl p sc)

theorem mem_dblIter {p : Nat} (k : Nat) :
    ∀ (sc : DI × DI) (y : ℝ), Mem p sc.1 (Real.sin y) → Mem p sc.2 (Real.cos y) →
      Mem p (dblIter p k sc).1 (Real.sin (2 ^ k * y)) ∧
        Mem p (dblIter p k sc).2 (Real.cos (2 ^ k * y)) := by
  induction k with
  | zero => intro sc y hs hc; simpa [dblIter] using ⟨hs, hc⟩
  | succ k ih =>
    intro sc y hs hc
    have h := mem_dbl hs hc
    have := ih (dbl p sc) (2 * y) h.1 h.2
    simp only [dblIter]
    rw [show (2 : ℝ) ^ (k + 1) * y = 2 ^ k * (2 * y) by ring]
    exact this

/-- `(sin x, cos x)` for `x ∈ X`, `X ⊆ [0, 2^k]`: halve `k` times, bracket on `[0, 1]` with `m`
term pairs, double `k` times. Outside the range the trivial pair `([-1,1], [-1,1])`. -/
def sinCos (p : Nat) (X : DI) (k m : Nat) : DI × DI :=
  if 0 ≤ X.lo ∧ X.hi ≤ twoPow (p + k) then
    let Y := halve X k
    dblIter p k (sinUnit p Y m, cosUnit p Y m)
  else (⟨-twoPow p, twoPow p⟩, ⟨-twoPow p, twoPow p⟩)

theorem mem_sinCos {p : Nat} {X : DI} {x : ℝ} (hX : Mem p X x) (k m : Nat) :
    Mem p (sinCos p X k m).1 (Real.sin x) ∧ Mem p (sinCos p X k m).2 (Real.cos x) := by
  unfold sinCos
  split_ifs with h
  · have hY := mem_halve (p := p) k hX
    have hs := mem_sinUnit hY m
    have hc := mem_cosUnit hY m
    have := mem_dblIter (p := p) k (sinUnit p (halve X k) m, cosUnit p (halve X k) m)
      (x / 2 ^ k) hs hc
    rw [show (2 : ℝ) ^ k * (x / 2 ^ k) = x by field_simp] at this
    exact this
  · exact ⟨mem_trivial_unit p (Real.neg_one_le_sin x) (Real.sin_le_one x),
      mem_trivial_unit p (Real.neg_one_le_cos x) (Real.cos_le_one x)⟩

/-! ### Monotone wrappers: tighter enclosures over an interval from its endpoints -/

/-- `sin` on `X ⊆ [0, π/2]` from the endpoints (`sin` is increasing there); falls back to the
interval evaluation when the guard `2 · X.hi ≤ π.lo` fails. -/
def sinMono (p : Nat) (X : DI) (k m : Nat) : DI :=
  if 0 ≤ X.lo ∧ 2 * X.hi ≤ (piI p).lo then
    ⟨(sinCos p ⟨X.lo, X.lo⟩ k m).1.lo, (sinCos p ⟨X.hi, X.hi⟩ k m).1.hi⟩
  else (sinCos p X k m).1

/-- `cos` on `X ⊆ [0, π]` from the endpoints (`cos` is decreasing there). -/
def cosAnti (p : Nat) (X : DI) (k m : Nat) : DI :=
  if 0 ≤ X.lo ∧ X.hi ≤ (piI p).lo then
    ⟨(sinCos p ⟨X.hi, X.hi⟩ k m).2.lo, (sinCos p ⟨X.lo, X.lo⟩ k m).2.hi⟩
  else (sinCos p X k m).2

theorem mem_point {p : Nat} (n : Int) : Mem p ⟨n, n⟩ ((n : ℝ) / 2 ^ p) := ⟨le_rfl, le_rfl⟩

theorem mem_sinMono {p : Nat} {X : DI} {x : ℝ} (hX : Mem p X x) (k m : Nat) :
    Mem p (sinMono p X k m) (Real.sin x) := by
  unfold sinMono
  split_ifs with h
  · have hlo := (mem_sinCos (p := p) (mem_point X.lo) k m).1
    have hhi := (mem_sinCos (p := p) (mem_point X.hi) k m).1
    have hpi := mem_piI p
    have h0 : 0 ≤ (X.lo : ℝ) / 2 ^ p :=
      div_nonneg (by exact_mod_cast h.1) (twoPow_cast_pos p).le
    have hhalf : (X.hi : ℝ) / 2 ^ p ≤ Real.pi / 2 := by
      have h2 : (2 * X.hi : Int) ≤ (piI p).lo := h.2
      have : ((2 * X.hi : Int) : ℝ) / 2 ^ p ≤ ((piI p).lo : ℝ) / 2 ^ p :=
        div_le_div_of_nonneg_right (by exact_mod_cast h2) (twoPow_cast_pos p).le
      push_cast at this
      rw [mul_div_assoc] at this
      linarith [hpi.1]
    have hx0 : 0 ≤ x := h0.trans hX.1
    have hxπ : x ≤ Real.pi / 2 := hX.2.trans hhalf
    constructor
    · exact hlo.1.trans (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hxπ hX.1)
    · exact (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hhalf hX.2).trans hhi.2
  · exact (mem_sinCos hX k m).1

theorem mem_cosAnti {p : Nat} {X : DI} {x : ℝ} (hX : Mem p X x) (k m : Nat) :
    Mem p (cosAnti p X k m) (Real.cos x) := by
  unfold cosAnti
  split_ifs with h
  · have hlo := (mem_sinCos (p := p) (mem_point X.lo) k m).2
    have hhi := (mem_sinCos (p := p) (mem_point X.hi) k m).2
    have hpi := mem_piI p
    have h0 : 0 ≤ (X.lo : ℝ) / 2 ^ p :=
      div_nonneg (by exact_mod_cast h.1) (twoPow_cast_pos p).le
    have hπ : (X.hi : ℝ) / 2 ^ p ≤ Real.pi := by
      have : (X.hi : ℝ) / 2 ^ p ≤ ((piI p).lo : ℝ) / 2 ^ p :=
        div_le_div_of_nonneg_right (by exact_mod_cast h.2) (twoPow_cast_pos p).le
      exact this.trans hpi.1
    have hx0 : 0 ≤ x := h0.trans hX.1
    have hxπ : x ≤ Real.pi := hX.2.trans hπ
    constructor
    · exact hhi.1.trans (Real.cos_le_cos_of_nonneg_of_le_pi hx0 hπ hX.2)
    · exact (Real.cos_le_cos_of_nonneg_of_le_pi h0 hxπ hX.1).trans hlo.2
  · exact (mem_sinCos hX k m).2

end DI

end Sausage.Cert
