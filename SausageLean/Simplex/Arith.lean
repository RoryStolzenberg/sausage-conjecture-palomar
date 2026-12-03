module

public import SausageLean.Cert.Dyadic
public import SausageLean.Small.DPRow
public import SausageLean.Small.DPRowFW
public import SausageLean.Simplex.CapForms
public import SausageLean.Simplex.Core

@[expose] public section

/-!
# What the checker's integers mean

`Simplex/Core.lean` computes with pairs of integers at the scale `2^p`. This file gives each
operation its real-number meaning (`Mem p I x`: `x ∈ [I.1, I.2]/2^p`): the primitives are those of
`Cert/Dyadic` restated Mathlib-free, so most lemmas are transfers (`Cert.DI.mem_add`, …); the
sign-aware product `corners` and the one-sided products `mulNNLo/Hi` are proved directly; `capN`
encloses `C_n(mπ/M)` by the closed forms of `C_2, …, C_7`; and `dropChunked` reads the flattened
table.
-/

namespace Sausage.Simplex.Core

open Sausage.Cert Real

/-! ### The primitives agree with `Cert/Dyadic`'s -/

theorem isub_eq (a b : Int) : isub a b = a - b := Sausage.Cert.isub_eq a b
theorem ile_iff (a b : Int) : ile a b = true ↔ a ≤ b := Sausage.Cert.ile_iff a b
theorem imin_eq (a b : Int) : imin a b = min a b := Sausage.Cert.imin_eq a b
theorem imax_eq (a b : Int) : imax a b = max a b := Sausage.Cert.imax_eq a b
theorem twoPow_eq (p : Nat) : twoPow p = Sausage.Cert.twoPow p := rfl
theorem twoPow_cast (p : Nat) : ((twoPow p : Int) : ℝ) = (2 : ℝ) ^ p := Sausage.Cert.twoPow_cast p
theorem twoPow_pos (p : Nat) : 0 < twoPow p := Sausage.Cert.twoPow_pos p
theorem fdiv_le {n d : Int} (hd : 0 < d) : ((fdiv n d : Int) : ℝ) ≤ (n : ℝ) / d :=
  Sausage.Cert.fdiv_le hd
theorem le_cdiv {n d : Int} (hd : 0 < d) : (n : ℝ) / d ≤ ((cdiv n d : Int) : ℝ) :=
  Sausage.Cert.le_cdiv hd

theorem ile_false_iff (a b : Int) : ile a b = false ↔ b < a := by
  rw [← Bool.not_eq_true, ile_iff, not_le]

/-! ### Intervals -/

/-- `x ∈ [I.1, I.2] / 2^p`. -/
def Mem (p : Nat) (I : IV) (x : ℝ) : Prop :=
  (I.1 : ℝ) / 2 ^ p ≤ x ∧ x ≤ (I.2 : ℝ) / 2 ^ p

/-- `Mem` is `Cert.DI.Mem` of the same pair. -/
theorem mem_iff_DI {p : Nat} {I : IV} {x : ℝ} : Mem p I x ↔ DI.Mem p ⟨I.1, I.2⟩ x := Iff.rfl

theorem Mem.lo_le {p : Nat} {I : IV} {x : ℝ} (h : Mem p I x) : (I.1 : ℝ) / 2 ^ p ≤ x := h.1
theorem Mem.le_hi {p : Nat} {I : IV} {x : ℝ} (h : Mem p I x) : x ≤ (I.2 : ℝ) / 2 ^ p := h.2

theorem mem_ivAdd {p : Nat} {I J : IV} {x y : ℝ} (hx : Mem p I x) (hy : Mem p J y) :
    Mem p (ivAdd I J) (x + y) :=
  mem_iff_DI.2 (DI.mem_add (mem_iff_DI.1 hx) (mem_iff_DI.1 hy))

theorem mem_ivSub {p : Nat} {I J : IV} {x y : ℝ} (hx : Mem p I x) (hy : Mem p J y) :
    Mem p (ivSub I J) (x - y) :=
  mem_iff_DI.2 (DI.mem_sub (mem_iff_DI.1 hx) (mem_iff_DI.1 hy))

theorem mem_ivOfInt (p : Nat) (n : Int) : Mem p (ivOfInt p n) n :=
  mem_iff_DI.2 (DI.mem_ofInt p n)

theorem mem_ivOfNat (p n : Nat) : Mem p (ivOfInt p n) (n : ℝ) := by
  simpa using mem_ivOfInt p n

theorem mem_ivOfRat (p : Nat) (num : Int) {den : Nat} (hden : 0 < den) :
    Mem p (ivOfRat p num den) ((num : ℝ) / den) :=
  mem_iff_DI.2 (DI.mem_ofRat p num hden)

theorem mem_ivDivNat {p : Nat} {I : IV} {x : ℝ} {n : Nat} (hn : 0 < n) (hx : Mem p I x) :
    Mem p (ivDivNat I n) (x / n) :=
  mem_iff_DI.2 (DI.mem_divNat hn (mem_iff_DI.1 hx))

theorem mem_ivScale {p : Nat} {I : IV} {x : ℝ} (k : Nat) (hx : Mem p I x) :
    Mem p (ivScale k I) (k * x) := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  obtain ⟨h1, h2⟩ := hx
  constructor
  · unfold ivScale
    push_cast
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left h1 hk
  · unfold ivScale
    push_cast
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left h2 hk

/-- The sign-aware corners bracket the product of the scaled values. -/
theorem corners_bounds {I J : IV} {X Y : ℝ} (ha : (I.1 : ℝ) ≤ X) (hb : X ≤ I.2)
    (hc : (J.1 : ℝ) ≤ Y) (hd : Y ≤ J.2) :
    ((corners I J).1 : ℝ) ≤ X * Y ∧ X * Y ≤ ((corners I J).2 : ℝ) := by
  have hgen := DI.corner_bounds ha hb hc hd
  unfold corners
  simp only [ile_iff]
  by_cases hI1 : 0 ≤ I.1
  · have hI : (0 : ℝ) ≤ I.1 := by exact_mod_cast hI1
    have hX : 0 ≤ X := hI.trans ha
    rw [if_pos hI1]
    by_cases hJ1 : 0 ≤ J.1
    · have hJ : (0 : ℝ) ≤ J.1 := by exact_mod_cast hJ1
      rw [if_pos hJ1]
      push_cast
      exact ⟨mul_le_mul ha hc hJ hX, mul_le_mul hb hd (hJ.trans hc) (hX.trans hb)⟩
    · rw [if_neg hJ1]
      have hJ1' : (J.1 : ℝ) < 0 := by exact_mod_cast not_le.1 hJ1
      by_cases hJ2 : J.2 ≤ 0
      · have hJ : (J.2 : ℝ) ≤ 0 := by exact_mod_cast hJ2
        rw [if_pos hJ2]
        push_cast
        constructor
        · calc (I.2 : ℝ) * J.1 ≤ X * J.1 := mul_le_mul_of_nonpos_right hb hJ1'.le
            _ ≤ X * Y := mul_le_mul_of_nonneg_left hc hX
        · calc X * Y ≤ X * J.2 := mul_le_mul_of_nonneg_left hd hX
            _ ≤ I.1 * J.2 := mul_le_mul_of_nonpos_right ha hJ
      · have hJ : (0 : ℝ) ≤ J.2 := by exact_mod_cast (not_le.1 hJ2).le
        rw [if_neg hJ2]
        push_cast
        constructor
        · calc (I.2 : ℝ) * J.1 ≤ X * J.1 := mul_le_mul_of_nonpos_right hb hJ1'.le
            _ ≤ X * Y := mul_le_mul_of_nonneg_left hc hX
        · calc X * Y ≤ X * J.2 := mul_le_mul_of_nonneg_left hd hX
            _ ≤ I.2 * J.2 := mul_le_mul_of_nonneg_right hb hJ
  · rw [if_neg hI1]
    by_cases hI2 : I.2 ≤ 0
    · have hI : (I.2 : ℝ) ≤ 0 := by exact_mod_cast hI2
      have hX : X ≤ 0 := hb.trans hI
      rw [if_pos hI2]
      by_cases hJ1 : 0 ≤ J.1
      · have hJ : (0 : ℝ) ≤ J.1 := by exact_mod_cast hJ1
        rw [if_pos hJ1]
        push_cast
        constructor
        · calc (I.1 : ℝ) * J.2 ≤ X * J.2 := mul_le_mul_of_nonneg_right ha (hJ.trans (hc.trans hd))
            _ ≤ X * Y := mul_le_mul_of_nonpos_left hd hX
        · calc X * Y ≤ X * J.1 := mul_le_mul_of_nonpos_left hc hX
            _ ≤ I.2 * J.1 := mul_le_mul_of_nonneg_right hb hJ
      · rw [if_neg hJ1]
        have hJ1' : (J.1 : ℝ) < 0 := by exact_mod_cast not_le.1 hJ1
        by_cases hJ2 : J.2 ≤ 0
        · have hJ : (J.2 : ℝ) ≤ 0 := by exact_mod_cast hJ2
          rw [if_pos hJ2]
          push_cast
          constructor
          · calc (I.2 : ℝ) * J.2 ≤ X * J.2 := mul_le_mul_of_nonpos_right hb hJ
              _ ≤ X * Y := mul_le_mul_of_nonpos_left hd hX
          · calc X * Y ≤ X * J.1 := mul_le_mul_of_nonpos_left hc hX
              _ ≤ I.1 * J.1 := mul_le_mul_of_nonpos_right ha hJ1'.le
        · have hJ : (0 : ℝ) ≤ J.2 := by exact_mod_cast (not_le.1 hJ2).le
          rw [if_neg hJ2]
          push_cast
          constructor
          · calc (I.1 : ℝ) * J.2 ≤ X * J.2 := mul_le_mul_of_nonneg_right ha hJ
              _ ≤ X * Y := mul_le_mul_of_nonpos_left hd hX
          · calc X * Y ≤ X * J.1 := mul_le_mul_of_nonpos_left hc hX
              _ ≤ I.1 * J.1 := mul_le_mul_of_nonpos_right ha hJ1'.le
    · rw [if_neg hI2]
      unfold cornersLo cornersHi
      simp only [imin_eq, imax_eq]
      push_cast
      exact hgen

theorem mem_ivMul {p : Nat} {I J : IV} {x y : ℝ} (hx : Mem p I x) (hy : Mem p J y) :
    Mem p (ivMul p I J) (x * y) := by
  have h2p : (0 : ℝ) < 2 ^ p := by positivity
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  have ha : (I.1 : ℝ) ≤ x * 2 ^ p := by rwa [div_le_iff₀ h2p] at hx1
  have hb : x * 2 ^ p ≤ I.2 := by rwa [le_div_iff₀ h2p] at hx2
  have hc : (J.1 : ℝ) ≤ y * 2 ^ p := by rwa [div_le_iff₀ h2p] at hy1
  have hd : y * 2 ^ p ≤ J.2 := by rwa [le_div_iff₀ h2p] at hy2
  obtain ⟨hlo, hhi⟩ := corners_bounds ha hb hc hd
  have hXY : x * 2 ^ p * (y * 2 ^ p) = x * y * 2 ^ p * 2 ^ p := by ring
  rw [hXY] at hlo hhi
  have hpos := twoPow_pos p
  constructor
  · unfold ivMul
    simp only
    rw [div_le_iff₀ h2p]
    calc ((fdiv (corners I J).1 (twoPow p) : Int) : ℝ) ≤ ((corners I J).1 : ℝ) / twoPow p :=
          fdiv_le hpos
      _ ≤ x * y * 2 ^ p * 2 ^ p / 2 ^ p := by
          rw [twoPow_cast]; exact div_le_div_of_nonneg_right hlo h2p.le
      _ = x * y * 2 ^ p := by field_simp
  · unfold ivMul
    simp only
    rw [le_div_iff₀ h2p]
    calc x * y * 2 ^ p = x * y * 2 ^ p * 2 ^ p / 2 ^ p := by field_simp
      _ ≤ ((corners I J).2 : ℝ) / twoPow p := by
          rw [twoPow_cast]; exact div_le_div_of_nonneg_right hhi h2p.le
      _ ≤ _ := le_cdiv hpos

/-- `mulNNLo a b ≤ A · B` for `A ∈ a`, `B ∈ b` (scaled values), `a ⊆ [0, ∞)`. -/
theorem mulNNLo_le {a b : IV} {A B : ℝ} (h0 : 0 ≤ a.1) (ha1 : (a.1 : ℝ) ≤ A) (ha2 : A ≤ a.2)
    (hb1 : (b.1 : ℝ) ≤ B) (hb2 : B ≤ b.2) : ((mulNNLo a b : Int) : ℝ) ≤ A * B := by
  unfold mulNNLo
  have hA : (0 : ℝ) ≤ A := le_trans (by exact_mod_cast h0) ha1
  split_ifs with h
  · rw [ile_iff] at h
    push_cast
    exact mul_le_mul ha1 hb1 (by exact_mod_cast h) hA
  · have h' : b.1 < 0 := by rw [← not_le, ← ile_iff]; exact h
    have hb : (b.1 : ℝ) ≤ 0 := by exact_mod_cast h'.le
    push_cast
    calc (a.2 : ℝ) * b.1 ≤ A * b.1 := mul_le_mul_of_nonpos_right ha2 hb
      _ ≤ A * B := mul_le_mul_of_nonneg_left hb1 hA

theorem le_mulNNHi {a b : IV} {A B : ℝ} (h0 : 0 ≤ a.1) (ha1 : (a.1 : ℝ) ≤ A) (ha2 : A ≤ a.2)
    (hb1 : (b.1 : ℝ) ≤ B) (hb2 : B ≤ b.2) : A * B ≤ ((mulNNHi a b : Int) : ℝ) := by
  unfold mulNNHi
  have hA : (0 : ℝ) ≤ A := le_trans (by exact_mod_cast h0) ha1
  split_ifs with h
  · rw [ile_iff] at h
    push_cast
    calc A * B ≤ A * b.2 := mul_le_mul_of_nonneg_left hb2 hA
      _ ≤ a.2 * b.2 := mul_le_mul_of_nonneg_right ha2 (by exact_mod_cast h)
  · have h' : b.2 < 0 := by rw [← not_le, ← ile_iff]; exact h
    have hb : (b.2 : ℝ) ≤ 0 := by exact_mod_cast h'.le
    push_cast
    calc A * B ≤ A * b.2 := mul_le_mul_of_nonneg_left hb2 hA
      _ ≤ a.1 * b.2 := mul_le_mul_of_nonpos_right ha1 hb

/-! ### `C_n` at a grid node -/

/-- `capLo` encloses `C_n(mπ/M)` for `2 ≤ n ≤ 7`. -/
theorem mem_capLo {p M n m : Nat} (hn2 : 2 ≤ n) (hn7 : n ≤ 7) (hM : 0 < M) {invPi c s : IV}
    (hpi : Mem p invPi (1 / π)) (hc : Mem p c (cos (m * π / M)))
    (hs : Mem p s (sin (m * π / M))) :
    Mem p (capLo p M n m invPi c s) (capMeasure n (m * π / M)) := by
  have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have hπ : π ≠ 0 := Real.pi_pos.ne'
  have hrat : (m : ℝ) * π / M / π = (m : ℝ) / M := by field_simp
  have hmem_rat : Mem p (ivOfRat p m M) ((m : ℝ) * π / M / π) := by
    rw [hrat]; exact_mod_cast mem_ivOfRat p (m : Int) hM
  set x : ℝ := m * π / M with hx
  obtain rfl | rfl | rfl | rfl | rfl | rfl : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by
    omega
  · simp only [capLo, if_true]
    rw [capMeasure_two]
    exact hmem_rat
  · simp only [capLo, show (3 : ℕ) ≠ 2 by norm_num, if_false, if_true]
    rw [capMeasure_three]
    have h := mem_ivDivNat (p := p) (n := 2) (by norm_num) (mem_ivSub (mem_ivOfInt p 1) hc)
    convert h using 1
    push_cast
    ring
  · simp only [capLo, show (4 : ℕ) ≠ 2 by norm_num, show (4 : ℕ) ≠ 3 by norm_num, if_false,
      if_true]
    rw [Sausage.Small.DP.capMeasure_four]
    have h := mem_ivSub hmem_rat (mem_ivMul (mem_ivMul hs hc) hpi)
    convert h using 1
    field_simp
  · simp only [capLo, show (5 : ℕ) ≠ 2 by norm_num, show (5 : ℕ) ≠ 3 by norm_num,
      show (5 : ℕ) ≠ 4 by norm_num, if_false, if_true]
    rw [Sausage.Small.DP.capMeasure_five]
    have h := mem_ivDivNat (p := p) (n := 4) (by norm_num)
      (mem_ivAdd (mem_ivSub (mem_ivOfInt p 2) (mem_ivScale 3 hc))
        (mem_ivMul (mem_ivMul hc hc) hc))
    convert h using 1
    push_cast
    ring
  · simp only [capLo, show (6 : ℕ) ≠ 2 by norm_num, show (6 : ℕ) ≠ 3 by norm_num,
      show (6 : ℕ) ≠ 4 by norm_num, show (6 : ℕ) ≠ 5 by norm_num, if_false, if_true]
    rw [Sausage.Small.DP.capMeasure_six]
    have h := mem_ivSub hmem_rat (mem_ivDivNat (p := p) (n := 3) (by norm_num)
      (mem_ivMul (mem_ivAdd (mem_ivScale 3 (mem_ivMul hs hc))
        (mem_ivScale 2 (mem_ivMul (mem_ivMul hs hs) (mem_ivMul hs hc)))) hpi))
    convert h using 1
    push_cast
    field_simp
    ring
  · simp only [capLo, show (7 : ℕ) ≠ 2 by norm_num, show (7 : ℕ) ≠ 3 by norm_num,
      show (7 : ℕ) ≠ 4 by norm_num, show (7 : ℕ) ≠ 5 by norm_num, show (7 : ℕ) ≠ 6 by norm_num,
      if_false, if_true]
    rw [Sausage.Small.DP.capMeasure_seven]
    have h := mem_ivDivNat (p := p) (n := 16) (by norm_num)
      (mem_ivSub (mem_ivAdd (mem_ivSub (mem_ivOfInt p 8) (mem_ivScale 15 hc))
        (mem_ivScale 10 (mem_ivMul (mem_ivMul hc hc) hc)))
        (mem_ivScale 3 (mem_ivMul (mem_ivMul (mem_ivMul hc hc) hc) (mem_ivMul hc hc))))
    convert h using 1
    push_cast
    ring

/-- `ivPow` encloses the power. -/
theorem mem_ivPow {p : Nat} {I : IV} {x : ℝ} (hx : Mem p I x) (e : Nat) : Mem p (ivPow p I e) (x ^ e) := by
  induction e with
  | zero => simpa [ivPow] using mem_ivOfInt p 1
  | succ e ih => rw [pow_succ]; exact mem_ivMul ih hx

/-- A reduction step at even `n` (with `1/π`). -/
theorem mem_capTerm_even {p : Nat} {invPi c s : IV} {x : ℝ} (hpi : Mem p invPi (1 / π))
    (hc : Mem p c (cos x)) (hs : Mem p s (sin x)) (e num den : Nat) (hden : 0 < den) :
    Mem p (capTerm p invPi c s e num den true) (cos x * sin x ^ e * num / (π * den)) := by
  have h := mem_ivDivNat (n := den) hden (mem_ivScale num (mem_ivMul (mem_ivMul hc (mem_ivPow hs e)) hpi))
  have he : capTerm p invPi c s e num den true =
      ivDivNat (ivScale num (ivMul p (ivMul p c (ivPow p s e)) invPi)) den := rfl
  rw [he]
  convert h using 1
  field_simp

/-- A reduction step at odd `n`. -/
theorem mem_capTerm_odd {p : Nat} {invPi c s : IV} {x : ℝ}
    (hc : Mem p c (cos x)) (hs : Mem p s (sin x)) (e num den : Nat) (hden : 0 < den) :
    Mem p (capTerm p invPi c s e num den false) (cos x * sin x ^ e * num / den) := by
  have h := mem_ivDivNat (n := den) hden (mem_ivScale num (mem_ivMul hc (mem_ivPow hs e)))
  have he : capTerm p invPi c s e num den false = ivDivNat (ivScale num (ivMul p c (ivPow p s e))) den := rfl
  rw [he]
  convert h using 1
  ring

/-- `capN` encloses `C_n(mπ/M)` for `2 ≤ n ≤ 13`. -/
theorem mem_capN {p M n m : Nat} (hn2 : 2 ≤ n) (hn13 : n ≤ 13) (hM : 0 < M) {invPi c s : IV}
    (hpi : Mem p invPi (1 / π)) (hc : Mem p c (cos (m * π / M)))
    (hs : Mem p s (sin (m * π / M))) :
    Mem p (capN p M n m invPi c s) (capMeasure n (m * π / M)) := by
  set x : ℝ := m * π / M with hx
  have h6 := mem_capLo (n := 6) (by norm_num) (by norm_num) hM hpi hc hs
  have h7 := mem_capLo (n := 7) (by norm_num) (by norm_num) hM hpi hc hs
  have t8 := mem_capTerm_even hpi hc hs 5 8 15 (by norm_num)
  have t9 := mem_capTerm_odd (invPi := invPi) hc hs 6 5 32 (by norm_num)
  have t10 := mem_capTerm_even hpi hc hs 7 16 35 (by norm_num)
  have t11 := mem_capTerm_odd (invPi := invPi) hc hs 8 35 256 (by norm_num)
  have t12 := mem_capTerm_even hpi hc hs 9 128 315 (by norm_num)
  have t13 := mem_capTerm_odd (invPi := invPi) hc hs 10 63 512 (by norm_num)
  have e8 : capMeasure 8 x = capMeasure 6 x - cos x * sin x ^ 5 * 8 / (π * 15) := by
    rw [capMeasure_eight]; ring
  have e9 : capMeasure 9 x = capMeasure 7 x - cos x * sin x ^ 6 * 5 / 32 := capMeasure_nine x
  have e10 : capMeasure 10 x = capMeasure 8 x - cos x * sin x ^ 7 * 16 / (π * 35) := by
    rw [capMeasure_ten]; ring
  have e11 : capMeasure 11 x = capMeasure 9 x - cos x * sin x ^ 8 * 35 / 256 := capMeasure_eleven x
  have e12 : capMeasure 12 x = capMeasure 10 x - cos x * sin x ^ 9 * 128 / (π * 315) := by
    rw [capMeasure_twelve]; ring
  have e13 : capMeasure 13 x = capMeasure 11 x - cos x * sin x ^ 10 * 63 / 512 := capMeasure_thirteen x
  push_cast at t8 t9 t10 t11 t12 t13
  by_cases h7n : n ≤ 7
  · simp only [capN, if_pos h7n]; exact mem_capLo hn2 h7n hM hpi hc hs
  obtain rfl | rfl | rfl | rfl | rfl | rfl : n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 := by omega
  · simp only [capN, if_neg h7n, if_true]; rw [e8]; exact mem_ivSub h6 t8
  · simp only [capN, if_neg h7n, show (9 : ℕ) ≠ 8 by norm_num, if_false, if_true]
    rw [e9]; exact mem_ivSub h7 t9
  · simp only [capN, if_neg h7n, show (10 : ℕ) ≠ 8 by norm_num, show (10 : ℕ) ≠ 9 by norm_num,
      if_false, if_true]
    rw [e10, e8]; exact mem_ivSub (mem_ivSub h6 t8) t10
  · simp only [capN, if_neg h7n, show (11 : ℕ) ≠ 8 by norm_num, show (11 : ℕ) ≠ 9 by norm_num,
      show (11 : ℕ) ≠ 10 by norm_num, if_false, if_true]
    rw [e11, e9]; exact mem_ivSub (mem_ivSub h7 t9) t11
  · simp only [capN, if_neg h7n, show (12 : ℕ) ≠ 8 by norm_num, show (12 : ℕ) ≠ 9 by norm_num,
      show (12 : ℕ) ≠ 10 by norm_num, show (12 : ℕ) ≠ 11 by norm_num, if_false, if_true]
    rw [e12, e10, e8]; exact mem_ivSub (mem_ivSub (mem_ivSub h6 t8) t10) t12
  · simp only [capN, if_neg h7n, show (13 : ℕ) ≠ 8 by norm_num, show (13 : ℕ) ≠ 9 by norm_num,
      show (13 : ℕ) ≠ 10 by norm_num, show (13 : ℕ) ≠ 11 by norm_num, show (13 : ℕ) ≠ 12 by norm_num,
      if_false, if_true]
    rw [e13, e11, e9]; exact mem_ivSub (mem_ivSub (mem_ivSub h7 t9) t11) t13

/-! ### Chunked tables -/

/-- `dropChunked` is `drop` on the flattened table when every chunk but the last has length `W`
and none is longer. -/
theorem dropChunked_eq {α : Type} {W : Nat} (hW : 0 < W) :
    ∀ (chunks : List (List α)) (r : Nat), (∀ c ∈ chunks, c.length ≤ W) →
      (∀ c ∈ chunks.dropLast, c.length = W) → dropChunked chunks W r = chunks.flatten.drop r := by
  intro chunks
  induction chunks with
  | nil => intro r _ _; simp [dropChunked]
  | cons c rest ih =>
    intro r hle heq
    by_cases hr : r < W
    · unfold dropChunked
      rw [Nat.div_eq_of_lt hr, Nat.mod_eq_of_lt hr]
      simp
    · push_neg at hr
      have hcW : c.length ≤ W := hle c (List.mem_cons_self ..)
      unfold dropChunked
      rw [Nat.div_eq_sub_div hW hr, Nat.mod_eq_sub_mod hr, List.drop_succ_cons, List.flatten_cons,
        List.drop_append, List.drop_eq_nil_of_le (hcW.trans hr), List.nil_append]
      rcases rest with _ | ⟨c', rest'⟩
      · simp
      · have hcW' : c.length = W := heq c (by
          rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _)]
          exact List.mem_cons_self ..)
        rw [hcW']
        have := ih (r - W) (fun d hd => hle d (List.mem_cons_of_mem _ hd))
          (fun d hd => heq d (by
            rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _)]
            exact List.mem_cons_of_mem _ hd))
        unfold dropChunked at this
        exact this

end Sausage.Simplex.Core
