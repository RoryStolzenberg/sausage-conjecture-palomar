module

public import SausageLean.Small.DPRowFW

@[expose] public section

/-!
# `d`-generic interval evaluators for the DP rows at `8 ≤ d ≤ 41`

The rows of the DP lower bounds (a) at `d ≤ 7` evaluate `C_d` from its closed form at `d = 5, 6, 7`.
For general `d` this file evaluates `C_d(t) = ∫_0^t sin^{d−2} / ∫_0^π sin^{d−2}` through the
reduction formula of `∫ sin^n` (`Jsin`, `integral_sin_pow_eq_Jsin`; the same recursion as
`Cert1D.Jsin`, restated here so that this file does not import the `Ψ₁` certificate chain), in
dyadic interval arithmetic (`Cert.DI`):

* `jsOdd p S2 C k` encloses `(Jsin (2k+1) 0 θ, sin^{2k+2} θ)` from enclosures of `sin² θ` and
  `cos θ` only (no `θ`, no `sin θ`, no square root);
* `jsEven p T S S2 C k` encloses `(Jsin (2k) 0 θ, sin^{2k+1} θ)`, which also needs `θ` and
  `sin θ`;
* `jsinG` picks the one for `n = d − 2` (or `d − 3`).

Both run the recursion `J_{m+2} = ((m+1) J_m − sin^{m+1}θ cos θ)/(m+2)` (the `sin 0` term
vanishes) and carry the power `sin^{m+1} θ` along, so a step costs two products, not a power.
`powSq` is `x^n` by repeated squaring. `mulPos` is the product of two intervals with nonnegative
lower ends (two corner products instead of four).
-/

namespace Sausage.AllD.DPMid

open Sausage Sausage.Cert Sausage.Cert.DI Real

/-- `Jsin n a b = ∫_a^b sin^n`, by the reduction formula
`∫ sin^{n+2} = (sin^{n+1} a cos a − sin^{n+1} b cos b)/(n+2) + (n+1)/(n+2) ∫ sin^n`. -/
noncomputable def Jsin : ℕ → ℝ → ℝ → ℝ
  | 0, a, b => b - a
  | 1, a, b => cos a - cos b
  | n + 2, a, b =>
    (sin a ^ (n + 1) * cos a - sin b ^ (n + 1) * cos b) / (n + 2) + (n + 1) / (n + 2) * Jsin n a b

theorem integral_sin_pow_eq_Jsin (n : ℕ) (a b : ℝ) : ∫ x in a..b, sin x ^ n = Jsin n a b := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp [Jsin]
    | 1, _ => simp [Jsin, integral_sin]
    | k + 2, ih =>
      rw [integral_sin_pow, ih k (by omega), Jsin]

/-! ### Small interval operations -/

/-- The lower end raised to `0` (sound for a nonnegative quantity). -/
def clamp0 (I : DI) : DI := ⟨imax I.lo 0, I.hi⟩

theorem mem_clamp0 {p : Nat} {I : DI} {x : ℝ} (h : Mem p I x) (hx : 0 ≤ x) :
    Mem p (clamp0 I) x := by
  unfold clamp0 Mem
  refine ⟨?_, h.2⟩
  simp only [imax_eq]
  rcases le_total I.lo 0 with hl | hl
  · rw [max_eq_right hl]; simpa using hx
  · rw [max_eq_left hl]; exact h.1

theorem clamp0_lo_nonneg (I : DI) : 0 ≤ (clamp0 I).lo := by
  unfold clamp0; simp only [imax_eq]; exact le_max_right _ _

/-- The product of two intervals whose lower ends are nonnegative. -/
def mulPos (p : Nat) (I J : DI) : DI :=
  ⟨fdiv (I.lo * J.lo) (twoPow p), cdiv (I.hi * J.hi) (twoPow p)⟩

theorem mem_mulPos {p : Nat} {I J : DI} {x y : ℝ} (hx : Mem p I x) (hy : Mem p J y)
    (hI : 0 ≤ I.lo) (hJ : 0 ≤ J.lo) : Mem p (mulPos p I J) (x * y) := by
  have h2p := twoPow_cast_pos p
  have h2 := twoPow_pos p
  have hIr : (0 : ℝ) ≤ (I.lo : ℝ) / 2 ^ p := div_nonneg (by exact_mod_cast hI) h2p.le
  have hJr : (0 : ℝ) ≤ (J.lo : ℝ) / 2 ^ p := div_nonneg (by exact_mod_cast hJ) h2p.le
  have hx0 : 0 ≤ x := hIr.trans hx.1
  have hy0 : 0 ≤ y := hJr.trans hy.1
  have hsq : (2 : ℝ) ^ p * 2 ^ p = 2 ^ p * 2 ^ p := rfl
  unfold mulPos Mem
  constructor
  · have hf := fdiv_le (n := I.lo * J.lo) h2
    rw [twoPow_cast] at hf
    calc ((fdiv (I.lo * J.lo) (twoPow p) : Int) : ℝ) / 2 ^ p
        ≤ ((I.lo * J.lo : Int) : ℝ) / 2 ^ p / 2 ^ p := div_le_div_of_nonneg_right hf h2p.le
      _ = ((I.lo : ℝ) / 2 ^ p) * ((J.lo : ℝ) / 2 ^ p) := by push_cast; ring
      _ ≤ x * y := mul_le_mul hx.1 hy.1 hJr hx0
  · have hc := le_cdiv (n := I.hi * J.hi) h2
    rw [twoPow_cast] at hc
    calc x * y ≤ ((I.hi : ℝ) / 2 ^ p) * ((J.hi : ℝ) / 2 ^ p) :=
          mul_le_mul hx.2 hy.2 hy0 (hx0.trans hx.2)
      _ = ((I.hi * J.hi : Int) : ℝ) / 2 ^ p / 2 ^ p := by push_cast; ring
      _ ≤ ((cdiv (I.hi * J.hi) (twoPow p) : Int) : ℝ) / 2 ^ p := div_le_div_of_nonneg_right hc h2p.le

theorem mulPos_lo_nonneg (p : Nat) {I J : DI} (hI : 0 ≤ I.lo) (hJ : 0 ≤ J.lo) :
    0 ≤ (mulPos p I J).lo := by
  unfold mulPos fdiv
  exact Int.ediv_nonneg (Int.mul_nonneg hI hJ) (twoPow_pos p).le

/-- An interval times a natural number, exactly. -/
def mulNatI (I : DI) (n : Nat) : DI := ⟨I.lo * n, I.hi * n⟩

theorem mem_mulNatI {p : Nat} {I : DI} {x : ℝ} (h : Mem p I x) (n : Nat) :
    Mem p (mulNatI I n) (n * x) := by
  have h2p := twoPow_cast_pos p
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  unfold mulNatI Mem
  push_cast
  constructor
  · calc (I.lo : ℝ) * n / 2 ^ p = n * ((I.lo : ℝ) / 2 ^ p) := by ring
      _ ≤ n * x := mul_le_mul_of_nonneg_left h.1 hn
  · calc n * x ≤ n * ((I.hi : ℝ) / 2 ^ p) := mul_le_mul_of_nonneg_left h.2 hn
      _ = (I.hi : ℝ) * n / 2 ^ p := by ring

/-- `x^n` by repeated squaring, `f` levels of fuel (the plain `pow` when the fuel runs out, so
the result is sound for every `f`). -/
def powSq (p : Nat) (I : DI) : Nat → Nat → DI
  | 0, n => pow p I n
  | f + 1, n =>
    if n = 0 then ofInt p 1 else
      let h := powSq p I f (n / 2)
      let h2 := mul p h h
      if n % 2 = 0 then h2 else mul p h2 I

theorem mem_powSq {p : Nat} {I : DI} {x : ℝ} (hx : Mem p I x) :
    ∀ f n, Mem p (powSq p I f n) (x ^ n) := by
  intro f
  induction f with
  | zero => intro n; exact mem_pow hx n
  | succ f ih =>
    intro n
    unfold powSq
    split_ifs with h0 h2
    · subst h0; simpa using mem_ofInt p 1
    · have h := mem_mul (ih (n / 2)) (ih (n / 2))
      rw [← pow_add] at h
      have : n / 2 + n / 2 = n := by omega
      rwa [this] at h
    · have h := mem_mul (mem_mul (ih (n / 2)) (ih (n / 2))) hx
      rw [← pow_add, ← pow_succ] at h
      have : n / 2 + n / 2 + 1 = n := by omega
      rwa [this] at h

/-! ### `Jsin` by the reduction formula, carrying the power -/

/-- `(Jsin (2k+1) 0 θ, sin^{2k+2} θ)` from `S2 ∋ sin² θ` and `C ∋ cos θ`. -/
def jsOdd (p : Nat) (S2 C : DI) : Nat → DI × DI
  | 0 => (sub (ofInt p 1) C, clamp0 S2)
  | k + 1 =>
    let r := jsOdd p S2 C k
    (divNat (sub (mulNatI r.1 (2 * k + 2)) (mul p r.2 C)) (2 * k + 3), mulPos p r.2 (clamp0 S2))

/-- `(Jsin (2k) 0 θ, sin^{2k+1} θ)` from `T ∋ θ`, `S ∋ sin θ`, `S2 ∋ sin² θ`, `C ∋ cos θ`. -/
def jsEven (p : Nat) (T S S2 C : DI) : Nat → DI × DI
  | 0 => (T, clamp0 S)
  | k + 1 =>
    let r := jsEven p T S S2 C k
    (divNat (sub (mulNatI r.1 (2 * k + 1)) (mul p r.2 C)) (2 * k + 2), mulPos p r.2 (clamp0 S2))

theorem Jsin_zero_left_succ_succ (m : ℕ) (θ : ℝ) :
    Jsin (m + 2) 0 θ = ((m + 1) * Jsin m 0 θ - sin θ ^ (m + 1) * cos θ) / (m + 2) := by
  rw [Jsin]
  simp only [sin_zero, zero_pow (Nat.succ_ne_zero m), zero_mul, zero_sub]
  have : (m : ℝ) + 2 ≠ 0 := by positivity
  field_simp
  ring

theorem jsOdd_succ (p : Nat) (S2 C : DI) (k : Nat) :
    jsOdd p S2 C (k + 1) = (divNat (sub (mulNatI (jsOdd p S2 C k).1 (2 * k + 2))
      (mul p (jsOdd p S2 C k).2 C)) (2 * k + 3), mulPos p (jsOdd p S2 C k).2 (clamp0 S2)) := rfl

theorem jsEven_succ (p : Nat) (T S S2 C : DI) (k : Nat) :
    jsEven p T S S2 C (k + 1) = (divNat (sub (mulNatI (jsEven p T S S2 C k).1 (2 * k + 1))
      (mul p (jsEven p T S S2 C k).2 C)) (2 * k + 2), mulPos p (jsEven p T S S2 C k).2 (clamp0 S2)) :=
  rfl

theorem mem_jsOdd {p : Nat} {S2 C : DI} {θ : ℝ} (hS2 : Mem p S2 (sin θ ^ 2))
    (hC : Mem p C (cos θ)) :
    ∀ k, Mem p (jsOdd p S2 C k).1 (Jsin (2 * k + 1) 0 θ) ∧
      Mem p (jsOdd p S2 C k).2 (sin θ ^ (2 * k + 2)) ∧ 0 ≤ (jsOdd p S2 C k).2.lo := by
  have hS2' := mem_clamp0 hS2 (by positivity)
  intro k
  induction k with
  | zero =>
    refine ⟨?_, hS2', clamp0_lo_nonneg _⟩
    show Mem p (sub (ofInt p 1) C) (Jsin 1 0 θ)
    rw [show Jsin 1 0 θ = ((1 : Int) : ℝ) - cos θ by simp [Jsin]]
    exact mem_sub (mem_ofInt p 1) hC
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    rw [jsOdd_succ]
    refine ⟨?_, ?_, mulPos_lo_nonneg p h3 (clamp0_lo_nonneg _)⟩
    · have hJ := mem_divNat (p := p) (n := 2 * k + 3) (by omega)
        (mem_sub (mem_mulNatI h1 (2 * k + 2)) (mem_mul h2 hC))
      have e : Jsin (2 * (k + 1) + 1) 0 θ = (((2 * k + 2 : ℕ) : ℝ) * Jsin (2 * k + 1) 0 θ -
          sin θ ^ (2 * k + 2) * cos θ) / ((2 * k + 3 : ℕ) : ℝ) := by
        rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring, Jsin_zero_left_succ_succ]
        push_cast; ring
      rw [e]; exact hJ
    · have := mem_mulPos h2 hS2' h3 (clamp0_lo_nonneg _)
      rwa [← pow_add, show 2 * k + 2 + 2 = 2 * (k + 1) + 2 by ring] at this

theorem mem_jsEven {p : Nat} {T S S2 C : DI} {θ : ℝ} (hT : Mem p T θ) (hS : Mem p S (sin θ))
    (hs0 : 0 ≤ sin θ) (hS2 : Mem p S2 (sin θ ^ 2)) (hC : Mem p C (cos θ)) :
    ∀ k, Mem p (jsEven p T S S2 C k).1 (Jsin (2 * k) 0 θ) ∧
      Mem p (jsEven p T S S2 C k).2 (sin θ ^ (2 * k + 1)) ∧ 0 ≤ (jsEven p T S S2 C k).2.lo := by
  have hS2' := mem_clamp0 hS2 (by positivity)
  intro k
  induction k with
  | zero =>
    refine ⟨?_, ?_, clamp0_lo_nonneg _⟩
    · show Mem p T (Jsin 0 0 θ)
      rw [show Jsin 0 0 θ = θ by simp [Jsin]]
      exact hT
    · show Mem p (clamp0 S) (sin θ ^ (2 * 0 + 1))
      rw [show 2 * 0 + 1 = 1 from rfl, pow_one]
      exact mem_clamp0 hS hs0
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    rw [jsEven_succ]
    refine ⟨?_, ?_, mulPos_lo_nonneg p h3 (clamp0_lo_nonneg _)⟩
    · have hJ := mem_divNat (p := p) (n := 2 * k + 2) (by omega)
        (mem_sub (mem_mulNatI h1 (2 * k + 1)) (mem_mul h2 hC))
      have e : Jsin (2 * (k + 1)) 0 θ = (((2 * k + 1 : ℕ) : ℝ) * Jsin (2 * k) 0 θ -
          sin θ ^ (2 * k + 1) * cos θ) / ((2 * k + 2 : ℕ) : ℝ) := by
        rw [show 2 * (k + 1) = 2 * k + 2 by ring, Jsin_zero_left_succ_succ]
        push_cast; ring
      rw [e]; exact hJ
    · have := mem_mulPos h2 hS2' h3 (clamp0_lo_nonneg _)
      rwa [← pow_add, show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by ring] at this

/-- `Jsin n 0 θ`, by parity. -/
def jsinG (p n : Nat) (T S S2 C : DI) : DI :=
  if n % 2 = 1 then (jsOdd p S2 C (n / 2)).1 else (jsEven p T S S2 C (n / 2)).1

theorem mem_jsinG {p n : Nat} {T S S2 C : DI} {θ : ℝ} (hT : Mem p T θ) (hS : Mem p S (sin θ))
    (hs0 : 0 ≤ sin θ) (hS2 : Mem p S2 (sin θ ^ 2)) (hC : Mem p C (cos θ)) :
    Mem p (jsinG p n T S S2 C) (Jsin n 0 θ) := by
  unfold jsinG
  split_ifs with h
  · have := (mem_jsOdd hS2 hC (n / 2)).1
    rwa [show 2 * (n / 2) + 1 = n by omega] at this
  · have := (mem_jsEven hT hS hs0 hS2 hC (n / 2)).1
    rwa [show 2 * (n / 2) = n by omega] at this

/-- `C_d(x) = Jsin (d−2) 0 x / Jsin (d−2) 0 π`. -/
theorem capMeasure_eq_Jsin' (d : ℕ) (x : ℝ) :
    capMeasure d x = Jsin (d - 2) 0 x / Jsin (d - 2) 0 π := by
  unfold capMeasure
  rw [integral_sin_pow_eq_Jsin, integral_sin_pow_eq_Jsin]


/-! ### Variants for nonnegative inputs (`mulPos` throughout) -/

/-- `x^n` by repeated squaring for `0 ≤ I.lo`, with `mulPos`. -/
def powSqP (p : Nat) (I : DI) : Nat → Nat → DI
  | 0, n => pow p I n
  | f + 1, n =>
    if n = 0 then ofInt p 1 else
      let h := powSqP p I f (n / 2)
      let h2 := mulPos p h h
      if n % 2 = 0 then h2 else mulPos p h2 I

theorem pow_lo_nonneg {p : Nat} {I : DI} {x : ℝ} (hx : Mem p I x) (hI : 0 ≤ I.lo) :
    ∀ n, 0 ≤ (pow p I n).lo := by
  have hx0 : 0 ≤ x := (div_nonneg (by exact_mod_cast hI) (twoPow_cast_pos p).le).trans hx.1
  intro n
  induction n with
  | zero => unfold pow ofInt; simp only; exact mul_nonneg (by norm_num) (twoPow_pos p).le
  | succ n ih =>
    -- `pow (n+1) = mul (pow n) I`; its lower end is the floor of a minimum of corner products
    have hPn := mem_pow hx n
    have hhi : 0 ≤ (pow p I n).hi := by
      have := hPn.2
      have h0 : 0 ≤ x ^ n := pow_nonneg hx0 n
      have := h0.trans this
      exact_mod_cast (div_nonneg_iff.1 this).elim (fun h => h.1)
        (fun h => absurd h.2 (not_le.2 (twoPow_cast_pos p)))
    have hIhi : 0 ≤ I.hi := by
      have := hx0.trans hx.2
      exact_mod_cast (div_nonneg_iff.1 this).elim (fun h => h.1)
        (fun h => absurd h.2 (not_le.2 (twoPow_cast_pos p)))
    show 0 ≤ (mul p (pow p I n) I).lo
    unfold mul fdiv
    simp only [imin_eq]
    apply Int.ediv_nonneg _ (twoPow_pos p).le
    exact le_min (le_min (Int.mul_nonneg ih hI) (Int.mul_nonneg ih hIhi))
      (le_min (Int.mul_nonneg hhi hI) (Int.mul_nonneg hhi hIhi))

theorem mem_powSqP {p : Nat} {I : DI} {x : ℝ} (hx : Mem p I x) (hI : 0 ≤ I.lo) :
    ∀ f n, Mem p (powSqP p I f n) (x ^ n) ∧ 0 ≤ (powSqP p I f n).lo := by
  intro f
  induction f with
  | zero => intro n; exact ⟨mem_pow hx n, pow_lo_nonneg hx hI n⟩
  | succ f ih =>
    intro n
    unfold powSqP
    split_ifs with h0 h2
    · subst h0
      refine ⟨by simpa using mem_ofInt p 1, ?_⟩
      unfold ofInt; simp only; exact mul_nonneg (by norm_num) (twoPow_pos p).le
    · obtain ⟨hm, hl⟩ := ih (n / 2)
      have h := mem_mulPos hm hm hl hl
      rw [← pow_add] at h
      have : n / 2 + n / 2 = n := by omega
      rw [this] at h
      exact ⟨h, mulPos_lo_nonneg p hl hl⟩
    · obtain ⟨hm, hl⟩ := ih (n / 2)
      have h := mem_mulPos (mem_mulPos hm hm hl hl) hx (mulPos_lo_nonneg p hl hl) hI
      rw [← pow_add, ← pow_succ] at h
      have : n / 2 + n / 2 + 1 = n := by omega
      rw [this] at h
      exact ⟨h, mulPos_lo_nonneg p (mulPos_lo_nonneg p hl hl) hI⟩

/-- `jsOdd` with `C ≥ 0` (`mulPos` for the `sin^{m+1} θ cos θ` term). -/
def jsOddP (p : Nat) (S2 C : DI) : Nat → DI × DI
  | 0 => (sub (ofInt p 1) C, clamp0 S2)
  | k + 1 =>
    let r := jsOddP p S2 C k
    (divNat (sub (mulNatI r.1 (2 * k + 2)) (mulPos p r.2 C)) (2 * k + 3), mulPos p r.2 (clamp0 S2))

/-- `jsEven` with `C ≥ 0`. -/
def jsEvenP (p : Nat) (T S S2 C : DI) : Nat → DI × DI
  | 0 => (T, clamp0 S)
  | k + 1 =>
    let r := jsEvenP p T S S2 C k
    (divNat (sub (mulNatI r.1 (2 * k + 1)) (mulPos p r.2 C)) (2 * k + 2), mulPos p r.2 (clamp0 S2))

theorem jsOddP_succ (p : Nat) (S2 C : DI) (k : Nat) :
    jsOddP p S2 C (k + 1) = (divNat (sub (mulNatI (jsOddP p S2 C k).1 (2 * k + 2))
      (mulPos p (jsOddP p S2 C k).2 C)) (2 * k + 3), mulPos p (jsOddP p S2 C k).2 (clamp0 S2)) :=
  rfl

theorem jsEvenP_succ (p : Nat) (T S S2 C : DI) (k : Nat) :
    jsEvenP p T S S2 C (k + 1) = (divNat (sub (mulNatI (jsEvenP p T S S2 C k).1 (2 * k + 1))
      (mulPos p (jsEvenP p T S S2 C k).2 C)) (2 * k + 2),
        mulPos p (jsEvenP p T S S2 C k).2 (clamp0 S2)) := rfl

theorem mem_jsOddP {p : Nat} {S2 C : DI} {θ : ℝ} (hS2 : Mem p S2 (sin θ ^ 2))
    (hC : Mem p C (cos θ)) (hC0 : 0 ≤ C.lo) :
    ∀ k, Mem p (jsOddP p S2 C k).1 (Jsin (2 * k + 1) 0 θ) ∧
      Mem p (jsOddP p S2 C k).2 (sin θ ^ (2 * k + 2)) ∧ 0 ≤ (jsOddP p S2 C k).2.lo := by
  have hS2' := mem_clamp0 hS2 (by positivity)
  intro k
  induction k with
  | zero =>
    refine ⟨?_, hS2', clamp0_lo_nonneg _⟩
    show Mem p (sub (ofInt p 1) C) (Jsin 1 0 θ)
    rw [show Jsin 1 0 θ = ((1 : Int) : ℝ) - cos θ by simp [Jsin]]
    exact mem_sub (mem_ofInt p 1) hC
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    rw [jsOddP_succ]
    refine ⟨?_, ?_, mulPos_lo_nonneg p h3 (clamp0_lo_nonneg _)⟩
    · have hJ := mem_divNat (p := p) (n := 2 * k + 3) (by omega)
        (mem_sub (mem_mulNatI h1 (2 * k + 2)) (mem_mulPos h2 hC h3 hC0))
      have e : Jsin (2 * (k + 1) + 1) 0 θ = (((2 * k + 2 : ℕ) : ℝ) * Jsin (2 * k + 1) 0 θ -
          sin θ ^ (2 * k + 2) * cos θ) / ((2 * k + 3 : ℕ) : ℝ) := by
        rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring, Jsin_zero_left_succ_succ]
        push_cast; ring
      rw [e]; exact hJ
    · have := mem_mulPos h2 hS2' h3 (clamp0_lo_nonneg _)
      rwa [← pow_add, show 2 * k + 2 + 2 = 2 * (k + 1) + 2 by ring] at this

theorem mem_jsEvenP {p : Nat} {T S S2 C : DI} {θ : ℝ} (hT : Mem p T θ) (hS : Mem p S (sin θ))
    (hs0 : 0 ≤ sin θ) (hS2 : Mem p S2 (sin θ ^ 2)) (hC : Mem p C (cos θ)) (hC0 : 0 ≤ C.lo) :
    ∀ k, Mem p (jsEvenP p T S S2 C k).1 (Jsin (2 * k) 0 θ) ∧
      Mem p (jsEvenP p T S S2 C k).2 (sin θ ^ (2 * k + 1)) ∧ 0 ≤ (jsEvenP p T S S2 C k).2.lo := by
  have hS2' := mem_clamp0 hS2 (by positivity)
  intro k
  induction k with
  | zero =>
    refine ⟨?_, ?_, clamp0_lo_nonneg _⟩
    · show Mem p T (Jsin 0 0 θ)
      rw [show Jsin 0 0 θ = θ by simp [Jsin]]
      exact hT
    · show Mem p (clamp0 S) (sin θ ^ (2 * 0 + 1))
      rw [show 2 * 0 + 1 = 1 from rfl, pow_one]
      exact mem_clamp0 hS hs0
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    rw [jsEvenP_succ]
    refine ⟨?_, ?_, mulPos_lo_nonneg p h3 (clamp0_lo_nonneg _)⟩
    · have hJ := mem_divNat (p := p) (n := 2 * k + 2) (by omega)
        (mem_sub (mem_mulNatI h1 (2 * k + 1)) (mem_mulPos h2 hC h3 hC0))
      have e : Jsin (2 * (k + 1)) 0 θ = (((2 * k + 1 : ℕ) : ℝ) * Jsin (2 * k) 0 θ -
          sin θ ^ (2 * k + 1) * cos θ) / ((2 * k + 2 : ℕ) : ℝ) := by
        rw [show 2 * (k + 1) = 2 * k + 2 by ring, Jsin_zero_left_succ_succ]
        push_cast; ring
      rw [e]; exact hJ
    · have := mem_mulPos h2 hS2' h3 (clamp0_lo_nonneg _)
      rwa [← pow_add, show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by ring] at this

/-! ### Checked reciprocals and square roots (compute-then-verify) -/

/-- `V ∋ 1/x` from `X ∋ x` (`0 < X.lo`): `V.lo · X.hi ≤ 2^{2p} ≤ V.hi · X.lo`. -/
def invCheck (p : Nat) (X V : DI) : Bool :=
  decide (0 < X.lo) && ile (V.lo * X.hi) (twoPow p * twoPow p) &&
    ile (twoPow p * twoPow p) (V.hi * X.lo)

theorem mem_of_invCheck {p : Nat} {X V : DI} {x : ℝ} (hX : Mem p X x)
    (h : invCheck p X V = true) : Mem p V (1 / x) := by
  unfold invCheck at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, ile_iff] at h
  obtain ⟨⟨hpos, h1⟩, h2⟩ := h
  have h2p := twoPow_cast_pos p
  have hXlo : (0 : ℝ) < (X.lo : ℝ) / 2 ^ p := div_pos (by exact_mod_cast hpos) h2p
  have hx : 0 < x := hXlo.trans_le hX.1
  have hXhi : (0 : ℝ) < (X.hi : ℝ) := by
    have := hXlo.trans_le (hX.1.trans hX.2)
    have := (div_pos_iff_of_pos_right h2p).1 this
    exact this
  have h1' : (V.lo : ℝ) * X.hi ≤ 2 ^ p * 2 ^ p := by
    have := (Int.cast_le (R := ℝ)).2 h1; push_cast at this; rwa [twoPow_cast] at this
  have h2' : (2 : ℝ) ^ p * 2 ^ p ≤ V.hi * X.lo := by
    have := (Int.cast_le (R := ℝ)).2 h2; push_cast at this; rwa [twoPow_cast] at this
  unfold Mem
  constructor
  · rw [div_le_div_iff₀ h2p hx, one_mul]
    have hxhi : x * 2 ^ p ≤ X.hi := by have := hX.2; rwa [le_div_iff₀ h2p] at this
    rcases le_total 0 (V.lo : ℝ) with hv | hv
    · calc (V.lo : ℝ) * x ≤ V.lo * (X.hi / 2 ^ p) := mul_le_mul_of_nonneg_left hX.2 hv
        _ = V.lo * X.hi / 2 ^ p := by ring
        _ ≤ 2 ^ p * 2 ^ p / 2 ^ p := div_le_div_of_nonneg_right h1' h2p.le
        _ = 2 ^ p := by field_simp
    · nlinarith
  · rw [div_le_div_iff₀ hx h2p, one_mul]
    calc (2 : ℝ) ^ p = 2 ^ p * 2 ^ p / 2 ^ p := by field_simp
      _ ≤ V.hi * X.lo / 2 ^ p := div_le_div_of_nonneg_right h2' h2p.le
      _ = V.hi * (X.lo / 2 ^ p) := by ring
      _ ≤ V.hi * x := by
          apply mul_le_mul_of_nonneg_left hX.1
          have : (0 : ℝ) < V.hi * X.lo := lt_of_lt_of_le (by positivity) h2'
          have hXl : (0 : ℝ) < X.lo := by exact_mod_cast hpos
          exact (pos_of_mul_pos_left this hXl.le).le

/-- `S ∋ √x` from `X ∋ x`: `0 ≤ S.lo`, `0 ≤ S.hi`, `S.lo² ≤ X.lo · 2^p`, `X.hi · 2^p ≤ S.hi²`. -/
def sqrtCheck (p : Nat) (X S : DI) : Bool :=
  ile 0 S.lo && ile 0 S.hi && ile (S.lo * S.lo) (X.lo * twoPow p) && ile (X.hi * twoPow p) (S.hi * S.hi)

theorem mem_of_sqrtCheck {p : Nat} {X S : DI} {x : ℝ} (hX : Mem p X x)
    (h : sqrtCheck p X S = true) : Mem p S (Real.sqrt x) := by
  unfold sqrtCheck at h
  simp only [Bool.and_eq_true, ile_iff] at h
  obtain ⟨⟨⟨h0, h0'⟩, h1⟩, h2⟩ := h
  have h2p := twoPow_cast_pos p
  have h1' : ((S.lo : ℝ) / 2 ^ p) ^ 2 ≤ (X.lo : ℝ) / 2 ^ p := by
    have := (Int.cast_le (R := ℝ)).2 h1; push_cast at this; rw [twoPow_cast] at this
    rw [div_pow, div_le_div_iff₀ (by positivity) h2p]
    nlinarith
  have h2' : (X.hi : ℝ) / 2 ^ p ≤ ((S.hi : ℝ) / 2 ^ p) ^ 2 := by
    have := (Int.cast_le (R := ℝ)).2 h2; push_cast at this; rw [twoPow_cast] at this
    rw [div_pow, div_le_div_iff₀ h2p (by positivity)]
    nlinarith
  have hS0 : (0 : ℝ) ≤ (S.lo : ℝ) / 2 ^ p := div_nonneg (by exact_mod_cast h0) h2p.le
  unfold Mem
  constructor
  · rw [show (S.lo : ℝ) / 2 ^ p = Real.sqrt (((S.lo : ℝ) / 2 ^ p) ^ 2) from
      (Real.sqrt_sq hS0).symm]
    exact Real.sqrt_le_sqrt (h1'.trans hX.1)
  · have hShi : (0 : ℝ) ≤ (S.hi : ℝ) / 2 ^ p := div_nonneg (by exact_mod_cast h0') h2p.le
    rw [show (S.hi : ℝ) / 2 ^ p = Real.sqrt (((S.hi : ℝ) / 2 ^ p) ^ 2) from
      (Real.sqrt_sq hShi).symm]
    exact Real.sqrt_le_sqrt (hX.2.trans h2')

end Sausage.AllD.DPMid
