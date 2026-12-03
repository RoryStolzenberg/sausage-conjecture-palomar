module

public import SausageLean.Small.DPSound
public import SausageLean.Small.DPShadow
public import SausageLean.Small.DPRowCheck
public import SausageLean.Cert.Fast

@[expose] public section

/-!
# The semantic side of a generated DP row

A row of the DP lower bounds (`Small/Frozen.lean`) is discharged through `dp_row_sound`
(`Small/DPSound.lean`): a `DPData` with `Valid`, `dpCheck C = true`, and the hypotheses tying the
literals of `C` to the data. This file holds what those hypotheses need for the rows that
the row generator emits:

* **Section A** — `C_d` in closed form at `d = 5, 6, 7` (`capMeasure_five/six/seven`, from
  Mathlib's `integral_sin_pow`), the enclosure `capEnclOf` of `C_d(t)` from enclosures of `t`,
  `sin t`, `cos t` (`mem_capEnclOf`), and the grid-table check `gridCheck` that certifies one
  table `C̄(m) = C_d(mπ/J)`, `cos(mπ/J)`, `sin(mπ/J)` per family (`gridCheck_sound`).
* **Section B** — the kernel on a band below `π/2`: `wKernel_band_lower`; `s` in closed form:
  `s_closed_form`; `sSup` of `C_d′` on an interval: `sSup_capDensity_le`.

Every enclosure is a `Cert.DI` at scale `2^40` (the rows' `p`); the grid evaluation runs at
`2^48` inside `gridCheck` and is halved outward.
-/

namespace Sausage.Small.DP

open Sausage Sausage.Cert Sausage.Cert.DI Real Set MeasureTheory

/-! ### A. `C_d` in closed form -/

theorem integral_sin_one (a b : ℝ) : ∫ x in a..b, sin x = cos a - cos b := by
  simpa using integral_sin (a := a) (b := b)

theorem integral_sin_cube (t : ℝ) :
    ∫ x in (0 : ℝ)..t, sin x ^ 3 = (2 - 3 * cos t + cos t ^ 3) / 3 := by
  have h := integral_sin_pow (a := 0) (b := t) (n := 1)
  simp only [show (1 : ℕ) + 2 = 3 from rfl, show (1 : ℕ) + 1 = 2 from rfl, pow_one] at h
  rw [h, integral_sin_one]
  have := sin_sq_add_cos_sq t
  rw [show sin t ^ 2 = 1 - cos t ^ 2 by linarith [this]]
  simp only [sin_zero, cos_zero]
  push_cast
  ring

theorem integral_sin_fifth (t : ℝ) :
    ∫ x in (0 : ℝ)..t, sin x ^ 5 = (8 - 15 * cos t + 10 * cos t ^ 3 - 3 * cos t ^ 5) / 15 := by
  have h := integral_sin_pow (a := 0) (b := t) (n := 3)
  simp only [show (3 : ℕ) + 2 = 5 from rfl, show (3 : ℕ) + 1 = 4 from rfl] at h
  rw [h, integral_sin_cube]
  have hs : sin t ^ 4 = (1 - cos t ^ 2) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sin_sq]
  rw [hs]
  simp only [sin_zero, cos_zero]
  push_cast
  ring

theorem integral_sin_fourth (t : ℝ) :
    ∫ x in (0 : ℝ)..t, sin x ^ 4 = (3 * t - 3 * sin t * cos t - 2 * sin t ^ 3 * cos t) / 8 := by
  have h := integral_sin_pow (a := 0) (b := t) (n := 2)
  simp only [show (2 : ℕ) + 2 = 4 from rfl, show (2 : ℕ) + 1 = 3 from rfl] at h
  rw [h, integral_sin_sq]
  push_cast
  simp only [sin_zero, cos_zero]
  ring

theorem Z_five : ∫ x in (0 : ℝ)..π, sin x ^ (5 - 2) = 4 / 3 := by
  rw [show (5 - 2 : ℕ) = 3 from rfl, integral_sin_cube, cos_pi]; norm_num

theorem Z_six : ∫ x in (0 : ℝ)..π, sin x ^ (6 - 2) = 3 * π / 8 := by
  rw [show (6 - 2 : ℕ) = 4 from rfl, integral_sin_fourth, sin_pi, cos_pi]; ring

theorem Z_seven : ∫ x in (0 : ℝ)..π, sin x ^ (7 - 2) = 16 / 15 := by
  rw [show (7 - 2 : ℕ) = 5 from rfl, integral_sin_fifth, cos_pi]; norm_num

theorem capMeasure_five (t : ℝ) : capMeasure 5 t = (2 - 3 * cos t + cos t ^ 3) / 4 := by
  unfold capMeasure
  rw [Z_five, show (5 - 2 : ℕ) = 3 from rfl, integral_sin_cube]; ring

theorem capMeasure_seven (t : ℝ) :
    capMeasure 7 t = (8 - 15 * cos t + 10 * cos t ^ 3 - 3 * cos t ^ 5) / 16 := by
  unfold capMeasure
  rw [Z_seven, show (7 - 2 : ℕ) = 5 from rfl, integral_sin_fifth]; ring

theorem capMeasure_six (t : ℝ) :
    capMeasure 6 t = (3 * t - 3 * sin t * cos t - 2 * sin t ^ 3 * cos t) / (3 * π) := by
  unfold capMeasure
  rw [Z_six, show (6 - 2 : ℕ) = 4 from rfl, integral_sin_fourth]
  field_simp

/-- `1/Z_d` as a dyadic enclosure (`Z_5 = 4/3`, `Z_6 = 3π/8`, `Z_7 = 16/15`); the trivial
`[0, 1]`-free junk `⟨0, 0⟩` off `d ∈ {5, 6, 7}` is never used (`mem_invZ` is stated on those). -/
def invZ (p d : Nat) : DI :=
  if d = 5 then ofRat p 3 4 else if d = 7 then ofRat p 15 16
  else if d = 6 then divPos p (ofInt p 8) (mul p (ofInt p 3) (piI p)) else ⟨0, 0⟩

theorem mem_ofNat (p n : Nat) : Mem p (ofInt p n) (n : ℝ) := by
  simpa using mem_ofInt p n

/-- `3π`'s enclosure has a positive lower end (a `decide`-able fact at each concrete `p`). -/
def threePiPos (p : Nat) : Prop := 0 < (mul p (ofInt p 3) (piI p)).lo

theorem mem_invZ (p : Nat) {d : ℕ} (hd : d = 5 ∨ d = 6 ∨ d = 7) (h3π : threePiPos p) :
    Mem p (invZ p d) (1 / ∫ x in (0 : ℝ)..π, sin x ^ (d - 2)) := by
  rcases hd with rfl | rfl | rfl
  · rw [Z_five]; unfold invZ; simp only [if_true]
    have := mem_ofRat p 3 (den := 4) (by norm_num); push_cast at this; convert this using 1; norm_num
  · rw [Z_six]; unfold invZ; simp only [show (6 : ℕ) ≠ 5 by norm_num, show (6 : ℕ) ≠ 7 by norm_num,
      if_false, if_true]
    have h8 := mem_ofNat p 8
    have h3 := mem_mul (mem_ofNat p 3) (mem_piI p)
    have := mem_divPos h3π h8 h3
    push_cast at this
    convert this using 1; field_simp
  · rw [Z_seven]; unfold invZ
    simp only [show (7 : ℕ) ≠ 5 by norm_num, if_false, if_true]
    have := mem_ofRat p 15 (den := 16) (by norm_num); push_cast at this; convert this using 1; norm_num

/-- An enclosure of `C_d(t)` from enclosures `X ∋ t`, `S ∋ sin t`, `C ∋ cos t` (`d ∈ {5, 6, 7}`). -/
def capEnclOf (p d : Nat) (X S C : DI) : DI :=
  if d = 5 then divNat (add (sub (ofInt p 2) (mul p (ofInt p 3) C)) (pow p C 3)) 4
  else if d = 7 then
    divNat (sub (add (sub (ofInt p 8) (mul p (ofInt p 15) C)) (mul p (ofInt p 10) (pow p C 3)))
      (mul p (ofInt p 3) (pow p C 5))) 16
  else if d = 6 then
    divPos p (sub (sub (mul p (ofInt p 3) X) (mul p (ofInt p 3) (mul p S C)))
      (mul p (ofInt p 2) (mul p (pow p S 3) C))) (mul p (ofInt p 3) (piI p))
  else ⟨0, 0⟩

theorem mem_capEnclOf (p : Nat) {d : ℕ} (hd : d = 5 ∨ d = 6 ∨ d = 7) (h3π : threePiPos p)
    {X S C : DI} {t : ℝ} (hX : Mem p X t) (hS : Mem p S (sin t)) (hC : Mem p C (cos t)) :
    Mem p (capEnclOf p d X S C) (capMeasure d t) := by
  rcases hd with rfl | rfl | rfl
  · rw [capMeasure_five]; unfold capEnclOf; simp only [if_true]
    have := mem_divNat (p := p) (n := 4) (by norm_num)
      (mem_add (mem_sub (mem_ofNat p 2) (mem_mul (mem_ofNat p 3) hC)) (mem_pow hC 3))
    push_cast at this
    exact this
  · rw [capMeasure_six]; unfold capEnclOf
    simp only [show (6 : ℕ) ≠ 5 by norm_num, show (6 : ℕ) ≠ 7 by norm_num, if_false, if_true]
    have h3 := mem_mul (mem_ofNat p 3) (mem_piI p)
    have := mem_divPos h3π (mem_sub (mem_sub (mem_mul (mem_ofNat p 3) hX)
      (mem_mul (mem_ofNat p 3) (mem_mul hS hC))) (mem_mul (mem_ofNat p 2) (mem_mul (mem_pow hS 3) hC))) h3
    push_cast at this
    have e : (3 * t - 3 * (sin t * cos t) - 2 * (sin t ^ 3 * cos t)) / (3 * π) =
        (3 * t - 3 * sin t * cos t - 2 * sin t ^ 3 * cos t) / (3 * π) := by ring
    rw [e] at this
    exact this
  · rw [capMeasure_seven]; unfold capEnclOf
    simp only [show (7 : ℕ) ≠ 5 by norm_num, if_false, if_true]
    have := mem_divNat (p := p) (n := 16) (by norm_num)
      (mem_sub (mem_add (mem_sub (mem_ofNat p 8) (mem_mul (mem_ofNat p 15) hC))
        (mem_mul (mem_ofNat p 10) (mem_pow hC 3))) (mem_mul (mem_ofNat p 3) (mem_pow hC 5)))
    push_cast at this
    exact this

/-- The grid point `mπ/J` as an enclosure at scale `2^p`. -/
def gridX (p J m : Nat) : DI := divNat (mul p (ofInt p m) (piI p)) J

theorem mem_gridX (p : Nat) {J : Nat} (hJ : 0 < J) (m : Nat) :
    Mem p (gridX p J m) ((m : ℝ) * π / J) := by
  unfold gridX
  have := mem_divNat (p := p) hJ (mem_mul (mem_ofNat p m) (mem_piI p))
  exact this

/-- `I` intersected with `[0, 1]` at scale `2^40` (`C_d` takes values in `[0, 1]` on `[0, π]`, so
the generator may ship `C̄[0]` and `C̄[J]` clamped there). -/
def clamp01 (I : DI) : DI := ⟨max I.lo 0, min I.hi (twoPow 40)⟩

theorem mem_clamp01 {I : DI} {x : ℝ} (h : Mem 40 I x) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    Mem 40 (clamp01 I) x := by
  unfold clamp01 Mem
  have h2p := twoPow_cast_pos 40
  constructor
  · simp only
    rcases le_total I.lo 0 with hl | hl
    · rw [max_eq_right hl]; simpa using h0
    · rw [max_eq_left hl]; exact h.1
  · simp only
    rcases le_total I.hi (twoPow 40) with hl | hl
    · rw [min_eq_left hl]; exact h.2
    · rw [min_eq_right hl, twoPow_cast, div_self h2p.ne']; exact h1

/-- The per-family grid check at `p' = 48`, halved to `40`: `C̄[m] ∋ C_d(mπ/J)`,
`cosT[m] ∋ cos(mπ/J)`, `sinT[m] ∋ sin(mπ/J)` for `m = 0, …`, the three lists walked in lockstep
(unequal lengths fail), ending exactly at `m = J + 1`. -/
def gridCheck (d J : Nat) : Nat → List (Int × Int) → List (Int × Int) → List (Int × Int) → Bool
  | m, [], [], [] => decide (m = J + 1)
  | m, g :: gs, c :: cs, s :: ss =>
      let X := gridX 48 J m
      let SC := Fast.sinCosTab 48 X 2
      let E := clamp01 (halve (capEnclOf 48 d X SC.1 SC.2) 8)
      let Ch := halve SC.2 8
      let Sh := halve SC.1 8
      (ile g.1 E.lo && ile E.hi g.2) && (ile c.1 Ch.lo && ile Ch.hi c.2) &&
        (ile s.1 Sh.lo && ile Sh.hi s.2) && gridCheck d J (m + 1) gs cs ss
  | _, _, _, _ => false

theorem mem_of_ile {p : Nat} {I : DI} {x : ℝ} (h : Mem p I x) {g : Int × Int}
    (hlo : ile g.1 I.lo = true) (hhi : ile I.hi g.2 = true) : Mem p ⟨g.1, g.2⟩ x :=
  Fast.mem_widen h ((ile_iff _ _).1 hlo) ((ile_iff _ _).1 hhi)

/-- Dropping `k` bits of scale outward: `Mem (p + k) I x → Mem p (halve I k) x`. -/
theorem mem_halve_scale {p k : Nat} {I : DI} {x : ℝ} (h : Mem (p + k) I x) : Mem p (halve I k) x := by
  unfold Mem at h ⊢
  unfold halve
  have h2k := twoPow_pos k
  have h2p := twoPow_cast_pos p
  have hpk : (2 : ℝ) ^ (p + k) = 2 ^ p * 2 ^ k := pow_add _ _ _
  constructor
  · have := fdiv_le (n := I.lo) h2k
    rw [twoPow_cast] at this
    calc ((fdiv I.lo (twoPow k) : Int) : ℝ) / 2 ^ p ≤ (I.lo : ℝ) / 2 ^ k / 2 ^ p :=
          div_le_div_of_nonneg_right this h2p.le
      _ = (I.lo : ℝ) / 2 ^ (p + k) := by rw [hpk]; ring
      _ ≤ x := h.1
  · have := le_cdiv (n := I.hi) h2k
    rw [twoPow_cast] at this
    calc x ≤ (I.hi : ℝ) / 2 ^ (p + k) := h.2
      _ = (I.hi : ℝ) / 2 ^ k / 2 ^ p := by rw [hpk]; ring
      _ ≤ ((cdiv I.hi (twoPow k) : Int) : ℝ) / 2 ^ p := div_le_div_of_nonneg_right this h2p.le

theorem gridCheck_sound {d J : Nat} (hd : d = 5 ∨ d = 6 ∨ d = 7) (hJ : 0 < J)
    (h3π : threePiPos 48) :
    ∀ (m₀ : Nat) (Cb cT sT : List (Int × Int)), gridCheck d J m₀ Cb cT sT = true →
      Cb.length + m₀ = J + 1 ∧ cT.length = Cb.length ∧ sT.length = Cb.length ∧
      (∀ i g, Cb[i]? = some g → Mem 40 ⟨g.1, g.2⟩ (capMeasure d (((i + m₀ : ℕ) : ℝ) * π / J))) ∧
      (∀ i c, cT[i]? = some c → Mem 40 ⟨c.1, c.2⟩ (cos (((i + m₀ : ℕ) : ℝ) * π / J))) ∧
      (∀ i s, sT[i]? = some s → Mem 40 ⟨s.1, s.2⟩ (sin (((i + m₀ : ℕ) : ℝ) * π / J))) := by
  intro m₀ Cb
  induction Cb generalizing m₀ with
  | nil =>
    intro cT sT h
    rcases cT with _ | ⟨c, cs⟩ <;> rcases sT with _ | ⟨s, ss⟩ <;> simp [gridCheck] at h
    simp [h]
  | cons g gs ih =>
    intro cT sT h
    rcases cT with _ | ⟨c, cs⟩ <;> rcases sT with _ | ⟨s, ss⟩ <;> simp only [gridCheck] at h
    all_goals try exact absurd h Bool.false_ne_true
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨hg1, hg2⟩, ⟨hc1, hc2⟩⟩, ⟨hs1, hs2⟩⟩, hrest⟩ := h
    obtain ⟨hlen, hlc, hls, hC, hco, hsi⟩ := ih (m₀ + 1) cs ss hrest
    have hX := mem_gridX 48 hJ m₀
    have hSC := Fast.mem_sinCosTab hX 2
    have hE := mem_capEnclOf 48 hd h3π hX hSC.1 hSC.2
    have hm₀J : m₀ ≤ J := by omega
    have hd2 : 2 ≤ d := by rcases hd with rfl | rfl | rfl <;> norm_num
    have hr0 : (0 : ℝ) ≤ (m₀ : ℝ) * π / J := by positivity
    have hrπ : (m₀ : ℝ) * π / J ≤ π := by
      rw [div_le_iff₀ (by exact_mod_cast hJ)]
      nlinarith [Real.pi_pos, (by exact_mod_cast hm₀J : (m₀ : ℝ) ≤ J)]
    have hE' := mem_clamp01 (mem_halve_scale (p := 40) (k := 8) hE) (capMeasure_nonneg' hd2 hr0 hrπ)
      (capMeasure_le_one' hd2 hr0 hrπ)
    refine ⟨by simp only [List.length_cons]; omega, by simp [hlc], by simp [hls], ?_, ?_, ?_⟩
    · intro i g' hi
      rcases i with _ | i
      · simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
        subst hi
        simpa using mem_of_ile hE' hg1 hg2
      · simp only [List.getElem?_cons_succ] at hi
        have := hC i g' hi
        rwa [show i + (m₀ + 1) = i + 1 + m₀ by omega] at this
    · intro i c' hi
      rcases i with _ | i
      · simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
        subst hi
        simpa using mem_of_ile (mem_halve_scale hSC.2) hc1 hc2
      · simp only [List.getElem?_cons_succ] at hi
        have := hco i c' hi
        rwa [show i + (m₀ + 1) = i + 1 + m₀ by omega] at this
    · intro i s' hi
      rcases i with _ | i
      · simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
        subst hi
        simpa using mem_of_ile (mem_halve_scale hSC.1) hs1 hs2
      · simp only [List.getElem?_cons_succ] at hi
        have := hsi i s' hi
        rwa [show i + (m₀ + 1) = i + 1 + m₀ by omega] at this

/-! ### B. The kernel on a band, `s` in closed form, the supremum of `C_d′` -/

/-- On `[x, y] ⊆ [0, π/2]` with `0 < x` and `2 ≤ L`, the kernel radius is at least
`min(L/(2 cos x), √2, 1/sin y)`: `L/(2 cos ·)` is increasing and `csc` decreasing on `(0, π/2)`,
and at `t = π/2` (only when `y = π/2`) `wRad = 1 = 1/sin y`. -/
theorem wRad_band_lower {L x y t : ℝ} (hL : 2 ≤ L) (hx : 0 < x) (hx' : x < π / 2) (hxt : x ≤ t)
    (hty : t ≤ y) (hy : y ≤ π / 2) :
    min (min (L / (2 * cos x)) (Real.sqrt 2)) (1 / sin y) ≤ wRad L t := by
  have hπ := Real.pi_pos
  have hcosx : 0 < cos x := cos_pos_of_mem_Ioo ⟨by linarith, hx'⟩
  have hsiny : 0 < sin y := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rcases lt_or_eq_of_le (hty.trans hy) with ht | ht
  · have hw : wRad L t = min (min (L / 2 / cos t) (Real.sqrt 2)) (cscCap t) := by simp [wRad, ht]
    rw [hw]
    have hcost : 0 < cos t := cos_pos_of_mem_Ioo ⟨by linarith, ht⟩
    have hsint : 0 < sin t := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hcsc : cscCap t = min (1 / sin t) (Real.sqrt 2) := by simp [cscCap, hsint.ne']
    rw [hcsc]
    have h1 : L / (2 * cos x) ≤ L / 2 / cos t := by
      rw [div_div]
      apply div_le_div_of_nonneg_left (by linarith) (by positivity)
      have := cos_le_cos_of_nonneg_of_le_pi hx.le (by linarith) hxt
      linarith
    have h2 : 1 / sin y ≤ 1 / sin t := by
      apply one_div_le_one_div_of_le hsint
      exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) hy hty
    refine le_min (le_min ?_ ?_) (le_min ?_ ?_)
    · exact (min_le_left _ _).trans ((min_le_left _ _).trans h1)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact (min_le_right _ _).trans h2
    · exact (min_le_left _ _).trans (min_le_right _ _)
  · rw [ht, wRad_of_half_pi_le le_rfl]
    have hy' : y = π / 2 := le_antisymm hy (ht ▸ hty)
    rw [hy', sin_pi_div_two]
    exact (min_le_right _ _).trans (by norm_num)

/-- On a band `[x, y]` with `0 < x < π/2` and `y ≤ π/2`, a lower bound `r ≥ 0` for
`min(L/(2 cos x), √2, 1/sin y)` gives `r^d ≤ w_L(t)` for `t ∈ [x, y]` (`2 ≤ L`). -/
theorem wKernel_band_lower {d : ℕ} {L x y t r : ℝ} (hL : 2 ≤ L) (hx : 0 < x) (hx' : x < π / 2)
    (hxt : x ≤ t) (hty : t ≤ y) (hy : y ≤ π / 2) (hr0 : 0 ≤ r)
    (hr : r ≤ min (min (L / (2 * cos x)) (Real.sqrt 2)) (1 / sin y)) :
    r ^ d ≤ wKernel d L t := by
  unfold wKernel
  exact pow_le_pow_left₀ hr0 (hr.trans (wRad_band_lower hL hx hx' hxt hty hy)) d

/-- Beyond `π/2`, and on any band inside `[0, π]`, `1 ≤ w_L` (`2 ≤ L`). -/
theorem one_le_wKernel {d : ℕ} {L t : ℝ} (hL : 2 ≤ L) (ht0 : 0 ≤ t) (htπ : t ≤ π) :
    1 ≤ wKernel d L t := by
  unfold wKernel
  exact one_le_pow₀ (one_le_wRad hL ht0 htπ)

/-- On `[0, x₀]` with `L ≤ 2√2 cos x₀` and `L sin x₀ ≤ 2 cos x₀` (`0 ≤ x₀ < π/2`, `2 ≤ L`), the
kernel radius is `L/(2 cos t)`. -/
theorem wRad_eq_sec {L x₀ t : ℝ} (hL : 2 ≤ L) (hx₀ : x₀ < π / 2) (hc : L ≤ 2 * Real.sqrt 2 * cos x₀)
    (hs : L * sin x₀ ≤ 2 * cos x₀) (ht0 : 0 ≤ t) (htx : t ≤ x₀) : wRad L t = L / (2 * cos t) := by
  have hπ := Real.pi_pos
  have hx0 : 0 ≤ x₀ := ht0.trans htx
  have hcost : 0 < cos t := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcosx : 0 < cos x₀ := cos_pos_of_mem_Ioo ⟨by linarith, hx₀⟩
  have hcc : cos x₀ ≤ cos t := cos_le_cos_of_nonneg_of_le_pi ht0 (by linarith) htx
  have hw : wRad L t = min (min (L / 2 / cos t) (Real.sqrt 2)) (cscCap t) := by
    simp [wRad, show t < π / 2 by linarith]
  rw [hw, div_div]
  have hsec_le : L / (2 * cos t) ≤ Real.sqrt 2 := by
    rw [div_le_iff₀ (by positivity)]
    calc L ≤ 2 * Real.sqrt 2 * cos x₀ := hc
      _ ≤ Real.sqrt 2 * (2 * cos t) := by nlinarith [Real.sqrt_nonneg 2]
  have hsec_csc : L / (2 * cos t) ≤ cscCap t := by
    unfold cscCap
    split_ifs with h0
    · exact hsec_le
    · refine le_min ?_ hsec_le
      have hsint : 0 < sin t := lt_of_le_of_ne (sin_nonneg_of_nonneg_of_le_pi ht0 (by linarith))
        (Ne.symm h0)
      rw [div_le_div_iff₀ (by positivity) hsint]
      have hss : sin t ≤ sin x₀ := sin_le_sin_of_le_of_le_pi_div_two (by linarith) hx₀.le htx
      calc L * sin t ≤ L * sin x₀ := mul_le_mul_of_nonneg_left hss (by linarith)
        _ ≤ 2 * cos x₀ := hs
        _ ≤ 1 * (2 * cos t) := by linarith
  rw [min_eq_left hsec_le, min_eq_left hsec_csc]

/-- **`s` in closed form**: `∫₀^{x₀} w_L C_d′ = (L/2)^d tan^{d−1}(x₀) / ((d − 1) Z_d)` under the
hypotheses of `wRad_eq_sec` (`3 ≤ d`). -/
theorem s_closed_form {d : ℕ} (hd : 3 ≤ d) {L x₀ : ℝ} (hL : 2 ≤ L) (hx0 : 0 ≤ x₀) (hx₀ : x₀ < π / 2)
    (hc : L ≤ 2 * Real.sqrt 2 * cos x₀) (hs : L * sin x₀ ≤ 2 * cos x₀) :
    ∫ t in (0 : ℝ)..x₀, wKernel d L t * capDensity d t =
      (L / 2) ^ d * tan x₀ ^ (d - 1) / ((d - 1 : ℕ) * ∫ x in (0 : ℝ)..π, sin x ^ (d - 2)) := by
  have hπ := Real.pi_pos
  set Z := ∫ x in (0 : ℝ)..π, sin x ^ (d - 2) with hZ
  have hZpos : 0 < Z := integral_sin_pow_pos d
  -- the integrand is `(L/2)^d tan^{d−2} sec² / Z` on `[0, x₀]`
  have hint : ∀ t ∈ uIcc (0 : ℝ) x₀, wKernel d L t * capDensity d t =
      (L / 2) ^ d / Z * (tan t ^ (d - 2) * (1 / cos t ^ 2)) := by
    intro t ht
    rw [uIcc_of_le hx0] at ht
    have hcost : 0 < cos t := cos_pos_of_mem_Ioo ⟨by linarith [ht.1], by linarith [ht.2]⟩
    unfold wKernel capDensity
    rw [wRad_eq_sec hL hx₀ hc hs ht.1 ht.2, tan_eq_sin_div_cos, ← hZ]
    have hcd : cos t ^ d = cos t ^ (d - 2) * cos t ^ 2 := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [div_pow, mul_pow, div_pow, div_pow, hcd]
    field_simp
  rw [intervalIntegral.integral_congr hint, intervalIntegral.integral_const_mul]
  -- `tan^{d−1}/(d−1)` is an antiderivative of `tan^{d−2} sec²` on `[0, x₀]`
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) x₀,
      HasDerivAt (fun t => tan t ^ (d - 1) / (d - 1 : ℕ)) (tan t ^ (d - 2) * (1 / cos t ^ 2)) t := by
    intro t ht
    rw [uIcc_of_le hx0] at ht
    have hcost : cos t ≠ 0 := (cos_pos_of_mem_Ioo ⟨by linarith [ht.1], by linarith [ht.2]⟩).ne'
    have h := (hasDerivAt_tan hcost).pow (d - 1)
    have hd1 : ((d - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : d - 1 ≠ 0)
    have := h.div_const ((d - 1 : ℕ) : ℝ)
    convert this using 1
    have hd2 : d - 1 - 1 = d - 2 := by omega
    rw [hd2]
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv]
  · simp only [tan_zero]
    have hd1 : d - 1 ≠ 0 := by omega
    rw [zero_pow hd1]
    field_simp
    ring
  · -- integrability: continuous on the closed band
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hx0]
    apply ContinuousOn.mul
    · apply ContinuousOn.pow
      exact Real.continuousOn_tan.mono fun t ht =>
        (cos_pos_of_mem_Ioo ⟨by linarith [ht.1], by linarith [ht.2]⟩).ne'
    · apply ContinuousOn.div continuousOn_const (continuous_cos.continuousOn.pow 2)
      intro t ht
      exact (pow_pos (cos_pos_of_mem_Ioo ⟨by linarith [ht.1], by linarith [ht.2]⟩) 2).ne'

/-- `sup_{[a, b]} C_d′ ≤ C_d′(min b (π/2))` for `0 ≤ a ≤ min b (π/2)`, `b ≤ π`: `sin^{d−2}` is
increasing on `[0, π/2]` and at most `1`. -/
theorem sSup_capDensity_le {d : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbπ : b ≤ π) :
    sSup (capDensity d '' Icc a b) ≤ capDensity d (min b (π / 2)) := by
  have hπ := Real.pi_pos
  have hZ := integral_sin_pow_pos d
  refine csSup_le ⟨capDensity d a, a, ⟨le_rfl, hab⟩, rfl⟩ fun y hy => ?_
  obtain ⟨t, ⟨hat, htb⟩, rfl⟩ := hy
  unfold capDensity
  apply div_le_div_of_nonneg_right _ hZ.le
  have hsint : 0 ≤ sin t := sin_nonneg_of_nonneg_of_le_pi (ha.trans hat) (htb.trans hbπ)
  apply pow_le_pow_left₀ hsint
  by_cases h : t ≤ π / 2
  · exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) (min_le_right _ _) (le_min htb h)
  · push Not at h
    calc sin t ≤ 1 := sin_le_one t
      _ = sin (π / 2) := sin_pi_div_two.symm
      _ = sin (min b (π / 2)) := by rw [min_eq_right (by linarith)]

end Sausage.Small.DP
