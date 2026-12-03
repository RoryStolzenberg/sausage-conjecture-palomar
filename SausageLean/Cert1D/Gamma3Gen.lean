module

public import SausageLean.Cert1D.Gamma2Gen
public import SausageLean.Cert1D.GhatClosed2
public import SausageLean.Cert1D.TripleBridge

@[expose] public section

/-!
# The kernel certificate for `Γ₃ > 0` at general `d`

The stage-1 certificate of the three-point bound `Γ₃ > 0`: by `TripleBridge.lean`,
`𝔐(E, 2) ≥ Σ_{i<j} F(γ_ij)` with
`F(γ) = 1/3 + (2 + K)(2π/3 − γ)/(4π) − K Jcl(γ)`, so it suffices that **`F > 0` on `[γ₀, π]`**.

* On the acute side, `Jcl(γ) = 1/K − (1/π) ∫_0^{γ/2} Ĝ`, so `4π F(γ) = 4K ∫_0^{γ/2} Ĝ − 8π/3 +
  (2 + K)(2π/3 − γ)`: the Riemann lower sum of `Ĝ` of `Gamma2Gen.lean`'s walk, with the boxes
  evaluated by the cancellation-free closed form `GhatCF2` (`GhatClosed2.lean`), and the linear
  part at the panel's right end (`verdict3`). An acute panel may overhang `π/2`: there
  `Jcl = cot(γ/2)/π ≤ 1/π` and `∫_0^{γ_lo/2} Ĝ ≤ ∫_0^{π/4} Ĝ = π/K − 1` make the same bound valid.
* On the obtuse side `(π/2, π]`, `Jcl(γ) = cot(γ/2)/π` (`0` at `π`) is non-increasing, so
  `4π F(γ) ≥ 4π/3 + (2 + K)(2π/3 − γ_hi) − 4K cot(γ_lo/2)` on a panel (`checkObt`).

In words: a panel is certified when the kernel's lower bound of `4π F` over
the whole panel is greater than zero.
-/

open Real Sausage.Cert Sausage.Cert.DI MeasureTheory InnerProductGeometry Sausage

namespace Sausage.Cert1D

/-! ### `GhatCF2` on an `m`-interval -/

/-- `P_k(x)` in interval arithmetic, by the same recursion. -/
def PkDI (p : Nat) (X : DI) : Nat → DI
  | 0 => ⟨0, 0⟩
  | k + 1 => add (ofInt p 1) (mul p (sub (ofInt p 1) X) (PkDI p X k))

theorem mem_PkDI {p : Nat} {X : DI} {x : ℝ} (hX : Mem p X x) :
    ∀ k, Mem p (PkDI p X k) (Pk k x)
  | 0 => by
    simp only [PkDI, Pk]
    unfold Mem; simp
  | k + 1 => by
    have h1 : Mem p (ofInt p 1) 1 := by simpa using mem_ofInt p 1
    simp only [PkDI, Pk]
    exact mem_add h1 (mem_mul (mem_sub h1 hX) (mem_PkDI hX k))

/-- `GhatCF2 d` on the interval `X ∋ m`, guarded on its divisions. -/
def ghatCF2DI (p m d : Nat) (X : DI) : DI × Bool :=
  let c := cosC p m X
  let t := divG p (sinC p m X) c
  let x := pow p t.1 2
  let om := sub (ofInt p 1) x
  let q := sqrtNN p om
  let odd := if (d - 2) % 2 = 1 then divG p (pow p om ((d - 2) / 2)) (add (ofInt p 1) q)
    else (⟨0, 0⟩, true)
  let r := divG p (add (add (pow p q (d - 2)) (PkDI p x ((d - 2) / 2))) odd.1) (pow p c 2)
  (r.1, t.2 && odd.2 && r.2)

theorem mem_ghatCF2DI {p m d : Nat} {X : DI} {x : ℝ} (hX : Mem p X x)
    (hg : (ghatCF2DI p m d X).2 = true) : Mem p (ghatCF2DI p m d X).1 (GhatCF2 d x) := by
  have h0 : Mem p ⟨0, 0⟩ (0 : ℝ) := by unfold Mem; simp
  have h1 : Mem p (ofInt p 1) 1 := by simpa using mem_ofInt p 1
  have hc := mem_cosC (m := m) hX
  have hs := mem_sinC (m := m) hX
  unfold ghatCF2DI at hg ⊢
  unfold GhatCF2
  simp only [Bool.and_eq_true] at hg
  have ht := mem_divG hs hc hg.1.1
  have hx := mem_pow ht 2
  have hom := mem_sub h1 hx
  have hq := mem_sqrtNN hom
  have hpk := mem_PkDI hx ((d - 2) / 2)
  by_cases he : (d - 2) % 2 = 1
  · simp only [he, ↓reduceIte] at hg ⊢
    have hodd := mem_divG (mem_pow hom ((d - 2) / 2)) (mem_add h1 hq) hg.1.2
    exact mem_divG (mem_add (mem_add (mem_pow hq (d - 2)) hpk) hodd) (mem_pow hc 2) hg.2
  · simp only [he, ↓reduceIte] at hg ⊢
    exact mem_divG (mem_add (mem_add (mem_pow hq (d - 2)) hpk) h0) (mem_pow hc 2) hg.2

/-! ### Boxes and the walk, as `Gamma2Gen.lean` with the new box evaluator -/

/-- A lower bound of `Ĝ` on the box `[i h, (i + 1) h] / 2^p`, floored at `1`. -/
def boxLo2 (p m d : Nat) (h : Int) (i : Nat) : Int :=
  if i = 0 then twoPow p else boxLoOf p (ghatCF2DI p m d ⟨i * h, (i + 1) * h⟩)

theorem twoPow_le_boxLo2 (p m d : Nat) (h : Int) (i : Nat) : twoPow p ≤ boxLo2 p m d h i := by
  unfold boxLo2 boxLoOf
  split_ifs
  · exact le_rfl
  · rw [imax_eq]; exact le_max_right _ _
  · exact le_rfl

theorem boxLo2_sound {p m d : Nat} (hd : 3 ≤ d) {h : Int} (hh : 0 < h) (i : Nat)
    (hbox : ((i : ℝ) + 1) * h / 2 ^ p ≤ π / 4) {x : ℝ} (hx0 : (i : ℝ) * h / 2 ^ p ≤ x)
    (hx1 : x ≤ ((i : ℝ) + 1) * h / 2 ^ p) : (boxLo2 p m d h i : ℝ) / 2 ^ p ≤ Ghat d x := by
  have h2p := twoPow_cast_pos p
  have hone : (twoPow p : ℝ) / 2 ^ p ≤ Ghat d x := by
    rw [twoPow_cast, div_self h2p.ne']; exact one_le_Ghat hd x
  unfold boxLo2 boxLoOf
  split_ifs with hi hg
  · exact hone
  · rw [imax_eq, Int.cast_max, ← max_div_div_right h2p.le, max_le_iff]
    refine ⟨?_, hone⟩
    have hX : Mem p ⟨(i : Int) * h, ((i : Nat) + 1 : Int) * h⟩ x := by
      constructor <;> push_cast <;> assumption
    have hmem := mem_ghatCF2DI (m := m) (d := d) hX hg
    have hhr : (0 : ℝ) < h := by exact_mod_cast hh
    have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hi
    have hxpos : 0 < x := lt_of_lt_of_le (by positivity) hx0
    have hx4 : x ≤ π / 4 := hx1.trans hbox
    rw [← Ghat_eq_cf2 hd hxpos hx4] at hmem
    exact hmem.1
  · exact hone

theorem invT_step2 {p m d : Nat} (hd : 3 ≤ d) {h : Int} (hh : 0 < h) {n : Nat} {T : Int}
    (hbox : ((n : ℝ) + 1) * h / 2 ^ p ≤ π / 4) (hT : invT p d h n T) :
    invT p d h (n + 1) (T + boxLo2 p m d h n) := by
  have h2p := twoPow_cast_pos p
  have hhr : (0 : ℝ) < h := by exact_mod_cast hh
  have hb := twoPow_le_boxLo2 p m d h n
  have hb0 : 0 ≤ boxLo2 p m d h n := (twoPow_pos p).le.trans hb
  have hT0 := hT.1
  refine ⟨by omega, ?_⟩
  have hc := continuous_Ghat hd
  have hii : ∀ a b : ℝ, IntervalIntegrable (Ghat d) volume a b :=
    fun a b => hc.intervalIntegrable a b
  have hle : (n : ℝ) * h / 2 ^ p ≤ ((n : ℝ) + 1) * h / 2 ^ p := by
    apply div_le_div_of_nonneg_right _ h2p.le
    nlinarith
  rw [Nat.cast_succ, ← intervalIntegral.integral_add_adjacent_intervals (hii _ _) (hii _ _)
    (b := (n : ℝ) * h / 2 ^ p)]
  have hmono : (∫ _ in ((n : ℝ) * h / 2 ^ p)..(((n : ℝ) + 1) * h / 2 ^ p),
      ((boxLo2 p m d h n : ℝ) / 2 ^ p)) ≤
      ∫ x in ((n : ℝ) * h / 2 ^ p)..(((n : ℝ) + 1) * h / 2 ^ p), Ghat d x := by
    refine intervalIntegral.integral_mono_on hle intervalIntegrable_const (hii _ _)
      fun x hx => ?_
    exact boxLo2_sound hd hh n hbox hx.1 hx.2
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  have hw : ((n : ℝ) + 1) * h / 2 ^ p - (n : ℝ) * h / 2 ^ p = (h : ℝ) / 2 ^ p := by ring
  rw [hw] at hmono
  have key : ((T + boxLo2 p m d h n : ℤ) : ℝ) / 2 ^ p * ((h : ℝ) / 2 ^ p) =
      (T : ℝ) / 2 ^ p * ((h : ℝ) / 2 ^ p) + (h : ℝ) / 2 ^ p * ((boxLo2 p m d h n : ℝ) / 2 ^ p) := by
    push_cast; ring
  rw [key]
  linarith [hT.2, hmono]

/-! ### The acute verdict -/

/-- `2π/3` and `8π/3` at scale `p`. -/
def twoPiThird (p : Nat) : DI := divNat (mul p (ofInt p 2) (piI p)) 3
def eightPiThird (p : Nat) : DI := divNat (mul p (ofInt p 8) (piI p)) 3
def fourPiThird (p : Nat) : DI := divNat (mul p (ofInt p 4) (piI p)) 3

theorem mem_twoPiThird (p : Nat) : Mem p (twoPiThird p) (2 * π / 3) :=
  mem_divNat (by norm_num) (mem_mul (by simpa using mem_ofInt p 2) (mem_piI p))
theorem mem_eightPiThird (p : Nat) : Mem p (eightPiThird p) (8 * π / 3) :=
  mem_divNat (by norm_num) (mem_mul (by simpa using mem_ofInt p 8) (mem_piI p))
theorem mem_fourPiThird (p : Nat) : Mem p (fourPiThird p) (4 * π / 3) :=
  mem_divNat (by norm_num) (mem_mul (by simpa using mem_ofInt p 4) (mem_piI p))

/-- The acute verdict at box index `i` (panel `[2 i h, 2 (i + P) h] / 2^p`) from the prefix sum
`T`: `0 < 4 K L − 8π/3 + (2 + K)(2π/3 − γ_hi)` with `L = ⌊T h / 2^p⌋ / 2^p ≤ ∫_0^{i h / 2^p} Ĝ`. -/
def verdict3 (p : Nat) (K : DI) (h : Int) (i P : Nat) (T : Int) : Bool :=
  let v := fdiv (T * h) (twoPow p)
  let gb : DI := ⟨2 * ((i + P : Nat) : Int) * h, 2 * ((i + P : Nat) : Int) * h⟩
  let G := sub (add (mul p (ofInt p 4) (mul p K ⟨v, v⟩))
    (mul p (add (ofInt p 2) K) (sub (twoPiThird p) gb))) (eightPiThird p)
  ile 1 G.lo

/-- What a certified acute panel says. -/
def PanelOK3 (p d : Nat) (h : Int) (i P : Nat) : Prop :=
  ∀ γ : ℝ, 2 * (i : ℝ) * h / 2 ^ p ≤ γ → γ ≤ 2 * ((i : ℝ) + P) * h / 2 ^ p → 0 < Fgam d γ

/-- `cot(γ/2) ≤ 1` for `γ ∈ [π/2, π]`. -/
private lemma aux_g3_cot_le_one {γ : ℝ} (h1 : π / 2 ≤ γ) (h2 : γ ≤ π) :
    Real.cos (γ / 2) / Real.sin (γ / 2) ≤ 1 := by
  have hp := Real.pi_pos
  have hs : 0 < Real.sin (γ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rw [div_le_one hs, ← Real.sin_pi_div_two_sub]
  exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)

/-- `Jcl γ ≤ 1/π` on `[π/2, π]`. -/
private lemma aux_g3_Jcl_le {d : ℕ} {γ : ℝ} (h1 : π / 2 ≤ γ) (h2 : γ ≤ π) (hd : 3 ≤ d) :
    Jcl d γ ≤ 1 / π := by
  have hp := Real.pi_pos
  unfold Jcl
  split_ifs with hle hlt
  · -- `γ = π/2`
    have hγ : γ = π / 2 := le_antisymm hle h1
    subst hγ
    rw [show π / 2 / 2 = π / 4 by ring, integral_Ghat_quarter hd]
    have hK := K_pos d
    have e : 1 / Sausage.K d - (π / Sausage.K d - 1) / π = 1 / π := by field_simp; ring
    rw [e]
  · exact div_le_div_of_nonneg_right (aux_g3_cot_le_one h1 h2) hp.le
  · positivity

theorem verdict3_sound {p d : Nat} (hd : 3 ≤ d) {K : DI} (hK : Mem p K (Sausage.K d))
    (hKlo : 0 ≤ K.lo) {h : Int} (hh : 0 < h) {i P : Nat} {T : Int} (hT : invT p d h i T)
    (hbox : (i : ℝ) * h / 2 ^ p ≤ π / 4) (hend : 2 * ((i : ℝ) + P) * h / 2 ^ p ≤ π)
    (hv : verdict3 p K h i P T = true) : PanelOK3 p d h i P := by
  intro γ hγa hγb
  have hp := Real.pi_pos
  have h2p := twoPow_cast_pos p
  have hhr : (0 : ℝ) < h := by exact_mod_cast hh
  have hKpos := K_pos d
  unfold verdict3 at hv
  -- the real number `L = ⌊T h / 2^p⌋ / 2^p` is `≤ ∫_0^{i h / 2^p} Ĝ`
  set v : Int := fdiv (T * h) (twoPow p) with hvdef
  have hvL : (v : ℝ) / 2 ^ p ≤ (T : ℝ) / 2 ^ p * ((h : ℝ) / 2 ^ p) := by
    have := fdiv_le (n := T * h) (twoPow_pos p)
    push_cast [twoPow_cast] at this
    rw [hvdef]
    calc ((fdiv (T * h) (twoPow p) : Int) : ℝ) / 2 ^ p ≤ ((T : ℝ) * h / 2 ^ p) / 2 ^ p :=
          div_le_div_of_nonneg_right this h2p.le
      _ = _ := by ring
  have hc := continuous_Ghat hd
  have hGnn : ∀ x, 0 ≤ Ghat d x := fun x => zero_le_one.trans (one_le_Ghat hd x)
  have hint : (v : ℝ) / 2 ^ p ≤ ∫ x in (0 : ℝ)..((i : ℝ) * h / 2 ^ p), Ghat d x :=
    hvL.trans hT.2
  -- the enclosure of `G`
  have hvm : Mem p ⟨v, v⟩ ((v : ℝ) / 2 ^ p) := ⟨le_rfl, le_rfl⟩
  have h4 : Mem p (ofInt p 4) 4 := by simpa using mem_ofInt p 4
  have h2 : Mem p (ofInt p 2) 2 := by simpa using mem_ofInt p 2
  have hgb : Mem p ⟨2 * ((i + P : Nat) : Int) * h, 2 * ((i + P : Nat) : Int) * h⟩
      (2 * ((i : ℝ) + P) * h / 2 ^ p) := by
    constructor <;> push_cast <;> exact le_rfl
  have hG := mem_sub (mem_add (mem_mul h4 (mem_mul hK hvm))
    (mem_mul (mem_add h2 hK) (mem_sub (mem_twoPiThird p) hgb))) (mem_eightPiThird p)
  have hGpos := hG.pos_of_lo_pos (by have := (ile_iff _ _).1 hv; omega)
  -- `4π F(γ) ≥ G`
  set γb := 2 * ((i : ℝ) + P) * h / 2 ^ p with hγbdef
  have hlin : (2 + Sausage.K d) * (2 * π / 3 - γb) ≤ (2 + Sausage.K d) * (2 * π / 3 - γ) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  suffices h4F : 4 * Sausage.K d * ((v : ℝ) / 2 ^ p) - 8 * π / 3 +
      (2 + Sausage.K d) * (2 * π / 3 - γb) ≤ 4 * π * Fgam d γ by
    have : 0 < 4 * π * Fgam d γ := by linarith
    exact pos_of_mul_pos_right this (by positivity)
  unfold Fgam
  by_cases hγ2 : γ ≤ π / 2
  · -- acute: `Jcl = 1/K − ∫/π`, `∫_0^{γ/2} Ĝ ≥ ∫_0^{i h / 2^p} Ĝ ≥ L`
    have hJ : Jcl d γ = 1 / Sausage.K d - (∫ m in (0 : ℝ)..(γ / 2), Ghat d m) / π := by
      unfold Jcl; rw [if_pos hγ2]
    rw [hJ]
    have hmono : (∫ x in (0 : ℝ)..((i : ℝ) * h / 2 ^ p), Ghat d x) ≤
        ∫ x in (0 : ℝ)..(γ / 2), Ghat d x := by
      refine intervalIntegral.integral_mono_interval le_rfl (by positivity) (by
        have e : (i : ℝ) * h / 2 ^ p = (2 * (i : ℝ) * h / 2 ^ p) / 2 := by ring
        rw [e]; linarith)
        (Filter.Eventually.of_forall hGnn) (hc.intervalIntegrable _ _)
    have hI := hint.trans hmono
    have e : 4 * π * (1 / 3 + (2 + Sausage.K d) * (2 * π / 3 - γ) / (4 * π) -
        Sausage.K d * (1 / Sausage.K d - (∫ m in (0 : ℝ)..(γ / 2), Ghat d m) / π)) =
        4 * Sausage.K d * (∫ m in (0 : ℝ)..(γ / 2), Ghat d m) - 8 * π / 3 +
          (2 + Sausage.K d) * (2 * π / 3 - γ) := by
      field_simp
      try ring
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left hI hKpos.le]
  · -- overhang past `π/2`: `Jcl ≤ 1/π` and `L ≤ ∫_0^{π/4} Ĝ = π/K − 1`
    push_neg at hγ2
    have hJ := aux_g3_Jcl_le hγ2.le (hγb.trans hend) hd
    have hmono : (∫ x in (0 : ℝ)..((i : ℝ) * h / 2 ^ p), Ghat d x) ≤
        ∫ x in (0 : ℝ)..(π / 4), Ghat d x := by
      refine intervalIntegral.integral_mono_interval le_rfl (by positivity) hbox
        (Filter.Eventually.of_forall hGnn) (hc.intervalIntegrable _ _)
    rw [integral_Ghat_quarter hd] at hmono
    have hI := hint.trans hmono
    have e : 4 * π * (1 / 3 + (2 + Sausage.K d) * (2 * π / 3 - γ) / (4 * π) -
        Sausage.K d * Jcl d γ) = 4 * π / 3 + (2 + Sausage.K d) * (2 * π / 3 - γ) -
          4 * π * Sausage.K d * Jcl d γ := by
      field_simp
      try ring
    rw [e]
    have hKJ : 4 * π * Sausage.K d * Jcl d γ ≤ 4 * Sausage.K d := by
      have := mul_le_mul_of_nonneg_left hJ (by positivity : (0 : ℝ) ≤ 4 * π * Sausage.K d)
      rwa [show 4 * π * Sausage.K d * (1 / π) = 4 * Sausage.K d by field_simp] at this
    have hKL : 4 * Sausage.K d * ((v : ℝ) / 2 ^ p) ≤ 4 * π - 4 * Sausage.K d := by
      have := mul_le_mul_of_nonneg_left hI (by positivity : (0 : ℝ) ≤ 4 * Sausage.K d)
      rwa [show 4 * Sausage.K d * (π / Sausage.K d - 1) = 4 * π - 4 * Sausage.K d by
        field_simp] at this
    linarith

/-- The acute walk: `Gamma2Gen.lean`'s `walk` with `boxLo2` and `verdict3`. -/
def walk3 (p m d : Nat) (K : DI) (h : Int) (n₀ P : Nat) : Nat → Nat → Nat → Int → Int × Bool
  | 0, _, _, T => (T, false)
  | fuel + 1, lo, hi, T =>
    if hi ≤ lo then (T, true)
    else if hi = lo + 1 then
      let ok := if n₀ ≤ lo ∧ (lo - n₀) % P = 0 then verdict3 p K h lo P T else true
      (T + boxLo2 p m d h lo, ok)
    else
      let r1 := walk3 p m d K h n₀ P fuel lo ((lo + hi) / 2) T
      let r2 := walk3 p m d K h n₀ P fuel ((lo + hi) / 2) hi r1.1
      (r2.1, r1.2 && r2.2)

theorem walk3_sound {p m d : Nat} (hd : 3 ≤ d) {K : DI} (hK : Mem p K (Sausage.K d))
    (hKlo : 0 ≤ K.lo) {h : Int} (hh : 0 < h) (n₀ P M : Nat)
    (hend : ∀ i, n₀ ≤ i → (i - n₀) % P = 0 → i < M → 2 * ((i : ℝ) + P) * h / 2 ^ p ≤ π)
    (fuel : Nat) :
    ∀ (lo hi : Nat) (T : Int), lo ≤ hi → hi ≤ M → ((hi : ℝ) * h / 2 ^ p ≤ π / 4) →
      invT p d h lo T →
      (walk3 p m d K h n₀ P fuel lo hi T).2 = true →
      invT p d h hi (walk3 p m d K h n₀ P fuel lo hi T).1 ∧
        ∀ i, lo ≤ i → i < hi → n₀ ≤ i → (i - n₀) % P = 0 → PanelOK3 p d h i P := by
  induction fuel with
  | zero => intro lo hi T _ _ _ _ hw; simp [walk3] at hw
  | succ fuel ih =>
    intro lo hi T hlh hM hbox hT hw
    have h2p := twoPow_cast_pos p
    have hhr : (0 : ℝ) < h := by exact_mod_cast hh
    by_cases hle : hi ≤ lo
    · have : hi = lo := le_antisymm hle hlh
      subst this
      simp only [walk3, le_refl, if_true]
      exact ⟨hT, fun i h1 h2 => by omega⟩
    · by_cases heq : hi = lo + 1
      · subst heq
        simp only [walk3, if_neg hle, if_true] at hw ⊢
        have hbox' : ((lo : ℝ) + 1) * h / 2 ^ p ≤ π / 4 := by push_cast at hbox; exact hbox
        refine ⟨invT_step2 hd hh hbox' hT, fun i h1 h2 h3 h4 => ?_⟩
        have : i = lo := by omega
        subst this
        rw [if_pos ⟨h3, h4⟩] at hw
        have hbox0 : (i : ℝ) * h / 2 ^ p ≤ π / 4 := by
          refine le_trans ?_ hbox'
          apply div_le_div_of_nonneg_right _ h2p.le
          nlinarith
        exact verdict3_sound hd hK hKlo hh hT hbox0 (hend i h3 h4 (by omega)) hw
      · simp only [walk3, if_neg hle, if_neg heq, Bool.and_eq_true] at hw ⊢
        have hmid1 : lo ≤ (lo + hi) / 2 := by omega
        have hmid2 : (lo + hi) / 2 ≤ hi := by omega
        have hmid : (((lo + hi) / 2 : Nat) : ℝ) * h / 2 ^ p ≤ π / 4 := by
          refine le_trans ?_ hbox
          apply div_le_div_of_nonneg_right _ h2p.le
          apply mul_le_mul_of_nonneg_right _ hhr.le
          exact_mod_cast hmid2
        obtain ⟨hT1, hP1⟩ := ih lo ((lo + hi) / 2) T hmid1 (by omega) hmid hT hw.1
        obtain ⟨hT2, hP2⟩ := ih ((lo + hi) / 2) hi _ hmid2 hM hbox hT1 hw.2
        refine ⟨hT2, fun i h1 h2 h3 h4 => ?_⟩
        by_cases hi' : i < (lo + hi) / 2
        · exact hP1 i h1 hi' h3 h4
        · exact hP2 i (by omega) h2 h3 h4

/-! ### The obtuse side -/

/-- The obtuse panel `[A, B] / 2^p ⊆ (π/2, π]`: guards `π.hi < 2A`, `A ≤ B`, `A < π.lo`, the
division guard of `cot(A/2)`, and `0 < (4π/3 + (2 + K)(2π/3 − B) − 4 K cot(A/2)).lo`. -/
def checkObt (p m : Nat) (K : DI) (A B : Int) : Bool :=
  let ha := halve ⟨A, A⟩ 1
  let ct := divG p (cosC p m ha) (sinC p m ha)
  let G := sub (add (fourPiThird p) (mul p (add (ofInt p 2) K) (sub (twoPiThird p) ⟨B, B⟩)))
    (mul p (ofInt p 4) (mul p K ct.1))
  ile ((piI p).hi + 1) (2 * A) && ile A B && ile (A + 1) (piI p).lo && ct.2 && ile 1 G.lo

theorem checkObt_sound {p m d : Nat} (hd : 3 ≤ d) {K : DI} (hK : Mem p K (Sausage.K d))
    {A B : Int} (h : checkObt p m K A B = true) :
    ∀ γ : ℝ, (A : ℝ) / 2 ^ p ≤ γ → γ ≤ (B : ℝ) / 2 ^ p → γ ≤ π → 0 < Fgam d γ := by
  intro γ hγa hγb hγπ
  have hp := Real.pi_pos
  have h2p := twoPow_cast_pos p
  have hpi := mem_piI p
  have hKpos := K_pos d
  unfold checkObt at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hA, hAB⟩, hAπ⟩, hct⟩, hG⟩ := h
  set a : ℝ := (A : ℝ) / 2 ^ p with hadef
  have ha2 : π / 2 < a := by
    have h' : (((piI p).hi + 1 : Int) : ℝ) ≤ ((2 * A : Int) : ℝ) := Int.cast_le.2 ((ile_iff _ _).1 hA)
    push_cast at h'
    have := hpi.2
    rw [le_div_iff₀ h2p] at this
    rw [hadef, lt_div_iff₀ h2p]
    linarith
  have haπ : a < π := by
    have h' : ((A + 1 : Int) : ℝ) ≤ (((piI p).lo : Int) : ℝ) := Int.cast_le.2 ((ile_iff _ _).1 hAπ)
    push_cast at h'
    have := hpi.1
    rw [div_le_iff₀ h2p] at this
    rw [hadef, div_lt_iff₀ h2p]
    linarith
  have hAm : Mem p ⟨A, A⟩ a := ⟨le_rfl, le_rfl⟩
  have ham : Mem p (halve ⟨A, A⟩ 1) (a / 2) := by
    have := mem_halve (p := p) 1 hAm; simpa using this
  have hcot := mem_divG (mem_cosC (m := m) ham) (mem_sinC (m := m) ham) hct
  have hBm : Mem p ⟨B, B⟩ ((B : ℝ) / 2 ^ p) := ⟨le_rfl, le_rfl⟩
  have h4 : Mem p (ofInt p 4) 4 := by simpa using mem_ofInt p 4
  have h2 : Mem p (ofInt p 2) 2 := by simpa using mem_ofInt p 2
  have hGm := mem_sub (mem_add (mem_fourPiThird p)
    (mem_mul (mem_add h2 hK) (mem_sub (mem_twoPiThird p) hBm))) (mem_mul h4 (mem_mul hK hcot))
  have hGpos := hGm.pos_of_lo_pos (by have := (ile_iff _ _).1 hG; omega)
  -- `cot` is non-increasing on `[a/2, π/2)`, and `cot(a/2) ≥ 0`
  have hsa : 0 < Real.sin (a / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hca : 0 ≤ Real.cos (a / 2) := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hJ : Jcl d γ ≤ Real.cos (a / 2) / Real.sin (a / 2) / π := by
    unfold Jcl
    split_ifs with hle hlt
    · exact absurd (hle.trans_lt ha2) (not_lt.2 hγa)
    · apply div_le_div_of_nonneg_right _ hp.le
      have hsγ : 0 < Real.sin (γ / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      rw [div_le_div_iff₀ hsγ hsa]
      have hc1 : Real.cos (γ / 2) ≤ Real.cos (a / 2) :=
        Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
      have hs1 : Real.sin (a / 2) ≤ Real.sin (γ / 2) :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
      exact mul_le_mul hc1 hs1 hsa.le hca
    · positivity
  have hlin : (2 + Sausage.K d) * (2 * π / 3 - (B : ℝ) / 2 ^ p) ≤
      (2 + Sausage.K d) * (2 * π / 3 - γ) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hKJ : 4 * π * Sausage.K d * Jcl d γ ≤ 4 * Sausage.K d * (Real.cos (a / 2) / Real.sin (a / 2)) := by
    have := mul_le_mul_of_nonneg_left hJ (by positivity : (0 : ℝ) ≤ 4 * π * Sausage.K d)
    rwa [show 4 * π * Sausage.K d * (Real.cos (a / 2) / Real.sin (a / 2) / π) =
      4 * Sausage.K d * (Real.cos (a / 2) / Real.sin (a / 2)) by field_simp] at this
  have e : 4 * π * Fgam d γ = 4 * π / 3 + (2 + Sausage.K d) * (2 * π / 3 - γ) -
      4 * π * Sausage.K d * Jcl d γ := by
    unfold Fgam; field_simp; try ring
  have : 0 < 4 * π * Fgam d γ := by rw [e]; linarith
  exact pos_of_mul_pos_right this (by positivity)

/-- Obtuse panels `[iW, (i+1)W] / 2^p`, `i ∈ [lo, hi)`, as a balanced tree. -/
def checkObtRange (p m : Nat) (K : DI) (W : Int) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | fuel + 1, lo, hi =>
    if hi ≤ lo then true
    else if hi = lo + 1 then checkObt p m K (lo * W) ((lo + 1) * W)
    else checkObtRange p m K W fuel lo ((lo + hi) / 2) &&
      checkObtRange p m K W fuel ((lo + hi) / 2) hi

theorem checkObtRange_sound {p m : Nat} {K : DI} {W : Int} (fuel : Nat) :
    ∀ (lo hi : Nat), checkObtRange p m K W fuel lo hi = true →
      ∀ i, lo ≤ i → i < hi → checkObt p m K (i * W) ((i + 1) * W) = true := by
  induction fuel with
  | zero => intro lo hi h; simp [checkObtRange] at h
  | succ fuel ih =>
    intro lo hi h i h1 h2
    simp only [checkObtRange] at h
    split_ifs at h with hle heq
    · omega
    · have : i = lo := by omega
      subst this
      exact h
    · simp only [Bool.and_eq_true] at h
      by_cases hi' : i < (lo + hi) / 2
      · exact ih lo _ h.1 i h1 hi'
      · exact ih _ hi h.2 i (by omega) h2

/-! ### The covering of `[γ₀, π]` -/

/-- The guards of the acute walk (as `gamma2Guards`, plus the acute end below `π`:
`2 (n₀ + N P) h ≤ π.lo`) and of the obtuse range (`0 < W`, `lo < hi`, the obtuse start at or
below the acute end `lo W ≤ 2 (n₀ + N P) h`, the obtuse end at or past `π`: `π.hi ≤ hi W`). -/
def gamma3Guards (p m : Nat) (K : DI) (h : Int) (n₀ P N : Nat) (W : Int) (lo hi : Nat) : Bool :=
  gamma2Guards p m K h n₀ P N && ile (2 * ((n₀ + N * P : Nat) : Int) * h) (piI p).lo &&
    ile 1 W && (decide (lo < hi)) && ile ((lo : Int) * W) (2 * ((n₀ + N * P : Nat) : Int) * h) &&
    ile (piI p).hi ((hi : Int) * W)

/-- End guard (copy of `Gamma2Gen.lean`'s private lemma): `π.hi ≤ 4 M h` ⟹ `π/2 ≤ 2 M h / 2^p`. -/
private lemma aux_g3_end {p : Nat} {h : Int} {M : Nat} (hend : ile (piI p).hi (4 * (M : Int) * h) = true) :
    π / 2 ≤ 2 * (M : ℝ) * h / 2 ^ p := by
  have h2p := twoPow_cast_pos p
  have h' : ((piI p).hi : ℝ) ≤ ((4 * (M : Int) * h : Int) : ℝ) := Int.cast_le.2 ((ile_iff _ _).1 hend)
  push_cast at h'
  have := (mem_piI p).2
  rw [le_div_iff₀ h2p] at this
  rw [le_div_iff₀ h2p]
  linarith

/-- Box guard (copy): `4 M h ≤ π.lo` ⟹ `M h / 2^p ≤ π/4`. -/
private lemma aux_g3_box {p : Nat} {h : Int} {M : Nat} (hbox : ile (4 * (M : Int) * h) (piI p).lo = true) :
    (M : ℝ) * h / 2 ^ p ≤ π / 4 := by
  have h2p := twoPow_cast_pos p
  have h' : ((4 * (M : Int) * h : Int) : ℝ) ≤ ((piI p).lo : ℝ) := Int.cast_le.2 ((ile_iff _ _).1 hbox)
  push_cast at h'
  have := (mem_piI p).1
  rw [div_le_iff₀ h2p] at this
  rw [div_le_iff₀ h2p]
  linarith

/-- Start guard (copy): `cos(2 n₀ h / 2^p) ≥ 3/4` ⟹ `2 n₀ h / 2^p ≤ γ₀`. -/
private lemma aux_g3_start {p m : Nat} {h : Int} {n₀ : Nat}
    (hg0 : ile (3 * twoPow p) (4 * (cosC p m ⟨2 * n₀ * h, 2 * n₀ * h⟩).lo) = true)
    (hπ : 2 * (n₀ : ℝ) * h / 2 ^ p ≤ π) (h0 : 0 ≤ 2 * (n₀ : ℝ) * h / 2 ^ p) :
    2 * (n₀ : ℝ) * h / 2 ^ p ≤ gamma0 := by
  have h2p := twoPow_cast_pos p
  have hc := mem_cosC (p := p) (m := m) (X := ⟨2 * n₀ * h, 2 * n₀ * h⟩)
    (x := 2 * (n₀ : ℝ) * h / 2 ^ p) (by constructor <;> push_cast <;> exact le_rfl)
  have h34 : (3 : ℝ) / 4 ≤ Real.cos (2 * (n₀ : ℝ) * h / 2 ^ p) := by
    refine le_trans ?_ hc.1
    have h' : ((3 * twoPow p : Int) : ℝ) ≤ ((4 * (cosC p m ⟨2 * n₀ * h, 2 * n₀ * h⟩).lo : Int) : ℝ) :=
      Int.cast_le.2 ((ile_iff _ _).1 hg0)
    push_cast [twoPow_cast] at h'
    rw [le_div_iff₀ h2p]; linarith
  have := Real.arccos_le_arccos h34
  rwa [Real.arccos_cos h0 hπ] at this

/-- Panel finding (copy). -/
private lemma aux_g3_find {p : Nat} {h : Int} (hh : 0 < h) {n₀ P N : Nat} (hP : 0 < P) (hN : 0 < N) {γ : ℝ}
    (hlo : 2 * (n₀ : ℝ) * h / 2 ^ p ≤ γ) (hhi : γ ≤ 2 * ((n₀ : ℝ) + N * P) * h / 2 ^ p) :
    ∃ k : Nat, k < N ∧ 2 * ((n₀ : ℝ) + k * P) * h / 2 ^ p ≤ γ ∧
      γ ≤ 2 * ((n₀ : ℝ) + k * P + P) * h / 2 ^ p := by
  have hW : (0 : Int) < 2 * P * h := by positivity
  have h2p := twoPow_cast_pos p
  obtain ⟨k, hk, hlo', hhi'⟩ := exists_panel (p := p) hW N (x₁ := γ - 2 * (n₀ : ℝ) * h / 2 ^ p)
    (by linarith) (by
      push_cast
      have e : (N : ℝ) * (2 * P * h) / 2 ^ p = 2 * ((n₀ : ℝ) + N * P) * h / 2 ^ p - 2 * (n₀ : ℝ) * h / 2 ^ p := by ring
      rw [e]; linarith) hN
  refine ⟨k, hk, ?_, ?_⟩
  · push_cast at hlo'
    have e : (k : ℝ) * (2 * P * h) / 2 ^ p = 2 * ((n₀ : ℝ) + k * P) * h / 2 ^ p - 2 * (n₀ : ℝ) * h / 2 ^ p := by ring
    linarith
  · push_cast at hhi'
    have e : ((k : ℝ) + 1) * (2 * P * h) / 2 ^ p = 2 * ((n₀ : ℝ) + k * P + P) * h / 2 ^ p - 2 * (n₀ : ℝ) * h / 2 ^ p := by ring
    linarith

/-- **The certificate theorem for `F`**: `0 < F(γ)` on `[γ₀, π]`, `d ≥ 3`. -/
theorem gamma3_cover_sound {p m d : Nat} (hd : 3 ≤ d) {K : DI} (hK : Mem p K (Sausage.K d))
    {h : Int} {n₀ P N : Nat} {W : Int} {lo hi : Nat}
    (hg : gamma3Guards p m K h n₀ P N W lo hi = true)
    (hw : (walk3 p m d K h n₀ P 64 0 (n₀ + (N - 1) * P + 1) 0).2 = true)
    (ho : checkObtRange p m K W 64 lo hi = true) :
    ∀ γ : ℝ, gamma0 ≤ γ → γ ≤ π → 0 < Fgam d γ := by
  intro γ hγ0 hγπ
  have hp := Real.pi_pos
  have h2p := twoPow_cast_pos p
  have hpi := mem_piI p
  unfold gamma3Guards at hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨⟨⟨⟨hg2, hAe⟩, hW⟩, hlh⟩, hOs⟩, hOe⟩ := hg
  have hg2' := hg2
  unfold gamma2Guards at hg2'
  simp only [Bool.and_eq_true] at hg2'
  obtain ⟨⟨⟨⟨⟨⟨hh, hKlo⟩, hP⟩, hN⟩, hg0⟩, hend⟩, hbox⟩ := hg2'
  have hh' : 0 < h := by have := (ile_iff _ _).1 hh; omega
  have hhr : (0 : ℝ) < h := by exact_mod_cast hh'
  have hKlo' : 0 ≤ K.lo := (ile_iff _ _).1 hKlo
  have hP' : 0 < P := by have := (ile_iff _ _).1 hP; omega
  have hN' : 0 < N := by have := (ile_iff _ _).1 hN; omega
  have hW' : 0 < W := by have := (ile_iff _ _).1 hW; omega
  have hWr : (0 : ℝ) < W := by exact_mod_cast hW'
  -- acute end `E_a = 2 (n₀ + N P) h / 2^p`: `≥ π/2` and `≤ π`
  have hEa1 : π / 2 ≤ 2 * ((n₀ : ℝ) + N * P) * h / 2 ^ p := by
    have := aux_g3_end hend; push_cast at this; exact this
  have hEa2 : 2 * ((n₀ : ℝ) + N * P) * h / 2 ^ p ≤ π := by
    have h' : ((2 * ((n₀ + N * P : Nat) : Int) * h : Int) : ℝ) ≤ (((piI p).lo : Int) : ℝ) :=
      Int.cast_le.2 ((ile_iff _ _).1 hAe)
    push_cast at h'
    have := hpi.1
    rw [div_le_iff₀ h2p] at this
    rw [div_le_iff₀ h2p]
    linarith
  -- panel ends of the acute walk are `≤ E_a ≤ π`
  have hendP : ∀ i, n₀ ≤ i → (i - n₀) % P = 0 → i < n₀ + (N - 1) * P + 1 →
      2 * ((i : ℝ) + P) * h / 2 ^ p ≤ π := by
    intro i h1 h2 h3
    refine le_trans ?_ hEa2
    apply div_le_div_of_nonneg_right _ h2p.le
    apply mul_le_mul_of_nonneg_right _ hhr.le
    have : (i : ℝ) + P ≤ (n₀ : ℝ) + N * P := by
      have hk : i + P ≤ n₀ + N * P := by
        have : i ≤ n₀ + (N - 1) * P := by omega
        have : (N - 1) * P + P = N * P := by
          rw [Nat.sub_mul, Nat.one_mul]
          have : P ≤ N * P := Nat.le_mul_of_pos_left P hN'
          omega
        omega
      exact_mod_cast hk
    linarith
  by_cases hγE : γ ≤ 2 * ((n₀ : ℝ) + N * P) * h / 2 ^ p
  · -- acute side: as `gamma2_cover_sound`
    have hboxN := aux_g3_box hbox
    have hbox' := hboxN
    push_cast at hbox'
    have hn0 : (n₀ : ℝ) * h / 2 ^ p ≤ ((n₀ : ℝ) + ((N - 1 : ℕ) : ℝ) * P + 1) * h / 2 ^ p := by
      apply div_le_div_of_nonneg_right _ h2p.le
      apply mul_le_mul_of_nonneg_right _ hhr.le
      have : (0 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) * P := by positivity
      linarith
    have h0n : (0 : ℝ) ≤ 2 * (n₀ : ℝ) * h / 2 ^ p := by positivity
    have hstart := aux_g3_start hg0 (by
      have e : 2 * (n₀ : ℝ) * h / 2 ^ p = 2 * ((n₀ : ℝ) * h / 2 ^ p) := by ring
      rw [e]; linarith) h0n
    obtain ⟨k, hk, hi_lo, hi_hi⟩ := aux_g3_find hh' hP' hN' (hstart.trans hγ0) hγE
    obtain ⟨_, hpan⟩ := walk3_sound hd hK hKlo' hh' n₀ P (n₀ + (N - 1) * P + 1) hendP 64 0
      (n₀ + (N - 1) * P + 1) 0 (Nat.zero_le _) le_rfl hboxN (invT_zero p d h) hw
    have hiN : n₀ + k * P < n₀ + (N - 1) * P + 1 := by
      have hk' : k ≤ N - 1 := by omega
      have : k * P ≤ (N - 1) * P := Nat.mul_le_mul_right P hk'
      omega
    have hok := hpan (n₀ + k * P) (Nat.zero_le _) hiN (Nat.le_add_right _ _)
      (by rw [Nat.add_sub_cancel_left, Nat.mul_mod_left])
    unfold PanelOK3 at hok
    push_cast at hok
    exact hok γ hi_lo hi_hi
  · -- obtuse side
    push_neg at hγE
    have hlo' : (lo : ℝ) * W / 2 ^ p ≤ 2 * ((n₀ : ℝ) + N * P) * h / 2 ^ p := by
      have h' : (((lo : Int) * W : Int) : ℝ) ≤ ((2 * ((n₀ + N * P : Nat) : Int) * h : Int) : ℝ) :=
        Int.cast_le.2 ((ile_iff _ _).1 hOs)
      push_cast at h'
      exact div_le_div_of_nonneg_right h' h2p.le
    have hhi' : π ≤ (hi : ℝ) * W / 2 ^ p := by
      have h' : (((piI p).hi : Int) : ℝ) ≤ (((hi : Int) * W : Int) : ℝ) :=
        Int.cast_le.2 ((ile_iff _ _).1 hOe)
      push_cast at h'
      have := hpi.2
      rw [le_div_iff₀ h2p] at this
      rw [le_div_iff₀ h2p]
      linarith
    obtain ⟨k, hk, hlo, hhi⟩ := exists_panel (p := p) hW' (hi - lo)
      (x₁ := γ - (lo : ℝ) * W / 2 ^ p) (by linarith) (by
        have e : (((hi - lo : ℕ) : ℝ)) * W / 2 ^ p =
            (hi : ℝ) * W / 2 ^ p - (lo : ℝ) * W / 2 ^ p := by
          rw [Nat.cast_sub hlh.le]; ring
        rw [e]; linarith) (by omega)
    have hpan := checkObtRange_sound 64 lo hi ho (lo + k) (Nat.le_add_right _ _) (by omega)
    refine checkObt_sound hd hK hpan γ ?_ ?_ hγπ
    · push_cast
      have e : ((lo : ℝ) + k) * W / 2 ^ p = (lo : ℝ) * W / 2 ^ p + (k : ℝ) * W / 2 ^ p := by ring
      rw [e]; linarith
    · push_cast
      have e : ((lo : ℝ) + k + 1) * W / 2 ^ p =
          (lo : ℝ) * W / 2 ^ p + ((k : ℝ) + 1) * W / 2 ^ p := by ring
      rw [e]; linarith

/-! ### From `F > 0` to `Γ₃ > 0` -/

/-- **`Γ₃ > 0` from the certificate** (the form used): if `0 < F` on `[γ₀, π]`, every 3-point code
of unit vectors at pairwise separation `≥ γ₀` has `0 < 𝔐(E, 2)` (`d ≥ 3`). -/
theorem triple_rung_of_F {d : ℕ} (hd : 3 ≤ d) (hF : ∀ γ : ℝ, gamma0 ≤ γ → γ ≤ π → 0 < Fgam d γ)
    (Ecode : Finset (E d)) (hcard : Ecode.card = 3) (hE : ∀ η ∈ Ecode, ‖η‖ = 1)
    (hsep : Separated Ecode gamma0) : 0 < Mnear d Ecode 2 := by
  obtain ⟨η₁, η₂, η₃, h₁₂, h₁₃, h₂₃, rfl⟩ := Finset.card_eq_three.1 hcard
  have m₁ : η₁ ∈ ({η₁, η₂, η₃} : Finset (E d)) := by simp
  have m₂ : η₂ ∈ ({η₁, η₂, η₃} : Finset (E d)) := by simp
  have m₃ : η₃ ∈ ({η₁, η₂, η₃} : Finset (E d)) := by simp
  have hF12 := hF _ (hsep η₁ m₁ η₂ m₂ h₁₂) (angle_le_pi _ _)
  have hF13 := hF _ (hsep η₁ m₁ η₃ m₃ h₁₃) (angle_le_pi _ _)
  have hF23 := hF _ (hsep η₂ m₂ η₃ m₃ h₂₃) (angle_le_pi _ _)
  have := Mnear_triple_ge hd (hE η₁ m₁) (hE η₂ m₂) (hE η₃ m₃) h₁₂ h₁₃ h₂₃
  linarith

end Sausage.Cert1D
