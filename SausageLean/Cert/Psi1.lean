module

public import SausageLean.Cert.Trig
public import SausageLean.Cert.Psi1ClosedForm
public import SausageLean.Cert.Psi1Tail

@[expose] public section

/-!
# The kernel certificate for `Ψ₁ > 0` at `d = 5`

`Psi1 5 x₁ = Psi1cf x₁` on `[0, π/2)` (`Psi1_eq_cf`). The checker evaluates `Psi1cf` in dyadic
interval arithmetic at the right end `b` of each panel `[a, b]` (`psi1cfDI`), subtracts the
continuum loss `(b − a)(2 − K)` (`Psi1_ge_right`), and asks the kernel whether the lower end is
positive (`checkPanel`). A list of consecutive panels covering `[0, x_T]` with `x_T ≥ π/2 − 1/30`
(`checkAll`, `checkCover`) plus the tail lemma `Psi1_tail_pos` gives `0 < Psi1 5 x₁` on all of
`[0, π/2)`, and `Psi1_half_pi` closes `[0, π/2]` for the non-strict form.

Every evaluator returns `DI × Bool`: the interval and the conjunction of the guards its
soundness lemma needs (positive divisors; the branch of `Psi1cf` decided with the `π`
enclosure). The `Mem` lemmas take the guard as a hypothesis and nothing else about the numbers.
Scale `p` and the trig parameters are arguments; the certificate instantiates them.
-/

open Real

namespace Sausage.Cert

namespace DI

/-! ### Guarded operations -/

/-- Positive-divisor guard: `ile 1 J.lo` is `0 < J.lo` (`ile_iff`). -/
def divG (p : Nat) (I J : DI) : DI × Bool := (divPos p I J, ile 1 J.lo)

theorem mem_divG {p : Nat} {I J : DI} {x y : ℝ} (hx : Mem p I x) (hy : Mem p J y)
    (hg : (divG p I J).2 = true) : Mem p (divG p I J).1 (x / y) := by
  have h : 0 < J.lo := (ile_iff 1 J.lo).1 hg
  exact mem_divPos h hx hy

/-- Trig on `[0, π/2]` (sin) and `[0, π]` (cos): one halving suffices for sin
(`x/2 ≤ π/4 < 1`), two for cos (`x/4 ≤ π/4`); `m` term pairs. -/
def sinC (p m : Nat) (X : DI) : DI := sinMono p X 1 m
def cosC (p m : Nat) (X : DI) : DI := cosAnti p X 2 m

theorem mem_sinC {p m : Nat} {X : DI} {x : ℝ} (hX : Mem p X x) : Mem p (sinC p m X) (sin x) :=
  mem_sinMono hX 1 m

theorem mem_cosC {p m : Nat} {X : DI} {x : ℝ} (hX : Mem p X x) : Mem p (cosC p m X) (cos x) :=
  mem_cosAnti hX 2 m

/-! ### The three antiderivatives in interval arithmetic -/

/-- `J1 a b = (−cos b + cos³ b / 3) − (−cos a + cos³ a / 3)`. -/
def J1DI (p m : Nat) (A B : DI) : DI :=
  let ca := cosC p m A
  let cb := cosC p m B
  sub (add (neg cb) (divNat (pow p cb 3) 3)) (add (neg ca) (divNat (pow p ca 3) 3))

theorem mem_J1DI {p m : Nat} {A B : DI} {a b : ℝ} (hA : Mem p A a) (hB : Mem p B b) :
    Mem p (J1DI p m A B) (J1 a b) := by
  unfold J1DI J1
  have hca := mem_cosC (m := m) hA
  have hcb := mem_cosC (m := m) hB
  exact mem_sub (mem_add (mem_neg hcb) (mem_divNat (by norm_num) (mem_pow hcb 3)))
    (mem_add (mem_neg hca) (mem_divNat (by norm_num) (mem_pow hca 3)))

/-- `J2 a b = cos a / sin a − cos b / sin b`, guarded on both `sin` enclosures. -/
def J2DI (p m : Nat) (A B : DI) : DI × Bool :=
  let qa := divG p (cosC p m A) (sinC p m A)
  let qb := divG p (cosC p m B) (sinC p m B)
  (sub qa.1 qb.1, qa.2 && qb.2)

theorem mem_J2DI {p m : Nat} {A B : DI} {a b : ℝ} (hA : Mem p A a) (hB : Mem p B b)
    (hg : (J2DI p m A B).2 = true) : Mem p (J2DI p m A B).1 (J2 a b) := by
  unfold J2DI at hg ⊢
  simp only [Bool.and_eq_true] at hg
  unfold J2
  exact mem_sub (mem_divG (mem_cosC hA) (mem_sinC hA) hg.1)
    (mem_divG (mem_cosC hB) (mem_sinC hB) hg.2)

/-- `J3 a b δ = ((sin b / sin(b+δ))⁴ − (sin a / sin(a+δ))⁴) / (4 sin δ)`, guarded on the three
divisions. -/
def J3DI (p m : Nat) (A B D : DI) : DI × Bool :=
  let wb := divG p (sinC p m B) (sinC p m (add B D))
  let wa := divG p (sinC p m A) (sinC p m (add A D))
  let q := divG p (sub (pow p wb.1 4) (pow p wa.1 4)) (mul p (ofInt p 4) (sinC p m D))
  (q.1, wb.2 && wa.2 && q.2)

theorem mem_J3DI {p m : Nat} {A B D : DI} {a b δ : ℝ} (hA : Mem p A a) (hB : Mem p B b)
    (hD : Mem p D δ) (hg : (J3DI p m A B D).2 = true) : Mem p (J3DI p m A B D).1 (J3 a b δ) := by
  unfold J3DI at hg ⊢
  simp only [Bool.and_eq_true] at hg
  unfold J3
  have hwb := mem_divG (mem_sinC hB) (mem_sinC (mem_add hB hD)) hg.1.1
  have hwa := mem_divG (mem_sinC hA) (mem_sinC (mem_add hA hD)) hg.1.2
  have h4 : Mem p (ofInt p 4) 4 := by simpa using mem_ofInt p 4
  exact mem_divG (mem_sub (mem_pow hwb 4) (mem_pow hwa 4)) (mem_mul h4 (mem_sinC hD)) hg.2

/-! ### `Psi1cf` at a dyadic point -/

/-- The constants at scale `p`: `K = 16/15`, `√2`, `π/4`, `π/2`. -/
def kDI (p : Nat) : DI := ofRat p 16 15
def sqrt2DI (p : Nat) : DI := sqrtNN p (ofInt p 2)
def pi4DI (p : Nat) : DI := halve (piI p) 2
def pi2DI (p : Nat) : DI := halve (piI p) 1

theorem mem_kDI (p : Nat) : Mem p (kDI p) (16 / 15) := by
  have := mem_ofRat p 16 (den := 15) (by norm_num)
  simpa [kDI] using this

theorem mem_sqrt2DI (p : Nat) : Mem p (sqrt2DI p) (√2) := by
  have := mem_sqrtNN (p := p) (mem_ofInt p 2)
  simpa [sqrt2DI] using this

theorem mem_pi4DI (p : Nat) : Mem p (pi4DI p) (π / 4) := by
  have := mem_halve (p := p) 2 (mem_piI p)
  rw [show (π / 4) = π / 2 ^ 2 by norm_num]
  simpa [pi4DI] using this

theorem mem_pi2DI (p : Nat) : Mem p (pi2DI p) (π / 2) := by
  have := mem_halve (p := p) 1 (mem_piI p)
  simpa [pi2DI] using this

/-- `Psi1cf` at the dyadic point `b = B / 2^p`, with its guards. The branch is decided against
the `π` enclosure: `4B ≤ π.lo` ⇒ `b ≤ π/4`; `π.hi < 4B` ⇒ `π/4 < b`; otherwise the guard
fails. -/
def psi1cfDI (p m : Nat) (B : Int) : DI × Bool :=
  let K := kDI p
  let s2 := sqrt2DI p
  let pi4 := pi4DI p
  let pi2 := pi2DI p
  let Bd : DI := ⟨B, B⟩
  let zero : DI := ⟨0, 0⟩
  let two := ofInt p 2
  let four := ofInt p 4
  let δ := sub pi2 Bd
  if ile (4 * B) (piI p).lo then
    -- `x₁ ≤ π/4`
    let j3 := J3DI p m zero Bd δ
    let j2 := J2DI p m pi4 pi2
    let v := sub (add (add (mul p K (sub (mul p (mul p four s2) (J1DI p m zero Bd)) j3.1))
      (mul p (sub (mul p (mul p four s2) K) two) (J1DI p m Bd pi4)))
      (mul p K j2.1)) (mul p two (J1DI p m pi4 pi2))
    (v, j3.2 && j2.2)
  else if ile ((piI p).hi + 1) (4 * B) then
    -- `π/4 < x₁`
    let ah := sub Bd pi4
    let j2a := J2DI p m pi4 Bd
    let j3 := J3DI p m ah Bd δ
    let j2b := J2DI p m Bd pi2
    let v := sub (add (mul p K (sub (add (mul p (mul p four s2) (J1DI p m ah pi4)) j2a.1) j3.1))
      (mul p K j2b.1)) (mul p two (J1DI p m Bd pi2))
    (v, j2a.2 && j3.2 && j2b.2)
  else (zero, false)

theorem mem_psi1cfDI {p m : Nat} {B : Int} (hg : (psi1cfDI p m B).2 = true) :
    Mem p (psi1cfDI p m B).1 (Psi1cf ((B : ℝ) / 2 ^ p)) := by
  have hK := mem_kDI p
  have hs2 := mem_sqrt2DI p
  have hpi4 := mem_pi4DI p
  have hpi2 := mem_pi2DI p
  have hpi := mem_piI p
  have hB : Mem p ⟨B, B⟩ ((B : ℝ) / 2 ^ p) := ⟨le_rfl, le_rfl⟩
  have h0 : Mem p ⟨0, 0⟩ (0 : ℝ) := by
    unfold Mem; simp
  have h2 : Mem p (ofInt p 2) 2 := by simpa using mem_ofInt p 2
  have h4 : Mem p (ofInt p 4) 4 := by simpa using mem_ofInt p 4
  have hδ : Mem p (sub (pi2DI p) ⟨B, B⟩) (π / 2 - (B : ℝ) / 2 ^ p) := mem_sub hpi2 hB
  have h2p := twoPow_cast_pos p
  unfold psi1cfDI at hg ⊢
  split_ifs at hg ⊢ with hlo hhi
  · -- branch 1: `4B ≤ π.lo`, so `b ≤ π/4`
    have hb4 : (B : ℝ) / 2 ^ p ≤ π / 4 := by
      have h := (ile_iff _ _).1 hlo
      have : ((4 * B : Int) : ℝ) / 2 ^ p ≤ ((piI p).lo : ℝ) / 2 ^ p :=
        div_le_div_of_nonneg_right (by exact_mod_cast h) h2p.le
      push_cast at this
      rw [mul_div_assoc] at this
      linarith [hpi.1]
    simp only [Bool.and_eq_true] at hg
    unfold Psi1cf
    rw [if_pos hb4]
    simp only
    exact mem_sub (mem_add (mem_add (mem_mul hK (mem_sub (mem_mul (mem_mul h4 hs2)
      (mem_J1DI h0 hB)) (mem_J3DI h0 hB hδ hg.1)))
      (mem_mul (mem_sub (mem_mul (mem_mul h4 hs2) hK) h2) (mem_J1DI hB hpi4)))
      (mem_mul hK (mem_J2DI hpi4 hpi2 hg.2))) (mem_mul h2 (mem_J1DI hpi4 hpi2))
  · -- branch 2: `π.hi + 1 ≤ 4B`, so `π/4 < b`
    have hb4 : ¬ ((B : ℝ) / 2 ^ p ≤ π / 4) := by
      have h := (ile_iff _ _).1 hhi
      have h' : (piI p).hi < 4 * B := by omega
      have : ((piI p).hi : ℝ) / 2 ^ p < ((4 * B : Int) : ℝ) / 2 ^ p :=
        div_lt_div_of_pos_right (by exact_mod_cast h') h2p
      push_cast at this
      rw [mul_div_assoc] at this
      linarith [hpi.2]
    simp only [Bool.and_eq_true] at hg
    unfold Psi1cf
    rw [if_neg hb4]
    simp only
    have hah : Mem p (sub ⟨B, B⟩ (pi4DI p)) ((B : ℝ) / 2 ^ p - π / 4) := mem_sub hB hpi4
    exact mem_sub (mem_add (mem_mul hK (mem_sub (mem_add (mem_mul (mem_mul h4 hs2)
      (mem_J1DI hah hpi4)) (mem_J2DI hpi4 hB hg.1.1)) (mem_J3DI hah hB hδ hg.1.2)))
      (mem_mul hK (mem_J2DI hB hpi2 hg.2))) (mem_mul h2 (mem_J1DI hB hpi2))

/-! ### One panel -/

/-- The panel `[A, B] / 2^p`: guards `0 ≤ A ≤ B`, `2B < π.lo` (so `b < π/2`), the evaluator's
guard, and the verdict `0 < (Psi1cf b − (b − a)(2 − K)).lo`. -/
def checkPanel (p m : Nat) (A B : Int) : Bool :=
  let e := psi1cfDI p m B
  let loss := mul p ⟨B - A, B - A⟩ (sub (ofInt p 2) (kDI p))
  let lb := sub e.1 loss
  ile 0 A && ile A B && ile (2 * B + 1) (piI p).lo && e.2 && ile 1 lb.lo

/-- **Soundness of one panel**: if the kernel accepts `checkPanel p m A B`, then
`0 < Psi1 5 x₁` for every `x₁ ∈ [A/2^p, B/2^p]`. -/
theorem checkPanel_sound {p m : Nat} {A B : Int} (h : checkPanel p m A B = true) :
    ∀ x₁ : ℝ, (A : ℝ) / 2 ^ p ≤ x₁ → x₁ ≤ (B : ℝ) / 2 ^ p → 0 < Psi1 5 x₁ := by
  intro x₁ hax hxb
  unfold checkPanel at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hA0, hAB⟩, hBπ⟩, hg⟩, hlb⟩ := h
  have h2p := twoPow_cast_pos p
  have hpi := mem_piI p
  have hA0' : (0 : ℝ) ≤ (A : ℝ) / 2 ^ p :=
    div_nonneg (by exact_mod_cast (ile_iff _ _).1 hA0) h2p.le
  have hAB' : (A : ℝ) / 2 ^ p ≤ (B : ℝ) / 2 ^ p :=
    div_le_div_of_nonneg_right (by exact_mod_cast (ile_iff _ _).1 hAB) h2p.le
  have hb : (B : ℝ) / 2 ^ p < π / 2 := by
    have h := (ile_iff _ _).1 hBπ
    have h' : 2 * B < (piI p).lo := by omega
    have : ((2 * B : Int) : ℝ) / 2 ^ p < ((piI p).lo : ℝ) / 2 ^ p :=
      div_lt_div_of_pos_right (by exact_mod_cast h') h2p
    push_cast at this
    rw [mul_div_assoc] at this
    linarith [hpi.1]
  -- the certificate value at `b`
  have hcf := mem_psi1cfDI (m := m) hg
  have hB : Mem p ⟨B, B⟩ ((B : ℝ) / 2 ^ p) := ⟨le_rfl, le_rfl⟩
  have hA : Mem p ⟨A, A⟩ ((A : ℝ) / 2 ^ p) := ⟨le_rfl, le_rfl⟩
  have hBA : Mem p ⟨B - A, B - A⟩ ((B : ℝ) / 2 ^ p - (A : ℝ) / 2 ^ p) := by
    have := mem_sub hB hA
    unfold sub at this
    simpa [isub_eq] using this
  have h2 : Mem p (ofInt p 2) 2 := by simpa using mem_ofInt p 2
  have hloss := mem_mul hBA (mem_sub h2 (mem_kDI p))
  have hlbm := mem_sub hcf hloss
  have hlbpos : 0 < Psi1cf ((B : ℝ) / 2 ^ p) -
      ((B : ℝ) / 2 ^ p - (A : ℝ) / 2 ^ p) * (2 - 16 / 15) :=
    hlbm.pos_of_lo_pos (by have := (ile_iff _ _).1 hlb; omega)
  -- continuum from the right end
  have hcont := Psi1_ge_right hA0' hax hxb hb.le
  rw [Psi1_eq_cf (hA0'.trans hAB') hb, K_five] at hcont
  linarith

/-! ### A list of consecutive panels, and the covering -/

/-- Panels `[iW, (i+1)W] / 2^p` for `i ∈ [lo, hi)`, checked as a balanced tree with explicit
fuel (structural recursion: the kernel does not evaluate well-founded recursion). Depth `fuel`
covers `2^fuel` panels; out of fuel is a failure. -/
def checkRange (p m : Nat) (W : Int) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | fuel + 1, lo, hi =>
    if hi ≤ lo then true
    else if hi = lo + 1 then checkPanel p m (lo * W) ((lo + 1) * W)
    else checkRange p m W fuel lo ((lo + hi) / 2) && checkRange p m W fuel ((lo + hi) / 2) hi

theorem checkRange_sound {p m : Nat} {W : Int} (fuel : Nat) :
    ∀ (lo hi : Nat), checkRange p m W fuel lo hi = true →
      ∀ i, lo ≤ i → i < hi → checkPanel p m (i * W) ((i + 1) * W) = true := by
  induction fuel with
  | zero => intro lo hi h; simp [checkRange] at h
  | succ fuel ih =>
    intro lo hi h i h1 h2
    simp only [checkRange] at h
    split_ifs at h with hle heq
    · omega
    · have : i = lo := by omega
      subst this
      exact h
    · simp only [Bool.and_eq_true] at h
      by_cases hi' : i < (lo + hi) / 2
      · exact ih lo _ h.1 i h1 hi'
      · exact ih _ hi h.2 i (by omega) h2

/-- Every `x₁ ∈ [0, N W / 2^p]` lies in some panel `[iW, (i+1)W] / 2^p`, `i < N`. -/
theorem exists_panel {p : Nat} {W : Int} (hW : 0 < W) (N : Nat) {x₁ : ℝ} (h0 : 0 ≤ x₁)
    (h1 : x₁ ≤ (N : ℝ) * (W : ℝ) / 2 ^ p) (hN : 0 < N) :
    ∃ i : Nat, i < N ∧ (i : ℝ) * W / 2 ^ p ≤ x₁ ∧ x₁ ≤ ((i : ℝ) + 1) * W / 2 ^ p := by
  have h2p := twoPow_cast_pos p
  have hWr : (0 : ℝ) < W := by exact_mod_cast hW
  set y : ℝ := x₁ * 2 ^ p / W with hy
  have hy0 : 0 ≤ y := by positivity
  have hyx : y * W = x₁ * 2 ^ p := by rw [hy]; field_simp
  have hyN : y ≤ N := by
    rw [le_div_iff₀ h2p] at h1
    nlinarith
  have hfl : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le hy0
  have hfl' : y < (⌊y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one y
  refine ⟨min ⌊y⌋₊ (N - 1), by omega, ?_, ?_⟩
  · rw [div_le_iff₀ h2p]
    have hmin : ((min ⌊y⌋₊ (N - 1) : ℕ) : ℝ) ≤ y :=
      le_trans (by exact_mod_cast min_le_left _ _) hfl
    nlinarith
  · rw [le_div_iff₀ h2p]
    by_cases hc : ⌊y⌋₊ ≤ N - 1
    · rw [min_eq_left hc]
      nlinarith
    · rw [min_eq_right (by omega)]
      have hN1 : ((N - 1 : ℕ) : ℝ) + 1 = N := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [hN1]
      nlinarith

/-- The covering guards: `0 < W`, `0 < N`, and `π/2 − 1/30 ≤ N W / 2^p` (so the tail lemma
takes over past the last panel). -/
def coverGuards (p : Nat) (W : Int) (N : Nat) : Bool :=
  let T := sub (pi2DI p) (ofRat p 1 30)
  ile 1 W && ile 1 N && ile T.hi ((N : Int) * W)

/-- **The certificate theorem, panel-fact form**: the guards plus `checkPanel` accepted on every
panel `i < N` give `0 < Psi1 5 x₁` on `[0, π/2)`. The per-panel facts may come from several
separate `decide +kernel` declarations (memory is retained per declaration). -/
theorem cover_sound {p m : Nat} {W : Int} {N : Nat} (hg : coverGuards p W N = true)
    (hpan : ∀ i, i < N → checkPanel p m (i * W) ((i + 1) * W) = true) :
    ∀ x₁ : ℝ, 0 ≤ x₁ → x₁ < π / 2 → 0 < Psi1 5 x₁ := by
  intro x₁ h0 h1
  unfold coverGuards at hg
  simp only [Bool.and_eq_true] at hg
  obtain ⟨⟨hW, hN⟩, hT⟩ := hg
  have hW' : 0 < W := by have := (ile_iff _ _).1 hW; omega
  have hN' : 0 < N := by have := (ile_iff _ _).1 hN; omega
  have h2p := twoPow_cast_pos p
  have hTm : Mem p (sub (pi2DI p) (ofRat p 1 30)) (π / 2 - 1 / 30) :=
    mem_sub (mem_pi2DI p) (by
      have := mem_ofRat p 1 (den := 30) (by norm_num)
      simpa using this)
  have hcov : π / 2 - 1 / 30 ≤ (N : ℝ) * (W : ℝ) / 2 ^ p := by
    refine hTm.2.trans ?_
    have := div_le_div_of_nonneg_right (c := (2 : ℝ) ^ p)
      (by exact_mod_cast (ile_iff _ _).1 hT : (((sub (pi2DI p) (ofRat p 1 30)).hi : Int) : ℝ) ≤
        (((N : Int) * W : Int) : ℝ)) h2p.le
    push_cast at this
    exact this
  by_cases hx : x₁ ≤ (N : ℝ) * (W : ℝ) / 2 ^ p
  · obtain ⟨i, hi, hlo, hhi⟩ := exists_panel hW' N h0 hx hN'
    exact checkPanel_sound (hpan i hi) x₁ (by push_cast; exact hlo) (by push_cast; exact hhi)
  · exact Psi1_tail_pos (by linarith) h1

/-- The one-declaration form: guards and all `N` panels in one `Bool`. -/
def checkCover (p m : Nat) (W : Int) (N : Nat) : Bool :=
  coverGuards p W N && checkRange p m W 64 0 N

theorem checkCover_sound {p m : Nat} {W : Int} {N : Nat} (h : checkCover p m W N = true) :
    ∀ x₁ : ℝ, 0 ≤ x₁ → x₁ < π / 2 → 0 < Psi1 5 x₁ := by
  unfold checkCover at h
  simp only [Bool.and_eq_true] at h
  exact cover_sound h.1 (fun i hi => checkRange_sound 64 0 N h.2 i (by omega) hi)

end DI

end Sausage.Cert
