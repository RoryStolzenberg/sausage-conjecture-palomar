module

public import SausageLean.Cert.Psi1
public import SausageLean.Cert1D.Psi1GenClosedForm
public import SausageLean.Cert1D.Psi1GenTail

@[expose] public section

/-!
# The kernel certificate for `Ψ₁ > 0` at general `d`

The `d`-parametric evaluator and checker;
`Cert/Psi1.lean` (`d = 5`) is the template and supplies the guarded operations
(`divG`, `sinC`, `cosC`, `J2DI`), the constants (`sqrt2DI`, `pi4DI`, `pi2DI`), the covering
guards and `exists_panel`, all of which are reused verbatim.

`Psi1 d x₁ = Psi1cfG d x₁` on `[0, π/2)` (`Psi1_eq_cfG`, `d ≥ 2`). The checker evaluates
`Psi1cfG d` in dyadic interval arithmetic at the right end `b` of each panel `[a, b]`
(`psi1cfGDI`, with `K d` supplied as an interval `K`), subtracts the continuum loss
`(b − a)(2 − K d)` (`Psi1_ge_right_gen`), and asks the kernel whether the lower end is positive
(`checkPanelG`). A list of consecutive panels covering `[0, x_T]`, `x_T ≥ π/2 − 1/30`
(`coverGuards`), plus the tail lemma `Psi1_tail_pos_gen` (`d ≥ 4`, `K d ≥ 9/10`,
`K d √2^d ≥ 2`) gives `0 < Psi1 d x₁` on `[0, π/2)` (`cover_sound_gen`); `Psi1_half_pi` closes
`[0, π/2]` for the non-strict form. The per-`d` instances (`d = 5, 6, 7`) belong to the full
formalization.
-/

open Real Sausage.Cert Sausage.Cert.DI

namespace Sausage.Cert1D

/-! ### `Jsin` and `J3n` in interval arithmetic -/

/-- `Jsin n a b` from enclosures of `a`, `b`, `sin a`, `cos a`, `sin b`, `cos b`, by the same
recursion as `Jsin`. -/
def JsinDI (p : Nat) (A B SA CA SB CB : DI) : Nat → DI
  | 0 => sub B A
  | 1 => sub CA CB
  | n + 2 =>
    add (divNat (sub (mul p (pow p SA (n + 1)) CA) (mul p (pow p SB (n + 1)) CB)) (n + 2))
      (mul p (ofRat p (n + 1) (n + 2)) (JsinDI p A B SA CA SB CB n))

theorem mem_JsinDI {p : Nat} {A B SA CA SB CB : DI} {a b : ℝ} (hA : Mem p A a) (hB : Mem p B b)
    (hSA : Mem p SA (sin a)) (hCA : Mem p CA (cos a)) (hSB : Mem p SB (sin b))
    (hCB : Mem p CB (cos b)) (n : Nat) : Mem p (JsinDI p A B SA CA SB CB n) (Jsin n a b) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simpa [JsinDI, Jsin] using mem_sub hB hA
    | 1, _ => simpa [JsinDI, Jsin] using mem_sub hCA hCB
    | k + 2, ih =>
      have h1 := mem_divNat (p := p) (n := k + 2) (by omega)
        (mem_sub (mem_mul (mem_pow hSA (k + 1)) hCA) (mem_mul (mem_pow hSB (k + 1)) hCB))
      have h2 := mem_ofRat p (k + 1 : Int) (den := k + 2) (by omega)
      have h := mem_add h1 (mem_mul h2 (ih k (by omega)))
      simp only [JsinDI, Jsin]
      convert h using 2 <;> push_cast <;> ring

/-- `Jsin n` at two interval points, with `sin`/`cos` evaluated by `sinC`/`cosC`. -/
def JsinPt (p m : Nat) (X Y : DI) (n : Nat) : DI :=
  JsinDI p X Y (sinC p m X) (cosC p m X) (sinC p m Y) (cosC p m Y) n

theorem mem_JsinPt {p m : Nat} {X Y : DI} {x y : ℝ} (hX : Mem p X x) (hY : Mem p Y y) (n : Nat) :
    Mem p (JsinPt p m X Y n) (Jsin n x y) :=
  mem_JsinDI hX hY (mem_sinC hX) (mem_cosC hX) (mem_sinC hY) (mem_cosC hY) n

/-- `J3n n a b δ = ((sin b / sin(b+δ))^{n−1} − (sin a / sin(a+δ))^{n−1}) / ((n−1) sin δ)`, guarded
on the three divisions. -/
def J3nDI (p m n : Nat) (A B D : DI) : DI × Bool :=
  let wb := divG p (sinC p m B) (sinC p m (add B D))
  let wa := divG p (sinC p m A) (sinC p m (add A D))
  let q := divG p (sub (pow p wb.1 (n - 1)) (pow p wa.1 (n - 1)))
    (mul p (ofInt p ((n : Int) - 1)) (sinC p m D))
  (q.1, wb.2 && wa.2 && q.2)

theorem mem_J3nDI {p m n : Nat} {A B D : DI} {a b δ : ℝ} (hA : Mem p A a) (hB : Mem p B b)
    (hD : Mem p D δ) (hg : (J3nDI p m n A B D).2 = true) :
    Mem p (J3nDI p m n A B D).1 (J3n n a b δ) := by
  unfold J3nDI at hg ⊢
  simp only [Bool.and_eq_true] at hg
  unfold J3n
  have hwb := mem_divG (mem_sinC hB) (mem_sinC (mem_add hB hD)) hg.1.1
  have hwa := mem_divG (mem_sinC hA) (mem_sinC (mem_add hA hD)) hg.1.2
  have hn : Mem p (ofInt p ((n : Int) - 1)) ((n : ℝ) - 1) := by
    have := mem_ofInt p ((n : Int) - 1)
    push_cast at this
    exact this
  exact mem_divG (mem_sub (mem_pow hwb (n - 1)) (mem_pow hwa (n - 1))) (mem_mul hn (mem_sinC hD))
    hg.2

/-! ### `Psi1cfG d` at a dyadic point -/

/-- `Psi1cfG d` at the dyadic point `b = B / 2^p`, with `K d` supplied as the interval `K`, and
the guards. The branch is decided against the `π` enclosure exactly as `psi1cfDI`. -/
def psi1cfGDI (p m d : Nat) (K : DI) (B : Int) : DI × Bool :=
  let s2d := pow p (sqrt2DI p) d
  let pi4 := pi4DI p
  let pi2 := pi2DI p
  let Bd : DI := ⟨B, B⟩
  let zero : DI := ⟨0, 0⟩
  let two := ofInt p 2
  let δ := sub pi2 Bd
  if ile (4 * B) (piI p).lo then
    -- `x₁ ≤ π/4`
    let j3 := J3nDI p m d zero Bd δ
    let j2 := J2DI p m pi4 pi2
    let v := sub (add (add (mul p K (sub (mul p s2d (JsinPt p m zero Bd (d - 2))) j3.1))
      (mul p (sub (mul p K s2d) two) (JsinPt p m Bd pi4 (d - 2))))
      (mul p K j2.1)) (mul p two (JsinPt p m pi4 pi2 (d - 2)))
    (v, j3.2 && j2.2)
  else if ile ((piI p).hi + 1) (4 * B) then
    -- `π/4 < x₁`
    let ah := sub Bd pi4
    let j2a := J2DI p m pi4 Bd
    let j3 := J3nDI p m d ah Bd δ
    let j2b := J2DI p m Bd pi2
    let v := sub (add (mul p K (sub (add (mul p s2d (JsinPt p m ah pi4 (d - 2))) j2a.1) j3.1))
      (mul p K j2b.1)) (mul p two (JsinPt p m Bd pi2 (d - 2)))
    (v, j2a.2 && j3.2 && j2b.2)
  else (zero, false)

theorem mem_psi1cfGDI {p m d : Nat} {K : DI} (hK : Mem p K (Sausage.K d)) {B : Int}
    (hg : (psi1cfGDI p m d K B).2 = true) :
    Mem p (psi1cfGDI p m d K B).1 (Psi1cfG d ((B : ℝ) / 2 ^ p)) := by
  have hs2d : Mem p (pow p (sqrt2DI p) d) (√2 ^ d) := mem_pow (mem_sqrt2DI p) d
  have hpi4 := mem_pi4DI p
  have hpi2 := mem_pi2DI p
  have hpi := mem_piI p
  have hB : Mem p ⟨B, B⟩ ((B : ℝ) / 2 ^ p) := ⟨le_rfl, le_rfl⟩
  have h0 : Mem p ⟨0, 0⟩ (0 : ℝ) := by
    unfold Mem; simp
  have h2 : Mem p (ofInt p 2) 2 := by simpa using mem_ofInt p 2
  have hδ : Mem p (sub (pi2DI p) ⟨B, B⟩) (π / 2 - (B : ℝ) / 2 ^ p) := mem_sub hpi2 hB
  have h2p := twoPow_cast_pos p
  unfold psi1cfGDI at hg ⊢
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
    unfold Psi1cfG
    rw [if_pos hb4]
    simp only
    exact mem_sub (mem_add (mem_add (mem_mul hK (mem_sub (mem_mul hs2d
      (mem_JsinPt h0 hB _)) (mem_J3nDI h0 hB hδ hg.1)))
      (mem_mul (mem_sub (mem_mul hK hs2d) h2) (mem_JsinPt hB hpi4 _)))
      (mem_mul hK (mem_J2DI hpi4 hpi2 hg.2))) (mem_mul h2 (mem_JsinPt hpi4 hpi2 _))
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
    unfold Psi1cfG
    rw [if_neg hb4]
    simp only
    have hah : Mem p (sub ⟨B, B⟩ (pi4DI p)) ((B : ℝ) / 2 ^ p - π / 4) := mem_sub hB hpi4
    exact mem_sub (mem_add (mem_mul hK (mem_sub (mem_add (mem_mul hs2d
      (mem_JsinPt hah hpi4 _)) (mem_J2DI hpi4 hB hg.1.1)) (mem_J3nDI hah hB hδ hg.1.2)))
      (mem_mul hK (mem_J2DI hB hpi2 hg.2))) (mem_mul h2 (mem_JsinPt hB hpi2 _))

/-! ### One panel -/

/-- The panel `[A, B] / 2^p`: guards `0 ≤ A ≤ B`, `2B < π.lo` (so `b < π/2`), the evaluator's
guard, and the verdict `0 < (Psi1cfG d b − (b − a)(2 − K)).lo`. -/
def checkPanelG (p m d : Nat) (K : DI) (A B : Int) : Bool :=
  let e := psi1cfGDI p m d K B
  let loss := mul p ⟨B - A, B - A⟩ (sub (ofInt p 2) K)
  let lb := sub e.1 loss
  ile 0 A && ile A B && ile (2 * B + 1) (piI p).lo && e.2 && ile 1 lb.lo

/-- **Soundness of one panel**: if the kernel accepts `checkPanelG p m d K A B` with
`K ∋ K d`, `d ≥ 2`, then `0 < Psi1 d x₁` for every `x₁ ∈ [A/2^p, B/2^p]`. -/
theorem checkPanelG_sound {p m d : Nat} (hd : 2 ≤ d) {K : DI} (hK : Mem p K (Sausage.K d))
    {A B : Int} (h : checkPanelG p m d K A B = true) :
    ∀ x₁ : ℝ, (A : ℝ) / 2 ^ p ≤ x₁ → x₁ ≤ (B : ℝ) / 2 ^ p → 0 < Sausage.Psi1 d x₁ := by
  intro x₁ hax hxb
  unfold checkPanelG at h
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
  have hcf := mem_psi1cfGDI (m := m) hK hg
  have hB : Mem p ⟨B, B⟩ ((B : ℝ) / 2 ^ p) := ⟨le_rfl, le_rfl⟩
  have hA : Mem p ⟨A, A⟩ ((A : ℝ) / 2 ^ p) := ⟨le_rfl, le_rfl⟩
  have hBA : Mem p ⟨B - A, B - A⟩ ((B : ℝ) / 2 ^ p - (A : ℝ) / 2 ^ p) := by
    have := mem_sub hB hA
    unfold sub at this
    simpa [isub_eq] using this
  have h2 : Mem p (ofInt p 2) 2 := by simpa using mem_ofInt p 2
  have hloss := mem_mul hBA (mem_sub h2 hK)
  have hlbm := mem_sub hcf hloss
  have hlbpos : 0 < Psi1cfG d ((B : ℝ) / 2 ^ p) -
      ((B : ℝ) / 2 ^ p - (A : ℝ) / 2 ^ p) * (2 - Sausage.K d) :=
    hlbm.pos_of_lo_pos (by have := (ile_iff _ _).1 hlb; omega)
  -- continuum from the right end
  have hcont := Psi1_ge_right_gen hd hA0' hax hxb hb.le
  rw [Psi1_eq_cfG hd (hA0'.trans hAB') hb] at hcont
  linarith

/-! ### A list of consecutive panels, and the covering -/

/-- Panels `[iW, (i+1)W] / 2^p` for `i ∈ [lo, hi)`, checked as a balanced tree with explicit
fuel (structural recursion: the kernel does not evaluate well-founded recursion). -/
def checkRangeG (p m d : Nat) (K : DI) (W : Int) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | fuel + 1, lo, hi =>
    if hi ≤ lo then true
    else if hi = lo + 1 then checkPanelG p m d K (lo * W) ((lo + 1) * W)
    else checkRangeG p m d K W fuel lo ((lo + hi) / 2) &&
      checkRangeG p m d K W fuel ((lo + hi) / 2) hi

theorem checkRangeG_sound {p m d : Nat} {K : DI} {W : Int} (fuel : Nat) :
    ∀ (lo hi : Nat), checkRangeG p m d K W fuel lo hi = true →
      ∀ i, lo ≤ i → i < hi → checkPanelG p m d K (i * W) ((i + 1) * W) = true := by
  induction fuel with
  | zero => intro lo hi h; simp [checkRangeG] at h
  | succ fuel ih =>
    intro lo hi h i h1 h2
    simp only [checkRangeG] at h
    split_ifs at h with hle heq
    · omega
    · have : i = lo := by omega
      subst this
      exact h
    · simp only [Bool.and_eq_true] at h
      by_cases hi' : i < (lo + hi) / 2
      · exact ih lo _ h.1 i h1 hi'
      · exact ih _ hi h.2 i (by omega) h2

/-- **The certificate theorem, panel-fact form**: for `d ≥ 4` with `K d ≥ 9/10`,
`K d √2^d ≥ 2` (the tail lemma's hypotheses) and `K ∋ K d`, the covering guards
(`Cert/Psi1.lean`'s `coverGuards`: `0 < W`, `0 < N`, `π/2 − 1/30 ≤ N W / 2^p`) plus
`checkPanelG` accepted on every panel `i < N` give `0 < Psi1 d x₁` on `[0, π/2)`. -/
theorem cover_sound_gen {p m d : Nat} (hd : 4 ≤ d) (hK9 : 9 / 10 ≤ Sausage.K d)
    (hK2 : 2 ≤ Sausage.K d * √2 ^ d) {K : DI} (hK : Mem p K (Sausage.K d)) {W : Int} {N : Nat}
    (hg : coverGuards p W N = true)
    (hpan : ∀ i, i < N → checkPanelG p m d K (i * W) ((i + 1) * W) = true) :
    ∀ x₁ : ℝ, 0 ≤ x₁ → x₁ < π / 2 → 0 < Sausage.Psi1 d x₁ := by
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
    exact checkPanelG_sound (by omega) hK (hpan i hi) x₁ (by push_cast; exact hlo)
      (by push_cast; exact hhi)
  · exact Psi1_tail_pos_gen hd hK9 hK2 (by linarith) h1

/-! ### The shared panel grid of the `d = 5, 6, 7` certificates -/

/-- The panel width at scale `2^48`: `2^41 = 2199023255552`, i.e. `2^-7` rad (a literal, not
`2 ^ 41`, for the elaborator). -/
def wPanel1D : Int := 2199023255552

-- `decide +kernel` on the guards runs past the default heartbeat budget.
set_option maxHeartbeats 0 in
/-- The covering guards for `197` panels of `2^-7` rad: `197/128 ≥ π/2 − 1/30`. -/
theorem psi1gen_guards : coverGuards 48 wPanel1D 197 = true := by decide +kernel

end Sausage.Cert1D
