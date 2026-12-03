module

public import SausageLean.Cert1D.Psi1Gen
public import SausageLean.Cert1D.PhiClosed

@[expose] public section

/-!
# The kernel certificate for `Φ_d > 0` at general `d`

The `d`-parametric checker for `Φ_d > 0`; the per-`d` instances (`d = 5, 6, 7`) belong to the
full formalization.

`Φ_d(R) = A(R) − I(R)` with `A(R) = (√2^d − T_d) C^c_d(R − π/4)` non-decreasing in `R`
(`capClamp_mono`, `T_d ≤ √2^d`) and `I(R) = ∫_{π/4}^{π/2} w_d(t) C^c_d(R − t) dt` non-decreasing
(`phi_integral_mono`), so on a panel `[R_a, R_b]`: `Φ_d(R) ≥ A(R_a) − I(R_b)`. Both are evaluated
in closed form (`capMeasure_eq_Jsin`, `phi_integral_eq`: `I(R) = √2^d C^c(R − π/4) − C^c(R − π/2)
− J3n d (max 0 (R − π/2)) (R − π/4) (π − R) / N_d`, `N_d = ∫_0^π sin^{d−2}`) by the dyadic
evaluators of `Psi1Gen.lean` (`JsinPt`, `J3nDI`). The clamp `max 0 (min π ·)` is evaluated as
interval `max`/`min`, so no case analysis is needed in the checker.

The ends of the interval `[arccos t(2), R_max(m*_d, γ₀)]`: `R_s ≤ arccos t(2)` through
`cos R_s ≥ t(2)` (`phiStartGuard`), `R_max(m, γ₀) ≤ R_e` through `Rmax_le_of_bounds` with a
dyadic enclosure `[g_lo, g_hi]` of `γ₀ = arccos(3/4)` from two `cos` checks (`phiEndGuards`).
Panels come in blocks of different widths (the margin of `Φ_d` is `≈ 6·10⁻⁴` at `R_max` and
`> 0.05` below `140°`), each block a `checkPhiRange` tree; the per-`d` file chains the blocks.

In words: a panel is certified when the kernel's lower bound of
`A(R_a) − I(R_b)` is greater than zero, i.e. when the lower bound of `Φ_d` over the whole panel
is greater than zero.
-/

open Real Sausage.Cert Sausage.Cert.DI Sausage

namespace Sausage.Cert1D

/-! ### Trig with two halvings (`[0, 4] ⊇ [0, π]`), and `Jsin`, `J3n` built on it

`Psi1Gen.lean`'s `sinC` halves once (sound everywhere, informative on `[0, 2]`); `Φ_d` evaluates
`sin` up to `π` (in `N_d`) and `3π/4` (in `J3n`), so its `Jsin`/`J3n` use `sinMono` with `k = 2`.
-/

/-- `sin` on `X` with `k` halvings (`sinMono`). -/
def sinK (p m k : Nat) (X : DI) : DI := sinMono p X k m

theorem mem_sinK {p m k : Nat} {X : DI} {x : ℝ} (hX : Mem p X x) :
    Mem p (sinK p m k X) (sin x) := mem_sinMono hX k m

/-- `Jsin n` at two interval points, `sin` with `k` halvings. -/
def JsinPtK (p m k : Nat) (X Y : DI) (n : Nat) : DI :=
  JsinDI p X Y (sinK p m k X) (cosC p m X) (sinK p m k Y) (cosC p m Y) n

theorem mem_JsinPtK {p m k : Nat} {X Y : DI} {x y : ℝ} (hX : Mem p X x) (hY : Mem p Y y)
    (n : Nat) : Mem p (JsinPtK p m k X Y n) (Jsin n x y) :=
  mem_JsinDI hX hY (mem_sinK hX) (mem_cosC hX) (mem_sinK hY) (mem_cosC hY) n

/-- `J3n n a b δ` with `sin` with `k` halvings, guarded on the three divisions. -/
def J3nDIK (p m k n : Nat) (A B D : DI) : DI × Bool :=
  let wb := divG p (sinK p m k B) (sinK p m k (add B D))
  let wa := divG p (sinK p m k A) (sinK p m k (add A D))
  let q := divG p (sub (pow p wb.1 (n - 1)) (pow p wa.1 (n - 1)))
    (mul p (ofInt p ((n : Int) - 1)) (sinK p m k D))
  (q.1, wb.2 && wa.2 && q.2)

theorem mem_J3nDIK {p m k n : Nat} {A B D : DI} {a b δ : ℝ} (hA : Mem p A a) (hB : Mem p B b)
    (hD : Mem p D δ) (hg : (J3nDIK p m k n A B D).2 = true) :
    Mem p (J3nDIK p m k n A B D).1 (J3n n a b δ) := by
  unfold J3nDIK at hg ⊢
  simp only [Bool.and_eq_true] at hg
  unfold J3n
  have hwb := mem_divG (mem_sinK hB) (mem_sinK (mem_add hB hD)) hg.1.1
  have hwa := mem_divG (mem_sinK hA) (mem_sinK (mem_add hA hD)) hg.1.2
  have hn : Mem p (ofInt p ((n : Int) - 1)) ((n : ℝ) - 1) := by
    have := mem_ofInt p ((n : Int) - 1)
    push_cast at this
    exact this
  exact mem_divG (mem_sub (mem_pow hwb (n - 1)) (mem_pow hwa (n - 1))) (mem_mul hn (mem_sinK hD))
    hg.2

/-! ### `C_d`, `C^c_d`, and `Φ_d`'s integral in interval arithmetic -/

/-- `N_d = Jsin (d − 2) 0 π = ∫_0^π sin^{d−2}`. -/
def NdDI (p m d : Nat) : DI := JsinPtK p m 2 ⟨0, 0⟩ (piI p) (d - 2)

theorem mem_NdDI (p m d : Nat) : Mem p (NdDI p m d) (Jsin (d - 2) 0 π) :=
  mem_JsinPtK (by unfold Mem; simp) (mem_piI p) _

/-- `C^c_d x = Jsin (d−2) 0 (max 0 (min π x)) / N_d`, guarded on `N_d.lo > 0`. -/
def capClampDI (p m d : Nat) (X : DI) : DI × Bool :=
  divG p (JsinPtK p m 2 ⟨0, 0⟩ (maxI ⟨0, 0⟩ (minI (piI p) X)) (d - 2)) (NdDI p m d)

theorem mem_capClampDI {p m d : Nat} {X : DI} {x : ℝ} (hX : Mem p X x)
    (hg : (capClampDI p m d X).2 = true) : Mem p (capClampDI p m d X).1 (capClamp d x) := by
  have h0 : Mem p ⟨0, 0⟩ (0 : ℝ) := by unfold Mem; simp
  unfold capClampDI at hg ⊢
  unfold capClamp
  rw [capMeasure_eq_Jsin]
  exact mem_divG (mem_JsinPtK h0 (mem_maxI h0 (mem_minI (mem_piI p) hX)) _) (mem_NdDI p m d) hg

/-- `I(R)` at the dyadic point `R`, by `phi_integral_eq`. -/
def phiIntDI (p m d : Nat) (R : DI) : DI × Bool :=
  let s2d := pow p (sqrt2DI p) d
  let cA := capClampDI p m d (sub R (pi4DI p))
  let cB := capClampDI p m d (sub R (pi2DI p))
  let j := J3nDIK p m 2 d (maxI ⟨0, 0⟩ (sub R (pi2DI p))) (sub R (pi4DI p)) (sub (piI p) R)
  let q := divG p j.1 (NdDI p m d)
  (sub (sub (mul p s2d cA.1) cB.1) q.1, cA.2 && cB.2 && j.2 && q.2)

theorem mem_phiIntDI {p m d : Nat} (hd : 3 ≤ d) {RI : DI} {R : ℝ} (hR : Mem p RI R)
    (h1 : π / 4 ≤ R) (h2 : R < π) (hg : (phiIntDI p m d RI).2 = true) :
    Mem p (phiIntDI p m d RI).1
      (∫ t in (π / 4)..(π / 2), wpart d t * capClamp d (R - t)) := by
  rw [phi_integral_eq hd h1 h2]
  have h0 : Mem p ⟨0, 0⟩ (0 : ℝ) := by unfold Mem; simp
  unfold phiIntDI at hg ⊢
  simp only [Bool.and_eq_true] at hg
  have hs2d : Mem p (pow p (sqrt2DI p) d) (√2 ^ d) := mem_pow (mem_sqrt2DI p) d
  have hA := mem_capClampDI (m := m) (d := d) (mem_sub hR (mem_pi4DI p)) hg.1.1.1
  have hB := mem_capClampDI (m := m) (d := d) (mem_sub hR (mem_pi2DI p)) hg.1.1.2
  have hJ := mem_J3nDIK (m := m) (k := 2) (n := d) (mem_maxI h0 (mem_sub hR (mem_pi2DI p)))
    (mem_sub hR (mem_pi4DI p)) (mem_sub (mem_piI p) hR) hg.1.2
  exact mem_sub (mem_sub (mem_mul hs2d hA) hB) (mem_divG hJ (mem_NdDI p m d) hg.2)

/-! ### One panel -/

/-- The panel `[RA, RB] / 2^p`: guards `RA ≤ RB`, `π/4 ≤ R_b` (`π.hi ≤ 4 RB`), `R_b < π`
(`RB < π.lo`), the evaluators' guards, and the verdict `0 < (A(R_a) − I(R_b)).lo`. -/
def checkPhiPanel (p m d : Nat) (K : DI) (RA RB : Int) : Bool :=
  let T := divG p (ofInt p 2) K
  let s2d := pow p (sqrt2DI p) d
  let cA := capClampDI p m d (sub ⟨RA, RA⟩ (pi4DI p))
  let I := phiIntDI p m d ⟨RB, RB⟩
  let lb := sub (mul p (sub s2d T.1) cA.1) I.1
  ile RA RB && ile (piI p).hi (4 * RB) && ile (RB + 1) (piI p).lo && T.2 && cA.2 && I.2 &&
    ile 1 lb.lo

/-- **Soundness of one panel**: `0 < Φ_d R` on `[RA/2^p, RB/2^p]`, given `K ∋ K_d`, `d ≥ 3`,
`T_d ≤ √2^d`. -/
theorem checkPhiPanel_sound {p m d : Nat} (hd : 3 ≤ d) {K : DI} (hK : Mem p K (Sausage.K d))
    (hT : T d ≤ √2 ^ d) {RA RB : Int} (h : checkPhiPanel p m d K RA RB = true) :
    ∀ R : ℝ, (RA : ℝ) / 2 ^ p ≤ R → R ≤ (RB : ℝ) / 2 ^ p → 0 < Phi d R := by
  intro R hRA hRB
  have h2p := twoPow_cast_pos p
  have hpi := mem_piI p
  unfold checkPhiPanel at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hAB, hlo⟩, hhi⟩, hTg⟩, hcA⟩, hI⟩, hlb⟩ := h
  have hRb1 : π / 4 ≤ (RB : ℝ) / 2 ^ p := by
    have h' : ((piI p).hi : ℝ) ≤ ((4 * RB : Int) : ℝ) := Int.cast_le.2 ((ile_iff _ _).1 hlo)
    push_cast at h'
    have := hpi.2
    rw [le_div_iff₀ h2p] at this ⊢
    linarith
  have hRb2 : (RB : ℝ) / 2 ^ p < π := by
    have h' : ((RB + 1 : Int) : ℝ) ≤ ((piI p).lo : ℝ) := Int.cast_le.2 ((ile_iff _ _).1 hhi)
    push_cast at h'
    have := hpi.1
    rw [div_le_iff₀ h2p] at this
    rw [div_lt_iff₀ h2p]
    linarith
  have hRAm : Mem p ⟨RA, RA⟩ ((RA : ℝ) / 2 ^ p) := ⟨le_rfl, le_rfl⟩
  have hRBm : Mem p ⟨RB, RB⟩ ((RB : ℝ) / 2 ^ p) := ⟨le_rfl, le_rfl⟩
  have h2 : Mem p (ofInt p 2) 2 := by simpa using mem_ofInt p 2
  have hTm : Mem p (divG p (ofInt p 2) K).1 (T d) := mem_divG h2 hK hTg
  have hs2d : Mem p (pow p (sqrt2DI p) d) (√2 ^ d) := mem_pow (mem_sqrt2DI p) d
  have hAm := mem_capClampDI (m := m) (d := d) (mem_sub hRAm (mem_pi4DI p)) hcA
  have hIm := mem_phiIntDI (m := m) hd hRBm hRb1 hRb2 hI
  have hlbm := mem_sub (mem_mul (mem_sub hs2d hTm) hAm) hIm
  have hlbpos := hlbm.pos_of_lo_pos (by have := (ile_iff _ _).1 hlb; omega)
  -- monotonicity on the panel
  have hAmono : capClamp d ((RA : ℝ) / 2 ^ p - π / 4) ≤ capClamp d (R - π / 4) :=
    capClamp_mono (by omega) (by linarith)
  have hImono := phi_integral_mono hd hRB
  have hcoef : 0 ≤ √2 ^ d - T d := by linarith
  have hA' := mul_le_mul_of_nonneg_left hAmono hcoef
  clear hAB hlo hhi hTg hcA hI hlb hlbm hAm hIm hTm hs2d hRAm hRBm
  unfold Phi
  linarith

/-! ### A block of panels, and its covering -/

/-- Panels `[iW, (i+1)W] / 2^p` for `i ∈ [lo, hi)`, as a balanced tree with explicit fuel. -/
def checkPhiRange (p m d : Nat) (K : DI) (W : Int) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | fuel + 1, lo, hi =>
    if hi ≤ lo then true
    else if hi = lo + 1 then checkPhiPanel p m d K (lo * W) ((lo + 1) * W)
    else checkPhiRange p m d K W fuel lo ((lo + hi) / 2) &&
      checkPhiRange p m d K W fuel ((lo + hi) / 2) hi

theorem checkPhiRange_sound {p m d : Nat} {K : DI} {W : Int} (fuel : Nat) :
    ∀ (lo hi : Nat), checkPhiRange p m d K W fuel lo hi = true →
      ∀ i, lo ≤ i → i < hi → checkPhiPanel p m d K (i * W) ((i + 1) * W) = true := by
  induction fuel with
  | zero => intro lo hi h; simp [checkPhiRange] at h
  | succ fuel ih =>
    intro lo hi h i h1 h2
    simp only [checkPhiRange] at h
    split_ifs at h with hle heq
    · omega
    · have : i = lo := by omega
      subst this
      exact h
    · simp only [Bool.and_eq_true] at h
      by_cases hi' : i < (lo + hi) / 2
      · exact ih lo _ h.1 i h1 hi'
      · exact ih _ hi h.2 i (by omega) h2

/-- **A block**: `checkPhiPanel` accepted on every panel `i ∈ [lo, hi)` of width `W > 0` gives
`0 < Φ_d R` on `[lo W, hi W] / 2^p`. -/
theorem phi_block_sound {p m d : Nat} (hd : 3 ≤ d) {K : DI} (hK : Mem p K (Sausage.K d))
    (hT : T d ≤ √2 ^ d) {W : Int} (hW : 0 < W) {lo hi : Nat} (hlh : lo < hi)
    (hpan : ∀ i, lo ≤ i → i < hi → checkPhiPanel p m d K (i * W) ((i + 1) * W) = true) :
    ∀ R : ℝ, (lo : ℝ) * W / 2 ^ p ≤ R → R ≤ (hi : ℝ) * W / 2 ^ p → 0 < Phi d R := by
  intro R h1 h2
  have h2p := twoPow_cast_pos p
  have hWr : (0 : ℝ) < W := by exact_mod_cast hW
  obtain ⟨k, hk, hlo, hhi⟩ := exists_panel (p := p) hW (hi - lo) (x₁ := R - (lo : ℝ) * W / 2 ^ p)
    (by linarith) (by
      have e : (((hi - lo : ℕ) : ℝ)) * W / 2 ^ p = (hi : ℝ) * W / 2 ^ p - (lo : ℝ) * W / 2 ^ p := by
        rw [Nat.cast_sub hlh.le]; ring
      rw [e]; linarith) (by omega)
  have hpan' := hpan (lo + k) (Nat.le_add_right _ _) (by omega)
  refine checkPhiPanel_sound hd hK hT hpan' R ?_ ?_
  · push_cast
    have e : ((lo : ℝ) + k) * W / 2 ^ p = (lo : ℝ) * W / 2 ^ p + (k : ℝ) * W / 2 ^ p := by ring
    rw [e]; linarith
  · push_cast
    have e : ((lo : ℝ) + k + 1) * W / 2 ^ p = (lo : ℝ) * W / 2 ^ p + ((k : ℝ) + 1) * W / 2 ^ p := by
      ring
    rw [e]; linarith

/-! ### The two ends -/

/-- `t(2) = (2/√3 − 1)/2` at scale `p`, guarded on the division by `√3`. -/
def tHoleDI (p : Nat) : DI × Bool :=
  let q := divG p (ofInt p 2) (sqrtNN p (ofInt p 3))
  (halve (sub q.1 (ofInt p 1)) 1, q.2)

theorem mem_tHoleDI {p : Nat} (hg : (tHoleDI p).2 = true) : Mem p (tHoleDI p).1 (tHole 2) := by
  unfold tHoleDI at hg ⊢
  have h2 : Mem p (ofInt p 2) 2 := by simpa using mem_ofInt p 2
  have h1 : Mem p (ofInt p 1) 1 := by simpa using mem_ofInt p 1
  have h3 : Mem p (ofInt p 3) 3 := by simpa using mem_ofInt p 3
  have hq := mem_divG h2 (mem_sqrtNN h3) hg
  have := mem_halve (p := p) 1 (mem_sub hq h1)
  unfold tHole
  simpa using this

/-- Start guard: `0 ≤ R_s ≤ π`, `cos R_s ≥ t(2)` (so `R_s ≤ arccos t(2)`). -/
def phiStartGuard (p m : Nat) (Rs : Int) : Bool :=
  let t := tHoleDI p
  ile 0 Rs && ile Rs (piI p).lo && t.2 && ile t.1.hi (cosC p m ⟨Rs, Rs⟩).lo

theorem phiStartGuard_sound {p m : Nat} {Rs : Int} (hg : phiStartGuard p m Rs = true) :
    (Rs : ℝ) / 2 ^ p ≤ Real.arccos (tHole 2) := by
  have h2p := twoPow_cast_pos p
  have hpi := mem_piI p
  unfold phiStartGuard at hg
  simp only [Bool.and_eq_true] at hg
  obtain ⟨⟨⟨h0, hπ⟩, ht⟩, hc⟩ := hg
  have hR0 : (0 : ℝ) ≤ (Rs : ℝ) / 2 ^ p :=
    div_nonneg (by exact_mod_cast (ile_iff _ _).1 h0) h2p.le
  have hRπ : (Rs : ℝ) / 2 ^ p ≤ π := by
    refine le_trans ?_ hpi.1
    exact div_le_div_of_nonneg_right (by exact_mod_cast (ile_iff _ _).1 hπ) h2p.le
  have hcm := mem_cosC (p := p) (m := m) (X := ⟨Rs, Rs⟩) (x := (Rs : ℝ) / 2 ^ p) ⟨le_rfl, le_rfl⟩
  have htm := mem_tHoleDI ht
  have hle : tHole 2 ≤ Real.cos ((Rs : ℝ) / 2 ^ p) :=
    htm.le_of_hi_le hcm (by exact_mod_cast (ile_iff _ _).1 hc)
  have := Real.arccos_le_arccos hle
  rwa [Real.arccos_cos hR0 hRπ] at this

/-- `C^c_d r = C_d r` on `[0, π]`. -/
theorem capClamp_eq_of_mem {d : ℕ} {r : ℝ} (h0 : 0 ≤ r) (hπ : r ≤ π) :
    capClamp d r = capMeasure d r := by
  unfold capClamp
  rw [min_eq_right hπ, max_eq_right h0]

/-- End guards: `0 ≤ g_lo ≤ g_hi ≤ π`, `[g_lo, g_hi] ∋ γ₀` through `cos g_lo ≥ 3/4 ≥ cos g_hi`;
`g_hi ≤ 2 R_e`, `2 R_e ≤ 2π + g_lo`; and `C_d(π + g_hi/2 − R_e) ≤ m C_d(g_lo/2)` from the
enclosures (`C^c = C` on `[0, π]`). -/
def phiEndGuards (p m d mst : Nat) (glo ghi Re : Int) : Bool :=
  let cl := cosC p m ⟨glo, glo⟩
  let ch := cosC p m ⟨ghi, ghi⟩
  let r := add (sub (piI p) ⟨Re, Re⟩) (halve ⟨ghi, ghi⟩ 1)
  let cr := capClampDI p m d r
  let cg := capClampDI p m d (halve ⟨glo, glo⟩ 1)
  ile 0 glo && ile glo ghi && ile ghi (piI p).lo && ile (3 * twoPow p) (4 * cl.lo) &&
    ile (4 * ch.hi) (3 * twoPow p) && ile ghi (2 * Re) && ile (2 * Re) (2 * (piI p).lo + glo) &&
    cr.2 && cg.2 && ile cr.1.hi (mul p (ofInt p mst) cg.1).lo

/-- A dyadic point `g` with `cos g ≥ 3/4` and `g ∈ [0, π]` is `≤ γ₀`. -/
private lemma aux_phi_le_gamma0 {p m : Nat} {g : Int} {g' : ℝ} (hg : g' = (g : ℝ) / 2 ^ p)
    (h0 : 0 ≤ g') (hπ : g' ≤ π) (hc : ile (3 * twoPow p) (4 * (cosC p m ⟨g, g⟩).lo) = true) :
    g' ≤ gamma0 := by
  have h2p := twoPow_cast_pos p
  have hm := mem_cosC (p := p) (m := m) (X := ⟨g, g⟩) (x := g') (by rw [hg]; exact ⟨le_rfl, le_rfl⟩)
  have h34 : (3 : ℝ) / 4 ≤ Real.cos g' := by
    refine le_trans ?_ hm.1
    have h' : ((3 * twoPow p : Int) : ℝ) ≤ ((4 * (cosC p m ⟨g, g⟩).lo : Int) : ℝ) :=
      Int.cast_le.2 ((ile_iff _ _).1 hc)
    push_cast [twoPow_cast] at h'
    rw [le_div_iff₀ h2p]; linarith
  have := Real.arccos_le_arccos h34
  rwa [Real.arccos_cos h0 hπ] at this

/-- A dyadic point `g` with `cos g ≤ 3/4` and `g ∈ [0, π]` is `≥ γ₀`. -/
private lemma aux_phi_gamma0_le {p m : Nat} {g : Int} {g' : ℝ} (hg : g' = (g : ℝ) / 2 ^ p)
    (h0 : 0 ≤ g') (hπ : g' ≤ π) (hc : ile (4 * (cosC p m ⟨g, g⟩).hi) (3 * twoPow p) = true) :
    gamma0 ≤ g' := by
  have h2p := twoPow_cast_pos p
  have hm := mem_cosC (p := p) (m := m) (X := ⟨g, g⟩) (x := g') (by rw [hg]; exact ⟨le_rfl, le_rfl⟩)
  have h34 : Real.cos g' ≤ 3 / 4 := by
    refine le_trans hm.2 ?_
    have h' : ((4 * (cosC p m ⟨g, g⟩).hi : Int) : ℝ) ≤ ((3 * twoPow p : Int) : ℝ) :=
      Int.cast_le.2 ((ile_iff _ _).1 hc)
    push_cast [twoPow_cast] at h'
    rw [div_le_iff₀ h2p]; linarith
  have := Real.arccos_le_arccos h34
  rwa [Real.arccos_cos h0 hπ] at this

theorem phiEndGuards_sound {p m d mst : Nat} (hd : 2 ≤ d) {glo ghi Re : Int}
    (hg : phiEndGuards p m d mst glo ghi Re = true) :
    Rmax d mst gamma0 ≤ (Re : ℝ) / 2 ^ p := by
  have h2p := twoPow_cast_pos p
  have hpi := mem_piI p
  have hpilo : ((piI p).lo : ℝ) / 2 ^ p ≤ π := hpi.1
  unfold phiEndGuards at hg
  simp only [Bool.and_eq_true] at hg
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, hlh⟩, hπ⟩, hcl⟩, hch⟩, hgR⟩, hRg⟩, hcr⟩, hcg⟩, hC⟩ := hg
  have hglo0 : (0 : ℝ) ≤ (glo : ℝ) / 2 ^ p :=
    div_nonneg (by exact_mod_cast (ile_iff _ _).1 h0) h2p.le
  have hlh' : (glo : ℝ) / 2 ^ p ≤ (ghi : ℝ) / 2 ^ p :=
    div_le_div_of_nonneg_right (by exact_mod_cast (ile_iff _ _).1 hlh) h2p.le
  have hghiπ : (ghi : ℝ) / 2 ^ p ≤ π :=
    (div_le_div_of_nonneg_right (by exact_mod_cast (ile_iff _ _).1 hπ) h2p.le).trans hpilo
  have hgl : (glo : ℝ) / 2 ^ p ≤ gamma0 :=
    aux_phi_le_gamma0 (m := m) rfl hglo0 (hlh'.trans hghiπ) hcl
  have hgh : gamma0 ≤ (ghi : ℝ) / 2 ^ p :=
    aux_phi_gamma0_le (m := m) rfl (hglo0.trans hlh') hghiπ hch
  have hRe1 : (ghi : ℝ) / 2 ^ p / 2 ≤ (Re : ℝ) / 2 ^ p := by
    have h' : ((ghi : Int) : ℝ) ≤ ((2 * Re : Int) : ℝ) := Int.cast_le.2 ((ile_iff _ _).1 hgR)
    push_cast at h'
    rw [show (ghi : ℝ) / 2 ^ p / 2 = ((ghi : ℝ) / 2) / 2 ^ p by ring]
    exact div_le_div_of_nonneg_right (by linarith) h2p.le
  have hRe2 : (Re : ℝ) / 2 ^ p ≤ π + (glo : ℝ) / 2 ^ p / 2 := by
    have h' : ((2 * Re : Int) : ℝ) ≤ ((2 * (piI p).lo + glo : Int) : ℝ) :=
      Int.cast_le.2 ((ile_iff _ _).1 hRg)
    push_cast at h'
    have e1 : (Re : ℝ) / 2 ^ p = (2 * Re : ℝ) / 2 / 2 ^ p := by ring
    have e2 : ((piI p).lo : ℝ) / 2 ^ p + (glo : ℝ) / 2 ^ p / 2 =
        (2 * ((piI p).lo : ℝ) + glo) / 2 / 2 ^ p := by ring
    have : (2 * Re : ℝ) / 2 / 2 ^ p ≤ (2 * ((piI p).lo : ℝ) + glo) / 2 / 2 ^ p :=
      div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h' (by norm_num)) h2p.le
    linarith
  -- the cap comparison
  have hRm : Mem p ⟨Re, Re⟩ ((Re : ℝ) / 2 ^ p) := ⟨le_rfl, le_rfl⟩
  have hghim : Mem p ⟨ghi, ghi⟩ ((ghi : ℝ) / 2 ^ p) := ⟨le_rfl, le_rfl⟩
  have hglom : Mem p ⟨glo, glo⟩ ((glo : ℝ) / 2 ^ p) := ⟨le_rfl, le_rfl⟩
  have hrm : Mem p (add (sub (piI p) ⟨Re, Re⟩) (halve ⟨ghi, ghi⟩ 1))
      (π - (Re : ℝ) / 2 ^ p + (ghi : ℝ) / 2 ^ p / 2) := by
    have := mem_add (mem_sub (mem_piI p) hRm) (mem_halve (p := p) 1 hghim)
    simpa using this
  have hgm : Mem p (halve ⟨glo, glo⟩ 1) ((glo : ℝ) / 2 ^ p / 2) := by
    have := mem_halve (p := p) 1 hglom
    simpa using this
  have hcrm := mem_capClampDI (m := m) (d := d) hrm hcr
  have hcgm := mem_capClampDI (m := m) (d := d) hgm hcg
  have hmst : Mem p (ofInt p mst) (mst : ℝ) := by simpa using mem_ofInt p mst
  have hle := hcrm.le_of_hi_le (mem_mul hmst hcgm) ((ile_iff _ _).1 hC)
  have hr0 : 0 ≤ π - (Re : ℝ) / 2 ^ p + (ghi : ℝ) / 2 ^ p / 2 := by linarith
  have hrπ : π - (Re : ℝ) / 2 ^ p + (ghi : ℝ) / 2 ^ p / 2 ≤ π := by linarith
  rw [capClamp_eq_of_mem hr0 hrπ, capClamp_eq_of_mem (by positivity) (by linarith)] at hle
  refine Rmax_le_of_bounds hd hgl hgh hglo0 hghiπ hRe1 hRe2 ?_
  have e : π + (ghi : ℝ) / 2 ^ p / 2 - (Re : ℝ) / 2 ^ p =
      π - (Re : ℝ) / 2 ^ p + (ghi : ℝ) / 2 ^ p / 2 := by ring
  rw [e]
  exact hle

end Sausage.Cert1D
