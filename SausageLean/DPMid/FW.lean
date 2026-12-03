module

public import SausageLean.DPMid.Gates

@[expose] public section

/-!
# The Theorem FW floors of a row at general `d`, from one `J`-independent piece table per `d`

`fw_floor` (`FW.lean`): for a unit `k`-code at separation `γ₀` and `γ₀/2 ≤ x < π/2`,
`G_E(x) ≥ k C_d(γ₀/2) + ∫_{γ₀/2}^x w_FW`. A row ships floors `f_i ≤ G_E(x_i)` built from Riemann
lower sums of that integral over pieces `[y_q, y_{q+1}]` of a table that depends on `d` only:
`y_q = y₀ + q·dl` at scale `2^64` (dyadic points, so one `sinCosPt` per point, shared by the two
pieces that meet there), `γ₀/2 ≤ y₀`, `2 y_Q < π`. On a piece the integrand is at least
`k C_d′(y_q) [1 − (k−1) C_{d−1}(arccos(tan(γ₀/2)/tan y_{q+1}))]₊` (`wFW_piece_lower`). Per piece
the table ships `A ≤ C_d′(y_q)` and `B ≥ C_{d−1}(…)` at scale `2^PM`; `C_{d−1}(arccos z)` is
`Jsin (d−3) 0 θ / Jsin (d−3) 0 π` with `cos θ = z`, `sin² θ = 1 − z²` — for odd `d − 3` that
needs nothing else (`jsOdd`), for even `d − 3` a shipped `θ_hi ≥ arccos z` (checked by one
`cos`) and a shipped two-sided `√(1 − z²)` (checked by squaring) (`jsEven`).

A row consumes the pieces in order: node `i ≥ 1` takes `cnt_i` more pieces, all ending at or
before `x_i`, and checks `f_i ≤ f_{i−1} + (their exact integer terms)` (`f_0 ↦ k C̄(m₀).lo`).
Beyond the last piece `cnt_i = 0` and `f_i ≤ f_{i−1}` (`G_E` is monotone).
-/

namespace Sausage.AllD.DPMid

open Sausage Sausage.Cert Sausage.Cert.DI Sausage.Small.DP Real Set MeasureTheory

/-- The FW piece table of one `d`, in blocks (one list per block; each block is one theorem of a
generated table, so no theorem walks another block's data). -/
structure FwG where
  d : ℕ
  y0 : Int
  dl : Int
  Q : ℕ
  A : List (List Int)
  B : List (List Int)
  TH : List (List Int)
  SL : List (List Int)
  SH : List (List Int)
  tg : Int × Int
  izd : Int × Int
  izl : Int × Int

namespace FwG

variable (W : FwG)

/-- `y_q` at scale `2^64`. -/
def y (q : ℕ) : Int := W.y0 + q * W.dl

/-- `y_q` as a real. -/
noncomputable def pt (q : ℕ) : ℝ := (W.y q : ℝ) / 2 ^ 64

def TGI : DI := ⟨W.tg.1, W.tg.2⟩
def IZd : DI := ⟨W.izd.1, W.izd.2⟩
def IZl : DI := ⟨W.izl.1, W.izl.2⟩

/-- One piece: `A ≤ C_d′(y_a)`, `B ≥ C_{d−1}(arccos(tan(γ₀/2)/tan y_b))` from `SCa ∋ (sin, cos)(y_a)`,
`SCb ∋ (sin, cos)(y_b)`, at scale `2^64` rounded outward to `2^PM`. -/
def pieceOk (SCa SCb : DI × DI) (A B th sl sh : Int) : Bool :=
  let Aenc := mul 64 (powSqP 64 (clamp0 SCa.1) 8 (W.d - 2)) W.IZd
  let tanb := divPos 64 SCb.1 SCb.2
  let z := divPos 64 W.TGI tanb
  let S2 := clamp0 (sub (ofInt 64 1) (mulPos 64 z z))
  let Jv := if (W.d - 3) % 2 = 1 then (jsOddP 64 S2 z ((W.d - 3) / 2)).1
    else (jsEvenP 64 ⟨0, th⟩ ⟨sl, sh⟩ S2 z ((W.d - 3) / 2)).1
  let Benc := mul 64 Jv W.IZl
  ile 0 A && ile A (halve Aenc 16).lo && decide (0 < SCb.2.lo) && decide (0 < tanb.lo) &&
    ile 0 z.lo && ile z.hi (twoPow 64) &&
    (decide ((W.d - 3) % 2 = 1) ||
      (ile 0 th && ile th (piI 64).lo && ile (Fast.sinCosPt 64 th).2.hi z.lo &&
        sqrtCheck 64 S2 ⟨sl, sh⟩)) &&
    ile (halve Benc 16).hi B

/-- The pieces from `q` on, the five lists in lockstep and of equal length (one `sinCosPt` per
point). -/
def pieceWalk : ℕ → DI × DI → List Int → List Int → List Int → List Int → List Int → Bool
  | q, SCa, A :: As, B :: Bs, th :: ths, sl :: sls, sh :: shs =>
      let SCb := Fast.sinCosPt 64 (W.y (q + 1))
      W.pieceOk SCa SCb A B th sl sh && pieceWalk (q + 1) SCb As Bs ths sls shs
  | _, _, [], [], [], [], [] => true
  | _, _, _, _, _, _, _ => false

/-- A block: its pieces from `q` on (one theorem each in a generated table). -/
def blockOk (q : ℕ) (A B TH SL SH : List Int) : Bool :=
  W.pieceWalk q (Fast.sinCosPt 64 (W.y q)) A B TH SL SH

/-- The blocks in lockstep, contiguous from `q`, ending exactly at `Q`. -/
def allBlocks : ℕ → List (List Int) → List (List Int) → List (List Int) → List (List Int) →
    List (List Int) → Bool
  | q, A :: As, B :: Bs, TH :: THs, SL :: SLs, SH :: SHs =>
      W.blockOk q A B TH SL SH && allBlocks (q + A.length) As Bs THs SLs SHs
  | q, [], [], [], [], [] => decide (q = W.Q)
  | _, _, _, _, _, _ => false

/-- The table's head: the three checked constants, `γ₀/2 ≤ y₀`, `0 < dl`, `2 y_Q < π`, `3 ≤ d`,
(the block walk fixes the piece count at `Q`). -/
def head : Bool :=
  decide (3 ≤ W.d) && invCheck 64 (zEncl W.d) W.IZd && invCheck 64 (zEncl (W.d - 1)) W.IZl &&
    sqrtCheck 64 (ofRat 64 1 7) W.TGI && gammaHalfI.2 && ile gammaHalfI.1.hi W.y0 &&
    decide (0 < W.dl) && decide (2 * W.y W.Q < (piI 64).lo)

/-- **The table gate.** -/
def tabCheck : Bool := W.head && W.allBlocks 0 W.A W.B W.TH W.SL W.SH

theorem allBlocks_cons_iff {q : ℕ} {A B TH SL SH : List Int}
    {As Bs THs SLs SHs : List (List Int)} :
    W.allBlocks q (A :: As) (B :: Bs) (TH :: THs) (SL :: SLs) (SH :: SHs) = true ↔
      W.blockOk q A B TH SL SH = true ∧ W.allBlocks (q + A.length) As Bs THs SLs SHs = true := by
  simp [allBlocks]

theorem allBlocks_nil {q : ℕ} (h : q = W.Q) : W.allBlocks q [] [] [] [] [] = true := by
  simp [allBlocks, h]

end FwG

/-! ### The row's FW walk -/

/-- The exact integer term of one piece: `⌊dl·k·A·max(0, 2^PM − (k−1)·B) / 2^{64+PM}⌋`
(scale `2^PM`). -/
def termG (k : ℕ) (dl A B : Int) : Int :=
  dl * k * A * max 0 (twoPow PM - ((k : Int) - 1) * B) / (twoPow 64 * twoPow PM)

/-- The sum of `c` terms, and the rest of the two lists (`none` if they run out). -/
def grp (k : ℕ) (dl : Int) : ℕ → List Int → List Int → Option (Int × List Int × List Int)
  | 0, As, Bs => some (0, As, Bs)
  | c + 1, A :: As, B :: Bs =>
      match grp k dl c As Bs with
      | some r => some (termG k dl A B + r.1, r.2.1, r.2.2)
      | none => none
  | _, _, _ => none

/-- Node by node (`f`, `cnt`, grid index `m`): `f ≤ prev + (the next cnt terms)`, and the last
piece taken ends at or before `x = mπ/J` (`y·J ≤ m·π.lo`). -/
def fwRowGo (W : FwG) (k J : ℕ) :
    Int → ℕ → List Int → List ℕ → List ℕ → List Int → List Int → Bool
  | prev, q, f :: fs, c :: cs, m :: ms, As, Bs =>
      match grp k W.dl c As Bs with
      | some r =>
          ile f (prev + r.1) && (decide (c = 0) || ile (W.y (q + c) * J) (m * (piI 64).lo)) &&
            fwRowGo W k J f (q + c) fs cs ms r.2.1 r.2.2
      | none => false
  | _, _, [], [], [], _, _ => true
  | _, _, _, _, _, _, _ => false

/-- **The row's FW gate**: `d` matches, and the walk from node `1` with `prev = k C̄(m₀).lo`. -/
def fwRowCheck (F : FamG) (R : RowG) (W : FwG) : Bool :=
  decide (W.d = F.d) &&
    fwRowGo W R.k F.J ((R.k : Int) * (F.Cbar.getD (F.nodes.getD 0 F.J) (0, 0)).1) 0
      (R.fL.drop 1) (R.cnt.drop 1) (F.nodes.drop 1) W.A.flatten W.B.flatten

/-! ### Soundness of the table -/

namespace FwG

variable {W : FwG}

theorem pt_succ (W : FwG) (q : ℕ) : W.pt (q + 1) = W.pt q + (W.dl : ℝ) / 2 ^ 64 := by
  unfold pt y; push_cast; ring

theorem pt_mono (hdl : 0 < W.dl) {q r : ℕ} (hqr : q ≤ r) : W.pt q ≤ W.pt r := by
  unfold pt y
  apply div_le_div_of_nonneg_right _ (by positivity)
  have : (q : ℝ) * W.dl ≤ r * W.dl :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hqr) (by exact_mod_cast hdl.le)
  push_cast; linarith

theorem head_facts (hh : W.head = true) :
    3 ≤ W.d ∧ Mem 64 W.IZd (1 / Jsin (W.d - 2) 0 π) ∧ Mem 64 W.IZl (1 / Jsin (W.d - 1 - 2) 0 π) ∧
    Mem 64 W.TGI (tan (gamma0 / 2)) ∧ gamma0 / 2 ≤ W.pt 0 ∧ 0 < W.dl ∧ W.pt W.Q < π / 2 := by
  unfold head at hh
  simp only [Bool.and_eq_true, decide_eq_true_eq, ile_iff] at hh
  obtain ⟨⟨⟨⟨⟨⟨⟨h3, hd⟩, hl⟩, htg⟩, hΓ⟩, hy0⟩, hdl⟩, hQ⟩ := hh
  refine ⟨h3, mem_of_invCheck (mem_zEncl W.d) hd, mem_of_invCheck (mem_zEncl (W.d - 1)) hl, ?_, ?_,
    hdl, ?_⟩
  · rw [tan_half_gamma0]
    have h17 := mem_ofRat 64 1 (den := 7) (by norm_num)
    have := mem_of_sqrtCheck h17 htg
    push_cast at this
    exact this
  · have hΓm := mem_gammaHalfI hΓ
    have : W.pt 0 = (W.y0 : ℝ) / 2 ^ 64 := by unfold pt y; simp
    rw [this]
    exact hΓm.le_hi.trans (div_le_div_of_nonneg_right (by exact_mod_cast hy0) (by positivity))
  · have hπ := (mem_piI 64).lo_le
    have h2 : (2 * W.y W.Q : ℝ) < ((piI 64).lo : ℝ) := by exact_mod_cast hQ
    unfold pt
    have h2p : (0 : ℝ) < 2 ^ 64 := by positivity
    have : (2 : ℝ) * ((W.y W.Q : ℝ) / 2 ^ 64) < π :=
      lt_of_lt_of_le (by rw [← mul_div_assoc]; exact div_lt_div_of_pos_right h2 h2p) hπ
    linarith

theorem capDensity_eq_mul (d : ℕ) (t : ℝ) :
    capDensity d t = sin t ^ (d - 2) * (1 / Jsin (d - 2) 0 π) := by
  unfold capDensity; rw [integral_sin_pow_eq_Jsin]; ring

/-- **One piece is sound.** -/
theorem pieceOk_sound (hh : W.head = true) {k : ℕ} (hk : 1 ≤ k) {q : ℕ} (hq : q < W.Q)
    {A B th sl sh : Int}
    (hp : W.pieceOk (Fast.sinCosPt 64 (W.y q)) (Fast.sinCosPt 64 (W.y (q + 1))) A B th sl sh = true) :
    (termG k W.dl A B : ℝ) / 2 ^ PM ≤ ∫ t in (W.pt q)..(W.pt (q + 1)), wFW W.d k gamma0 t := by
  obtain ⟨hd, hIZd, hIZl, hTG, hγy0, hdl, hyQ⟩ := head_facts hh
  have hπ := Real.pi_pos
  have hγ0 := gamma0_pos
  set ta := W.pt q with hta
  set tb := W.pt (q + 1) with htb
  have hab : ta ≤ tb := pt_mono hdl (Nat.le_succ q)
  have hga : gamma0 / 2 ≤ ta := hγy0.trans (pt_mono hdl (Nat.zero_le q))
  have hb2 : tb < π / 2 := lt_of_le_of_lt (pt_mono hdl (by omega)) hyQ
  have hSCa := Fast.mem_sinCosPt 64 (W.y q)
  have hSCb := Fast.mem_sinCosPt 64 (W.y (q + 1))
  change Mem 64 _ (sin ta) ∧ Mem 64 _ (cos ta) at hSCa
  change Mem 64 _ (sin tb) ∧ Mem 64 _ (cos tb) at hSCb
  have h2p := twoPM_pos
  unfold pieceOk at hp
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, ile_iff] at hp
  obtain ⟨⟨⟨⟨⟨⟨⟨hA0, hA⟩, hcb⟩, htb'⟩, hz0⟩, hz1⟩, hodd⟩, hB⟩ := hp
  -- `A/2^p ≤ C_d′(t_a)`
  have hsa0 : 0 ≤ sin ta := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hAR : (A : ℝ) / 2 ^ PM ≤ capDensity W.d ta := by
    have hpw := (mem_powSqP (mem_clamp0 hSCa.1 hsa0) (clamp0_lo_nonneg _) 8 (W.d - 2)).1
    have hA' := mem_mul hpw hIZd
    rw [← capDensity_eq_mul] at hA'
    exact (div_le_div_intM hA).trans (mem_halve_scale (p := PM) (k := 16) hA').lo_le
  -- `z = tan(γ₀/2)/tan t_b` and the bracket
  have htanb := mem_divPos hcb hSCb.1 hSCb.2
  rw [← tan_eq_sin_div_cos] at htanb
  set z : ℝ := tan (gamma0 / 2) / tan tb with hzdef
  have hz := mem_divPos htb' hTG htanb
  rw [← hzdef] at hz
  set Zt := divPos 64 W.TGI (divPos 64 (Fast.sinCosPt 64 (W.y (q + 1))).1
    (Fast.sinCosPt 64 (W.y (q + 1))).2) with hZt
  have hz0' : 0 ≤ z := (div_nonneg (by exact_mod_cast hz0) (by positivity)).trans hz.lo_le
  have hz1' : z ≤ 1 := by
    have h' : (Zt.hi : ℝ) / 2 ^ 64 ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : ((Zt.hi : Int) : ℝ) ≤ ((twoPow 64 : Int) : ℝ) := by exact_mod_cast hz1
      rwa [twoPow_cast] at this
    exact hz.le_hi.trans h'
  set θ := Real.arccos z with hθ
  have hcosθ : cos θ = z := Real.cos_arccos (by linarith) hz1'
  have hsinθ : sin θ = Real.sqrt (1 - z ^ 2) := Real.sin_arccos z
  have hsin0 : 0 ≤ sin θ := by rw [hsinθ]; exact Real.sqrt_nonneg _
  have hsin2 : sin θ ^ 2 = 1 - z ^ 2 := by
    rw [hsinθ, Real.sq_sqrt]; nlinarith
  have hS2 : Mem 64 (clamp0 (sub (ofInt 64 1) (mulPos 64 Zt Zt))) (sin θ ^ 2) := by
    rw [hsin2]
    have := mem_sub (mem_ofInt 64 1) (mem_mulPos hz hz hz0 hz0)
    push_cast at this
    exact mem_clamp0 (by rw [sq]; exact this) (by nlinarith)
  have hC : Mem 64 Zt (cos θ) := by rw [hcosθ]; exact hz
  have hJ : Mem 64 (if (W.d - 3) % 2 = 1 then
      (jsOddP 64 (clamp0 (sub (ofInt 64 1) (mulPos 64 Zt Zt))) Zt ((W.d - 3) / 2)).1
      else (jsEvenP 64 ⟨0, th⟩ ⟨sl, sh⟩ (clamp0 (sub (ofInt 64 1) (mulPos 64 Zt Zt))) Zt
        ((W.d - 3) / 2)).1) (Jsin (W.d - 3) 0 θ) := by
    split_ifs with hpar
    · have := (mem_jsOddP hS2 hC hz0 ((W.d - 3) / 2)).1
      rwa [show 2 * ((W.d - 3) / 2) + 1 = W.d - 3 by omega] at this
    · rcases hodd with hodd | ⟨⟨⟨⟨hth0, hthπ⟩, hcos⟩, hsq⟩⟩
      · exact absurd hodd hpar
      have hth := Fast.mem_sinCosPt 64 th
      set t' : ℝ := (th : ℝ) / 2 ^ 64 with ht'
      have ht'0 : 0 ≤ t' := div_nonneg (by exact_mod_cast hth0) (by positivity)
      have ht'π : t' ≤ π :=
        (div_le_div_of_nonneg_right (by exact_mod_cast hthπ) (by positivity)).trans (mem_piI 64).lo_le
      have hcz : cos t' ≤ z :=
        hth.2.le_hi.trans ((div_le_div_of_nonneg_right (by exact_mod_cast hcos) (by positivity)).trans
          hz.lo_le)
      have hθt : θ ≤ t' := by
        rw [hθ, ← Real.arccos_cos ht'0 ht'π]
        exact Real.arccos_le_arccos hcz
      have hT : Mem 64 (⟨0, th⟩ : DI) θ :=
        ⟨by simpa using Real.arccos_nonneg z, hθt⟩
      have hS : Mem 64 (⟨sl, sh⟩ : DI) (sin θ) := by
        rw [hsinθ]
        have := mem_of_sqrtCheck (by rw [hsin2] at hS2; exact hS2) hsq
        exact this
      have := (mem_jsEvenP hT hS hsin0 hS2 hC hz0 ((W.d - 3) / 2)).1
      rwa [show 2 * ((W.d - 3) / 2) = W.d - 3 by omega] at this
  have hBenc := mem_mul hJ hIZl
  rw [show W.d - 1 - 2 = W.d - 3 by omega, ← show capMeasure (W.d - 1) θ =
    Jsin (W.d - 3) 0 θ * (1 / Jsin (W.d - 3) 0 π) by
      rw [capMeasure_eq_mul, show W.d - 1 - 2 = W.d - 3 by omega]] at hBenc
  have hBR : capMeasure (W.d - 1) (Real.arccos (tan (gamma0 / 2) / tan tb)) ≤ (B : ℝ) / 2 ^ PM :=
    (mem_halve_scale (p := PM) (k := 16) hBenc).le_hi.trans (div_le_div_intM hB)
  -- the term against the constant lower bound of the integrand
  have hk0 : (0 : ℝ) ≤ k := by positivity
  have hk1 : (0 : ℝ) ≤ (k : ℝ) - 1 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hdlR : (W.dl : ℝ) / 2 ^ 64 = tb - ta := by rw [htb, pt_succ]; ring
  set lowr : ℝ := k * capDensity W.d ta *
    max 0 (1 - ((k : ℝ) - 1) * capMeasure (W.d - 1) (Real.arccos (tan (gamma0 / 2) / tan tb)))
    with hlowr
  have hterm : (termG k W.dl A B : ℝ) / 2 ^ PM ≤ (tb - ta) * lowr := by
    unfold termG
    have hpp : (0 : Int) < twoPow 64 * twoPow PM := by
      have := twoPow_pos 64; have := twoPow_pos PM; positivity
    have hdiv := int_div_le (W.dl * k * A * max 0 (twoPow PM - ((k : Int) - 1) * B)) hpp
    have hmax : max 0 (2 ^ PM - ((k : ℝ) - 1) * (B : ℝ)) / 2 ^ PM ≤
        max 0 (1 - ((k : ℝ) - 1) *
          capMeasure (W.d - 1) (Real.arccos (tan (gamma0 / 2) / tan tb))) := by
      rw [div_le_iff₀ h2p]
      have := mul_le_mul_of_nonneg_left hBR hk1
      rcases le_or_gt (2 ^ PM - ((k : ℝ) - 1) * (B : ℝ)) 0 with h0 | h0
      · rw [max_eq_left h0]; exact mul_nonneg (le_max_left _ _) h2p.le
      · rw [max_eq_right h0.le]
        calc 2 ^ PM - ((k : ℝ) - 1) * (B : ℝ)
            = (1 - ((k : ℝ) - 1) * ((B : ℝ) / 2 ^ PM)) * 2 ^ PM := by field_simp
          _ ≤ max 0 (1 - ((k : ℝ) - 1) * capMeasure (W.d - 1)
              (Real.arccos (tan (gamma0 / 2) / tan tb))) * 2 ^ PM := by
              apply mul_le_mul_of_nonneg_right _ h2p.le
              exact le_trans (by linarith) (le_max_right _ _)
    have hdl' : (0 : ℝ) ≤ (W.dl : ℝ) / 2 ^ 64 := div_nonneg (by exact_mod_cast hdl.le) (by positivity)
    have hA' : (0 : ℝ) ≤ (A : ℝ) / 2 ^ PM := div_nonneg (by exact_mod_cast hA0) h2p.le
    have hdens0 : 0 ≤ capDensity W.d ta := capDensity_nonneg (by linarith) (by linarith)
    calc ((W.dl * k * A * max 0 (twoPow PM - ((k : Int) - 1) * B) /
            (twoPow 64 * twoPow PM) : Int) : ℝ) / 2 ^ PM
        ≤ ((W.dl * k * A * max 0 (twoPow PM - ((k : Int) - 1) * B) : Int) : ℝ) /
            ((twoPow 64 * twoPow PM : Int) : ℝ) / 2 ^ PM := div_le_div_of_nonneg_right hdiv h2p.le
      _ = ((W.dl : ℝ) / 2 ^ 64) * k * ((A : ℝ) / 2 ^ PM) *
            (max 0 (2 ^ PM - ((k : ℝ) - 1) * (B : ℝ)) / 2 ^ PM) := by
          push_cast
          simp only [twoPow_cast]
          field_simp
      _ ≤ (tb - ta) * k * capDensity W.d ta *
            max 0 (1 - ((k : ℝ) - 1) * capMeasure (W.d - 1)
              (Real.arccos (tan (gamma0 / 2) / tan tb))) := by
          rw [hdlR]
          apply mul_le_mul (mul_le_mul_of_nonneg_left hAR (mul_nonneg (by linarith) hk0)) hmax
            (by positivity)
          exact mul_nonneg (mul_nonneg (by linarith) hk0) hdens0
      _ = (tb - ta) * lowr := by rw [hlowr]; ring
  have hint := wFW_intervalIntegrable (k := k) (γ := gamma0) hd (by linarith) hab hb2
  have hmono := intervalIntegral.integral_mono_on hab intervalIntegrable_const hint
    (fun t ht => wFW_piece_lower hd hk hγ0 hga hab hb2 ht)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  linarith

/-- The pieces of a walk from `q`, each with its data, in order. -/
theorem pieceWalk_sound :
    ∀ (As Bs THs SLs SHs : List Int) (q : ℕ),
      W.pieceWalk q (Fast.sinCosPt 64 (W.y q)) As Bs THs SLs SHs = true →
      Bs.length = As.length ∧ ∀ i A B, As[i]? = some A → Bs[i]? = some B →
        ∃ th sl sh, W.pieceOk (Fast.sinCosPt 64 (W.y (q + i)))
          (Fast.sinCosPt 64 (W.y (q + i + 1))) A B th sl sh = true := by
  intro As
  induction As with
  | nil =>
    intro Bs THs SLs SHs q h
    rcases Bs with _ | ⟨b, Bs⟩ <;> rcases THs with _ | ⟨t, THs⟩ <;> rcases SLs with _ | ⟨u, SLs⟩ <;>
      rcases SHs with _ | ⟨v, SHs⟩ <;> simp [pieceWalk] at h
    exact ⟨rfl, fun i A B hA => by simp at hA⟩
  | cons A As ih =>
    intro Bs THs SLs SHs q h
    rcases Bs with _ | ⟨B, Bs⟩ <;> rcases THs with _ | ⟨t, THs⟩ <;> rcases SLs with _ | ⟨u, SLs⟩ <;>
      rcases SHs with _ | ⟨v, SHs⟩ <;> simp only [pieceWalk] at h
    all_goals try exact absurd h Bool.false_ne_true
    rw [Bool.and_eq_true] at h
    obtain ⟨hp, hrest⟩ := h
    obtain ⟨hlen, hall⟩ := ih Bs THs SLs SHs (q + 1) hrest
    refine ⟨by simp [hlen], fun i A' B' hA hB => ?_⟩
    rcases i with _ | i
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at hA hB
      subst hA hB
      exact ⟨t, u, v, by simpa using hp⟩
    · simp only [List.getElem?_cons_succ] at hA hB
      obtain ⟨th, sl, sh, h⟩ := hall i A' B' hA hB
      exact ⟨th, sl, sh, by rwa [show q + 1 + i = q + (i + 1) by omega] at h⟩

/-- The blocks, flattened: piece `q₀ + i` is checked, and the flattened lengths reach `Q`. -/
theorem allBlocks_sound :
    ∀ (As Bs THs SLs SHs : List (List Int)) (q₀ : ℕ),
      W.allBlocks q₀ As Bs THs SLs SHs = true →
      q₀ + As.flatten.length = W.Q ∧ Bs.flatten.length = As.flatten.length ∧
      ∀ i A B, As.flatten[i]? = some A → Bs.flatten[i]? = some B →
        ∃ th sl sh, W.pieceOk (Fast.sinCosPt 64 (W.y (q₀ + i)))
          (Fast.sinCosPt 64 (W.y (q₀ + i + 1))) A B th sl sh = true := by
  intro As
  induction As with
  | nil =>
    intro Bs THs SLs SHs q₀ h
    rcases Bs with _ | ⟨b, Bs⟩ <;> rcases THs with _ | ⟨t, THs⟩ <;> rcases SLs with _ | ⟨u, SLs⟩ <;>
      rcases SHs with _ | ⟨v, SHs⟩ <;> simp [allBlocks] at h
    exact ⟨by simp [h], rfl, fun i A B hA => by simp at hA⟩
  | cons A As ih =>
    intro Bs THs SLs SHs q₀ h
    rcases Bs with _ | ⟨B, Bs⟩ <;> rcases THs with _ | ⟨t, THs⟩ <;> rcases SLs with _ | ⟨u, SLs⟩ <;>
      rcases SHs with _ | ⟨v, SHs⟩ <;> simp only [allBlocks] at h
    all_goals try exact absurd h Bool.false_ne_true
    rw [Bool.and_eq_true] at h
    obtain ⟨hb, hrest⟩ := h
    obtain ⟨hlenB, hblk⟩ := pieceWalk_sound A B t u v q₀ hb
    obtain ⟨hQ, hlen, hall⟩ := ih Bs THs SLs SHs (q₀ + A.length) hrest
    simp only [List.flatten_cons, List.length_append]
    refine ⟨by omega, by omega, fun i A' B' hA hB => ?_⟩
    rcases lt_or_ge i A.length with hi | hi
    · rw [List.getElem?_append_left hi] at hA
      rw [List.getElem?_append_left (by omega)] at hB
      exact hblk i A' B' hA hB
    · rw [List.getElem?_append_right hi] at hA
      rw [List.getElem?_append_right (by omega), hlenB] at hB
      obtain ⟨th, sl, sh, h⟩ := hall (i - A.length) A' B' hA hB
      exact ⟨th, sl, sh, by rwa [show q₀ + A.length + (i - A.length) = q₀ + i by omega] at h⟩

/-- **The table is sound**: piece `q < Q` of the flattened table bounds the FW integral over
`[y_q, y_{q+1}]`. -/
theorem tab_sound (hT : W.tabCheck = true) :
    W.head = true ∧ W.A.flatten.length = W.Q ∧ W.B.flatten.length = W.Q ∧
    ∀ q A B, W.A.flatten[q]? = some A → W.B.flatten[q]? = some B → ∀ {k : ℕ}, 1 ≤ k →
      (termG k W.dl A B : ℝ) / 2 ^ PM ≤ ∫ t in (W.pt q)..(W.pt (q + 1)), wFW W.d k gamma0 t := by
  unfold tabCheck at hT
  rw [Bool.and_eq_true] at hT
  obtain ⟨hh, hb⟩ := hT
  obtain ⟨hQ, hlen, hall⟩ := allBlocks_sound W.A W.B W.TH W.SL W.SH 0 hb
  refine ⟨hh, by omega, by omega, fun q A B hA hB k hk => ?_⟩
  have hq : q < W.Q := by
    have := (List.getElem?_eq_some_iff.1 hA).1
    omega
  obtain ⟨th, sl, sh, hp⟩ := hall q A B hA hB
  simp only [Nat.zero_add] at hp
  exact pieceOk_sound hh hk hq hp

end FwG

/-! ### Soundness of the row walk -/

theorem grp_sound {k : ℕ} {dl : Int} :
    ∀ (c : ℕ) (As Bs : List Int) (r : Int × List Int × List Int), grp k dl c As Bs = some r →
      c ≤ As.length ∧ c ≤ Bs.length ∧ r.2.1 = As.drop c ∧ r.2.2 = Bs.drop c ∧
      r.1 = ∑ i ∈ Finset.range c, termG k dl (As.getD i 0) (Bs.getD i 0) := by
  intro c
  induction c with
  | zero =>
    intro As Bs r h
    simp only [grp, Option.some.injEq] at h
    subst h
    simp
  | succ c ih =>
    intro As Bs r h
    rcases As with _ | ⟨A, As⟩
    · simp [grp] at h
    rcases Bs with _ | ⟨B, Bs⟩
    · simp [grp] at h
    simp only [grp] at h
    rcases hg : grp k dl c As Bs with _ | r'
    · rw [hg] at h; exact absurd h (by simp)
    rw [hg] at h
    simp only [Option.some.injEq] at h
    subst h
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih As Bs r' hg
    refine ⟨by simp; omega, by simp; omega, by simp [h3], by simp [h4], ?_⟩
    rw [Finset.sum_range_succ', h5]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    ring

theorem getD_drop' (l : List Int) (q i : ℕ) : (l.drop q).getD i 0 = l.getD (q + i) 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

namespace FwG

variable {W : FwG}

/-- The FW floor after `q` pieces (`k C_d(γ₀/2)` before any). -/
noncomputable def Ifw (W : FwG) (k q : ℕ) : ℝ :=
  if q = 0 then k * capMeasure W.d (gamma0 / 2)
  else k * capMeasure W.d (gamma0 / 2) + ∫ t in (gamma0 / 2)..(W.pt q), wFW W.d k gamma0 t

theorem Ifw_step (hT : W.tabCheck = true) {k : ℕ} (hk : 1 ≤ k) {q : ℕ} (hq : q < W.Q) :
    W.Ifw k q + (termG k W.dl (W.A.flatten.getD q 0) (W.B.flatten.getD q 0) : ℝ) / 2 ^ PM ≤
      W.Ifw k (q + 1) := by
  obtain ⟨hh, hlA, hlB, hall⟩ := tab_sound hT
  obtain ⟨hd, -, -, -, hγy0, hdl, hyQ⟩ := head_facts hh
  have hγ0 := gamma0_pos
  have hA : W.A.flatten[q]? = some (W.A.flatten.getD q 0) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  have hB : W.B.flatten[q]? = some (W.B.flatten.getD q 0) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  have hpiece := hall q _ _ hA hB hk
  have hpt : ∀ r ≤ W.Q, gamma0 / 2 ≤ W.pt r ∧ W.pt r < π / 2 := fun r hr =>
    ⟨hγy0.trans (pt_mono hdl (Nat.zero_le r)), lt_of_le_of_lt (pt_mono hdl hr) hyQ⟩
  have hint : ∀ a b, gamma0 / 2 ≤ a → a ≤ b → b < π / 2 →
      IntervalIntegrable (wFW W.d k gamma0) volume a b := fun a b ha hab hb =>
    wFW_intervalIntegrable hd (by linarith) hab hb
  have hq1 := hpt (q + 1) (by omega)
  have hq0 := hpt q hq.le
  have hmono : W.pt q ≤ W.pt (q + 1) := pt_mono hdl (Nat.le_succ q)
  unfold Ifw
  rw [if_neg (Nat.succ_ne_zero q)]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint _ _ le_rfl hq0.1 hq0.2)
    (hint _ _ hq0.1 hmono hq1.2)]
  split_ifs with h0
  · have hnn : 0 ≤ ∫ t in (gamma0 / 2)..(W.pt q), wFW W.d k gamma0 t :=
      intervalIntegral.integral_nonneg hq0.1 fun t ht =>
        wFW_nonneg (by linarith [ht.1]) (by linarith [ht.2, Real.pi_pos])
    subst h0
    linarith
  · linarith

theorem Ifw_group (hT : W.tabCheck = true) {k : ℕ} (hk : 1 ≤ k) (q : ℕ) :
    ∀ c, q + c ≤ W.Q →
      W.Ifw k q + (∑ i ∈ Finset.range c, termG k W.dl ((W.A.flatten.drop q).getD i 0)
        ((W.B.flatten.drop q).getD i 0) : Int) / 2 ^ PM ≤ W.Ifw k (q + c) := by
  intro c
  induction c with
  | zero => intro _; simp
  | succ c ih =>
    intro hc
    have h1 := ih (by omega)
    have h2 := Ifw_step hT hk (q := q + c) (by omega)
    rw [Finset.sum_range_succ]
    simp only [getD_drop'] at h1 h2 ⊢
    push_cast at h1 h2 ⊢
    rw [add_div]
    rw [show q + (c + 1) = q + c + 1 by omega]
    linarith

/-- **The row walk is sound**: every shipped floor along the walk is below `Ifw` at a piece count
`q'` whose last piece ends at or before one of the nodes passed so far (or `q' = 0`). -/
theorem fwRowGo_sound (hT : W.tabCheck = true) {k J : ℕ} (hk : 1 ≤ k) (hJ : 0 < J) :
    ∀ (fs : List Int) (cs ms : List ℕ) (prev : Int) (q : ℕ),
      fwRowGo W k J prev q fs cs ms (W.A.flatten.drop q) (W.B.flatten.drop q) = true →
      (prev : ℝ) / 2 ^ PM ≤ W.Ifw k q → q ≤ W.Q →
      ∀ (i : ℕ) (f : Int), fs[i]? = some f → ∃ q', q' ≤ W.Q ∧ (f : ℝ) / 2 ^ PM ≤ W.Ifw k q' ∧
        (q' = q ∨ ∃ j ≤ i, ∃ m, ms[j]? = some m ∧ W.pt q' ≤ m * π / J) := by
  obtain ⟨hh, hlA, hlB, -⟩ := tab_sound hT
  intro fs
  induction fs with
  | nil => intro _ _ _ _ _ _ _ i f hf; simp at hf
  | cons f fs ih =>
    intro cs ms prev q hW hprev hqQ i f' hf
    rcases cs with _ | ⟨c, cs⟩ <;> rcases ms with _ | ⟨m, ms⟩ <;> simp only [fwRowGo] at hW
    all_goals try exact absurd hW Bool.false_ne_true
    rcases hg : grp k W.dl c (W.A.flatten.drop q) (W.B.flatten.drop q) with _ | r
    · rw [hg] at hW; exact absurd hW Bool.false_ne_true
    rw [hg] at hW
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, ile_iff] at hW
    obtain ⟨⟨hf, hy⟩, hrest⟩ := hW
    obtain ⟨hcA, hcB, hr1, hr2, hsum⟩ := grp_sound c _ _ r hg
    have hqc : q + c ≤ W.Q := by rw [List.length_drop, hlA] at hcA; omega
    have hgroup := Ifw_group hT hk q c hqc
    rw [← hsum] at hgroup
    have hfI : (f : ℝ) / 2 ^ PM ≤ W.Ifw k (q + c) := by
      have := div_le_div_intM hf
      push_cast at this
      rw [add_div] at this
      linarith
    -- the last piece taken ends at or before this node
    have hnode : c = 0 ∨ W.pt (q + c) ≤ m * π / J := by
      rcases hy with h0 | hy
      · exact Or.inl h0
      · right
        have h1 : ((W.y (q + c) * J : Int) : ℝ) ≤ ((m * (piI 64).lo : Int) : ℝ) := by exact_mod_cast hy
        push_cast at h1
        have hJr : (0 : ℝ) < J := by exact_mod_cast hJ
        have hπ := (mem_piI 64).lo_le
        unfold pt
        rw [div_le_div_iff₀ (by positivity) hJr]
        have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        calc (W.y (q + c) : ℝ) * J ≤ m * ((piI 64).lo : ℝ) := h1
          _ = m * (((piI 64).lo : ℝ) / 2 ^ 64) * 2 ^ 64 := by field_simp
          _ ≤ m * π * 2 ^ 64 := by gcongr
    rcases i with _ | i
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at hf
      subst hf
      refine ⟨q + c, hqc, hfI, ?_⟩
      rcases hnode with h0 | h
      · left; omega
      · right; exact ⟨0, le_rfl, m, rfl, h⟩
    · simp only [List.getElem?_cons_succ] at hf
      rw [hr1, hr2, List.drop_drop, List.drop_drop] at hrest
      obtain ⟨q', hq'Q, hq'f, hq'⟩ := ih cs ms f (q + c) hrest hfI hqc
        i f' hf
      refine ⟨q', hq'Q, hq'f, ?_⟩
      rcases hq' with rfl | ⟨j, hj, m', hm', hpt⟩
      · rcases hnode with h0 | h
        · left; omega
        · right; exact ⟨0, Nat.zero_le _, m, rfl, h⟩
      · right; exact ⟨j + 1, by omega, m', by simpa using hm', hpt⟩

end FwG

/-- **The floors are sound**: `f_i/2^p ≤ G_E(x_i)` on the row's class. -/
theorem floors_of_fw {F : FamG} {R : RowG} {W : FwG} (hF : FamFacts F) (hR : RowFacts F R)
    (hT : W.tabCheck = true) (hW : fwRowCheck F R W = true) :
    ∀ i ≤ F.n, ∀ Ecode ∈ rowClass F.d R.k F.L,
      (R.fL.getD i 0 : ℝ) / 2 ^ PM ≤ G Ecode (F.x i) := by
  have hs := hF.shape
  have hd := FamG.three_le_d hs
  have hd2 : 2 ≤ F.d := by omega
  have hJ := FamG.J_pos hs
  unfold fwRowCheck at hW
  rw [Bool.and_eq_true, decide_eq_true_eq] at hW
  obtain ⟨hWd, hgo⟩ := hW
  obtain ⟨hh, hlA, hlB, -⟩ := FwG.tab_sound hT
  obtain ⟨-, -, -, -, hγy0, hdl, hyQ⟩ := FwG.head_facts hh
  have hk1 := hR.k_pos
  obtain ⟨-, -, hf0, -⟩ := hR.start
  obtain ⟨hx0pos, hx0γ, hγx1, -⟩ := hF.x0
  have hπ := Real.pi_pos
  have hγ0 := gamma0_pos
  have hk0 : (0 : ℝ) ≤ R.k := by positivity
  -- the base is below `k C_d(γ₀/2) = Ifw 0`
  have hbase : (((R.k : Int) * (F.Cbar.getD (F.nodes.getD 0 F.J) (0, 0)).1 : Int) : ℝ) / 2 ^ PM ≤
      W.Ifw R.k 0 := by
    unfold FwG.Ifw
    rw [if_pos rfl, hWd]
    have hm0J := FamG.nodes_le_J hs (Nat.zero_le F.n)
    have hCl := FamG.Cbar_length hs
    have hg : F.Cbar[F.nodes.getD 0 F.J]? = some (F.Cbar.getD (F.nodes.getD 0 F.J) (0, 0)) :=
      getElem?_eq_getD (0, 0) (by omega)
    have hm := hF.Cbar_mem _ _ hg
    rw [← FamG.x_def] at hm
    have hmono := capMeasure_mono hd2 ⟨hx0pos.le, FamG.x_le_pi hs (Nat.zero_le F.n)⟩
      ⟨by linarith, by linarith [gamma0_le_half_pi]⟩ hx0γ
    push_cast
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hm.lo_le.trans hmono) hk0
  have hwalk := FwG.fwRowGo_sound hT hk1 hJ (R.fL.drop 1) (R.cnt.drop 1) (F.nodes.drop 1) _ 0
    (by simpa using hgo) hbase (Nat.zero_le _)
  intro i hi Ecode hE
  obtain ⟨hcard, hunit, hsep, -⟩ := hE
  have hfw := fw_floor hd Ecode hunit hγ0 (gamma0_le_half_pi.trans (by linarith)) hsep
  rw [hcard] at hfw
  rcases Nat.eq_zero_or_pos i with rfl | hi1
  · rw [hf0]; simp only [Int.cast_zero, zero_div]; exact G_nonneg Ecode _
  have hxi : gamma0 / 2 ≤ F.x i := hγx1.trans (FamG.x_le_x hs hi1 hi)
  rcases hfi : (R.fL.drop 1)[i - 1]? with _ | f
  · have : R.fL.getD i 0 = 0 := by
      rw [List.getElem?_drop, show 1 + (i - 1) = i by omega] at hfi
      rw [List.getD_eq_getElem?_getD, hfi]; rfl
    rw [this]; simp only [Int.cast_zero, zero_div]; exact G_nonneg Ecode _
  have hfe : R.fL.getD i 0 = f := by
    rw [List.getElem?_drop, show 1 + (i - 1) = i by omega] at hfi
    rw [List.getD_eq_getElem?_getD, hfi]; rfl
  rw [hfe]
  obtain ⟨q', hq'Q, hq'f, hq'⟩ := hwalk (i - 1) f hfi
  refine hq'f.trans ?_
  -- `Ifw q' ≤ G_E(x_i)`
  have hG0 : (R.k : ℝ) * capMeasure F.d (gamma0 / 2) ≤ G Ecode (F.x i) := by
    rw [← hfw.1 (gamma0 / 2) (by linarith) le_rfl]
    exact G_mono Ecode hxi
  unfold FwG.Ifw
  rw [hWd]
  split_ifs with hq0
  · exact hG0
  · rcases hq' with rfl | ⟨j, hj, m, hm, hpt⟩
    · exact absurd rfl hq0
    have hptγ : gamma0 / 2 ≤ W.pt q' := hγy0.trans (FwG.pt_mono hdl (Nat.zero_le q'))
    have hptπ : W.pt q' < π / 2 := lt_of_le_of_lt (FwG.pt_mono hdl hq'Q) hyQ
    have h1 := hfw.2 (W.pt q') hptγ hptπ
    -- `m = nodes[j + 1]`, so `y_{q'} ≤ x_{j+1} ≤ x_i`
    rw [List.getElem?_drop] at hm
    have hjn : 1 + j ≤ F.n := by
      have := (List.getElem?_eq_some_iff.1 hm).1
      rw [FamG.nodes_length hs] at this; omega
    have hme : m = F.nodes.getD (1 + j) F.J := by
      rw [List.getD_eq_getElem?_getD, hm]; rfl
    have hxj : W.pt q' ≤ F.x (1 + j) := by
      rw [FamG.x_eq, ← hme]; exact hpt
    have hxji : F.x (1 + j) ≤ F.x i := FamG.x_le_x hs (by omega) hi
    exact h1.trans (G_mono Ecode (hxj.trans hxji))

end Sausage.AllD.DPMid
