module

public import SausageLean.DPMid.Data

@[expose] public section

/-!
# The Boolean gates of a generated family and row at general `d`, and the facts they give

`famCheck F` is decided once per family, `rowCheck F R` once per row (`decide +kernel`);
`famFacts_of_check` and `rowFacts_of_check` turn them into `FamFacts F` and `RowFacts F R`
(`DPMid/Data.lean`). Every lookup is guarded (`opt`): a missing entry fails.

* The grid table: `C̄[m] ∋ C_d(mπ/J)`, `cos`, `sin` at the grid points, from `sinCosTab` at scale
  `2^64` and `C_d(t) = Jsin (d−2) 0 t · (1/∫_0^π sin^{d−2})` (`jsinG`), rounded outward to `2^48`.
  The reciprocal `1/∫_0^π sin^{d−2}` is the shipped `invZ`, checked once against `jsinG` at `π`.
* The slope table `gTab[m] ≥ h sin^{d−2}(mh)/∫_0^π sin^{d−2}` for `m ≤ J/2`, so a row's `g_i`
  is one lookup.
* The start: `j_s = 0`, or `C̄(m₀ + j_s).hi ≤ k C̄(m₀).lo`; and `k C̄(m₀).hi ≤ C̄(m₀ + j_u).lo`.
-/

namespace Sausage.AllD.DPMid

open Sausage Sausage.Cert Sausage.Cert.DI Sausage.Small.DP Real Set

/-! ### The grid table -/

/-- `I` intersected with `[0, 1]` at scale `2^PM`. -/
def clamp01M (I : DI) : DI := ⟨max I.lo 0, min I.hi (twoPow PM)⟩

theorem mem_clamp01M {I : DI} {x : ℝ} (h : Mem PM I x) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    Mem PM (clamp01M I) x := by
  unfold clamp01M Mem
  have h2p := twoPow_cast_pos PM
  constructor
  · simp only
    rcases le_total I.lo 0 with hl | hl
    · rw [max_eq_right hl]; simpa using h0
    · rw [max_eq_left hl]; exact h.1
  · simp only
    rcases le_total I.hi (twoPow PM) with hl | hl
    · rw [min_eq_left hl]; exact h.2
    · rw [min_eq_right hl, twoPow_cast, div_self h2p.ne']; exact h1

/-- `∫_0^π sin^{d−2} = Jsin (d−2) 0 π` enclosed at scale `2^64` (`sin π = 0`, `cos π = −1`). -/
def zEncl (d : Nat) : DI :=
  jsinG 64 (d - 2) (piI 64) ⟨0, 0⟩ ⟨0, 0⟩ ⟨-twoPow 64, -twoPow 64⟩

theorem mem_zEncl (d : Nat) : Mem 64 (zEncl d) (Jsin (d - 2) 0 π) := by
  have h0 : Mem 64 ⟨0, 0⟩ (0 : ℝ) := by unfold Mem; simp
  apply mem_jsinG (mem_piI 64) (by rw [sin_pi]; exact h0) (by rw [sin_pi])
    (by rw [sin_pi]; simpa using h0)
  rw [cos_pi]
  have := mem_neg (mem_ofInt 64 1)
  unfold neg ofInt at this
  simp only [one_mul, isub_eq, zero_sub] at this
  push_cast at this
  exact this

/-- The per-family grid walk: `C̄[m] ∋ C_d(mπ/J)`, `cosT[m] ∋ cos(mπ/J)`, `sinT[m] ∋ sin(mπ/J)`
for `m = m₀, …`, the three lists in lockstep, ending exactly at `m = J + 1`. -/
def gridCheckG (d J : Nat) (IZ : DI) :
    Nat → List (Int × Int) → List (Int × Int) → List (Int × Int) → Bool
  | m, [], [], [] => decide (m = J + 1)
  | m, g :: gs, c :: cs, s :: ss =>
      let X := gridX 64 J m
      let SC := Fast.sinCosTab 64 X 2
      let E := clamp01M (halve (mul 64 (jsinG 64 (d - 2) X SC.1 (mul 64 SC.1 SC.1) SC.2) IZ) 16)
      let Ch := halve SC.2 16
      let Sh := halve SC.1 16
      (ile g.1 E.lo && ile E.hi g.2) && (ile c.1 Ch.lo && ile Ch.hi c.2) &&
        (ile s.1 Sh.lo && ile Sh.hi s.2) && gridCheckG d J IZ (m + 1) gs cs ss
  | _, _, _, _ => false

theorem capMeasure_eq_mul (d : ℕ) (t : ℝ) :
    capMeasure d t = Jsin (d - 2) 0 t * (1 / Jsin (d - 2) 0 π) := by
  rw [capMeasure_eq_Jsin']; ring

theorem gridCheckG_sound {d J : Nat} (hd : 2 ≤ d) (hJ : 0 < J) {IZ : DI}
    (hIZ : Mem 64 IZ (1 / Jsin (d - 2) 0 π)) :
    ∀ (m₀ : Nat) (Cb cT sT : List (Int × Int)), gridCheckG d J IZ m₀ Cb cT sT = true →
      Cb.length + m₀ = J + 1 ∧ cT.length = Cb.length ∧ sT.length = Cb.length ∧
      (∀ i g, Cb[i]? = some g → Mem PM ⟨g.1, g.2⟩ (capMeasure d (((i + m₀ : ℕ) : ℝ) * π / J))) ∧
      (∀ i c, cT[i]? = some c → Mem PM ⟨c.1, c.2⟩ (cos (((i + m₀ : ℕ) : ℝ) * π / J))) ∧
      (∀ i s, sT[i]? = some s → Mem PM ⟨s.1, s.2⟩ (sin (((i + m₀ : ℕ) : ℝ) * π / J))) := by
  intro m₀ Cb
  induction Cb generalizing m₀ with
  | nil =>
    intro cT sT h
    rcases cT with _ | ⟨c, cs⟩ <;> rcases sT with _ | ⟨s, ss⟩ <;> simp [gridCheckG] at h
    simp [h]
  | cons g gs ih =>
    intro cT sT h
    rcases cT with _ | ⟨c, cs⟩ <;> rcases sT with _ | ⟨s, ss⟩ <;> simp only [gridCheckG] at h
    all_goals try exact absurd h Bool.false_ne_true
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨hg1, hg2⟩, ⟨hc1, hc2⟩⟩, ⟨hs1, hs2⟩⟩, hrest⟩ := h
    obtain ⟨hlen, hlc, hls, hC, hco, hsi⟩ := ih (m₀ + 1) cs ss hrest
    set t : ℝ := (m₀ : ℝ) * π / J with ht
    have hX := mem_gridX 64 hJ m₀
    have hSC := Fast.mem_sinCosTab hX 2
    have hm₀J : m₀ ≤ J := by omega
    have hr0 : (0 : ℝ) ≤ t := by positivity
    have hrπ : t ≤ π := by
      rw [ht, div_le_iff₀ (by exact_mod_cast hJ)]
      nlinarith [Real.pi_pos, (by exact_mod_cast hm₀J : (m₀ : ℝ) ≤ J)]
    have hs0 : 0 ≤ sin t := sin_nonneg_of_nonneg_of_le_pi hr0 hrπ
    have hS2 : Mem 64 (mul 64 (Fast.sinCosTab 64 (gridX 64 J m₀) 2).1
        (Fast.sinCosTab 64 (gridX 64 J m₀) 2).1) (sin t ^ 2) := by
      rw [sq]; exact mem_mul hSC.1 hSC.1
    have hJs := mem_jsinG (n := d - 2) hX hSC.1 hs0 hS2 hSC.2
    have hE := mem_mul hJs hIZ
    rw [← capMeasure_eq_mul] at hE
    have hE' := mem_clamp01M (mem_halve_scale (p := PM) (k := 16) hE)
      (capMeasure_nonneg' hd hr0 hrπ) (capMeasure_le_one' hd hr0 hrπ)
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
        simpa using mem_of_ile (mem_halve_scale (p := PM) (k := 16) hSC.2) hc1 hc2
      · simp only [List.getElem?_cons_succ] at hi
        have := hco i c' hi
        rwa [show i + (m₀ + 1) = i + 1 + m₀ by omega] at this
    · intro i s' hi
      rcases i with _ | i
      · simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
        subst hi
        simpa using mem_of_ile (mem_halve_scale (p := PM) (k := 16) hSC.1) hs1 hs2
      · simp only [List.getElem?_cons_succ] at hi
        have := hsi i s' hi
        rwa [show i + (m₀ + 1) = i + 1 + m₀ by omega] at this

/-! ### The family gate -/

namespace FamG

variable (F : FamG)

/-- `invZ` as a `DI` at scale `2^64`. -/
def IZ : DI := ⟨F.invZ.1, F.invZ.2⟩

/-- `1/∫_0^π sin^{d−2}` at scale `2^PM`. -/
def IZM : DI := halve F.IZ 16

/-- `L` as an enclosure. -/
def LI : DI := ofRat PM F.Lnum F.Lden

/-- `t(L)` as an enclosure: `(2/√3 − 1)/L`. -/
def tI : DI := divPos PM (sub (divPos PM (ofInt PM 2) (sqrtNN PM (ofInt PM 3))) (ofInt PM 1)) F.LI

/-- Band `i` below `π/2` (`2 m_{i+1} ≤ J`): `bL[i] ≤ min(L/(2 cos x_i), √2, 1/sin x_{i+1})^d`;
otherwise `bL[i] ≤ 1`. -/
def bCheckAt (i : ℕ) : Bool :=
  opt F.nodes[i]? fun mi => opt F.nodes[i + 1]? fun mi1 => opt F.bL[i]? fun bi =>
    if 2 * mi1 ≤ F.J then
      opt F.cosT[mi]? fun c => opt F.sinT[mi1]? fun s =>
        let c2 := mul PM (ofInt PM 2) ⟨c.1, c.2⟩
        let r := minI (minI (divPos PM F.LI c2) (sqrtNN PM (ofInt PM 2)))
          (divPos PM (ofInt PM 1) ⟨s.1, s.2⟩)
        decide (0 < c2.lo) && decide (0 < s.1) && decide (0 ≤ r.lo) &&
          ile bi (powSq PM r 8 F.d).lo
    else ile bi (twoPow PM)

/-- `x₀`, `x₁` against `γ₀/2` and `π/2`, the conditions of `s_closed_form`, and
`sInt ≤ (L/2)^d tan^{d−1}(x₀) · (1/Z_d)/(d−1)`. -/
def x0Check : Bool :=
  opt F.nodes[0]? fun m0 => opt F.nodes[1]? fun m1 =>
    decide (1 ≤ m0) && decide (2 * m0 < F.J) && decide (2 * m1 ≤ F.J) &&
    (opt F.cosT[2 * m0]? fun c2 => opt F.cosT[2 * m1]? fun c2' => opt F.cosT[m0]? fun c =>
      opt F.sinT[m0]? fun s =>
        ile (3 * twoPow PM) (4 * c2.1) && ile (4 * c2'.2) (3 * twoPow PM) &&
        decide (0 < c.1) &&
        ile F.LI.hi (mul PM (mul PM (ofInt PM 2) (sqrtNN PM (ofInt PM 2))) ⟨c.1, c.2⟩).lo &&
        ile (mul PM F.LI ⟨s.1, s.2⟩).hi (mul PM (ofInt PM 2) ⟨c.1, c.2⟩).lo &&
        (let tn := divPos PM ⟨s.1, s.2⟩ ⟨c.1, c.2⟩
         let v := mul PM (mul PM (powSq PM (divNat F.LI 2) 8 F.d) (powSq PM tn 8 (F.d - 1)))
           (divNat F.IZM (F.d - 1))
         ile F.sInt v.lo))

/-- `i_θ`: `1 ≤ i_θ ≤ n` and `cos x_{i_θ − 1} > t(L)`. -/
def ithetaCheck : Bool :=
  decide (1 ≤ F.itheta) && decide (F.itheta ≤ F.n) &&
  decide (0 < (sqrtNN PM (ofInt PM 3)).lo) && decide (0 < F.LI.lo) &&
  (opt F.nodes[F.itheta - 1]? fun m => opt F.cosT[m]? fun c => decide (F.tI.hi < c.1))

/-- The slope table, `m = m₀, …` against `sinT` from index `m₀` in lockstep:
`gTab[m] ≥ (h/Z_d) sin^{d−2}(mh)` up to `m = J/2` (`sin ≥ 0` there, so the lower end of the
`sin` enclosure is raised to `0`). -/
def gTabWalk (d J : Nat) (IZM : DI) : Nat → List Int → List (Int × Int) → Bool
  | m, v :: vs, s :: ss =>
      ile (mul PM (mul PM (divNat (piI PM) J) IZM) (powSq PM (clamp0 ⟨s.1, s.2⟩) 8 (d - 2))).hi v &&
        gTabWalk d J IZM (m + 1) vs ss
  | m, [], _ => decide (J / 2 < m)
  | _, _, _ => false

/-- **The family gate.** -/
def famCheck : Bool :=
  F.shapeCheck && invCheck 64 (zEncl F.d) F.IZ &&
    gridCheckG F.d F.J F.IZ 0 F.Cbar F.cosT F.sinT && allIdx F.bCheckAt F.n &&
    F.x0Check && F.ithetaCheck && gTabWalk F.d F.J F.IZM 0 F.gTab F.sinT

end FamG

/-! ### The row gate -/

namespace RowG

variable (F : FamG) (R : RowG)

/-- Boole's ceiling at node `i`, the floor index, `f_i ∈ [0, 1]`, and the slope bound
`g_i ≥ gTab[top_i]` with `top_0 = min(m₀ + j_u, J/2)`, `top_i = min(M_i, J/2)`. -/
def bandCheckAt (i : ℕ) : Bool :=
  opt F.nodes[i]? fun mi => opt R.ML[i]? fun Mi => opt R.aL[i]? fun ai => opt R.fL[i]? fun fi =>
  opt R.gL[i]? fun gi => opt F.nodes[0]? fun m0 =>
    decide (mi ≤ Mi) && decide (Mi ≤ F.J) &&
    (decide (Mi = F.J) ||
      (opt F.Cbar[mi]? fun g => opt F.Cbar[Mi]? fun gM =>
        decide ((R.k : Int) * g.2 < twoPow PM) && ile ((R.k : Int) * g.2) gM.1)) &&
    decide (ai + mi ≤ F.J) &&
    (decide (ai = 0) || (opt F.Cbar[ai + mi]? fun g => ile g.2 fi)) &&
    ile 0 fi && ile fi (twoPow PM) &&
    (opt F.gTab[if i = 0 then min (m0 + R.ju) (F.J / 2) else min Mi (F.J / 2)]? fun v => ile v gi)

/-- `Δ · 2^p ≥ (j_u − j_s) |b_0| g_0 + Σ_{i=1}^{n−1} |b_{i−1} − b_i| g_i`. -/
def deltaCheck : Bool :=
  decide (F.bL.length = F.n) && decide (R.gL.length = F.n + 1) &&
  ile (((R.ju - R.js : ℕ) : Int) * |F.bL.getD 0 0| * R.gL.getD 0 0 +
    RowLit.tvSumIdx F.bL R.gL (F.n - 1)) (R.deltaHi * twoPow PM)

/-- The start: `m₀ + j_u ≤ J`, `j_s < j_u`, `f₀ = 0`, `j_s = 0` or `C̄(m₀ + j_s).hi ≤ k C̄(m₀).lo`,
`k C̄(m₀).hi ≤ C̄(m₀ + j_u).lo`, `k C̄(m₁).hi < 1`. -/
def startCheck : Bool :=
  opt F.nodes[0]? fun m0 => opt F.nodes[1]? fun m1 =>
    decide (m0 + R.ju ≤ F.J) && decide (R.js < R.ju) && decide (R.fL[0]? = some 0) &&
    (opt F.Cbar[m0]? fun g0 => opt F.Cbar[m0 + R.ju]? fun gu => opt F.Cbar[m1]? fun g1 =>
      (decide (R.js = 0) || (opt F.Cbar[m0 + R.js]? fun gj => ile gj.2 ((R.k : Int) * g0.1))) &&
        ile ((R.k : Int) * g0.2) gu.1 && decide ((R.k : Int) * g1.2 < twoPow PM))

/-- **The row gate.** -/
def rowCheck : Bool :=
  decide (1 ≤ R.k) && decide (R.ML.length = F.n + 1) && decide (R.aL.length = F.n + 1) &&
  decide (R.fL.length = F.n + 1) && R.startCheck F && allIdx (R.bandCheckAt F) (F.n + 1) &&
  R.deltaCheck F

end RowG

/-! ### Reading the family gate -/

namespace FamG

variable {F : FamG}

theorem famCheck_parts (h : F.famCheck = true) :
    F.shapeCheck = true ∧ invCheck 64 (zEncl F.d) F.IZ = true ∧
    gridCheckG F.d F.J F.IZ 0 F.Cbar F.cosT F.sinT = true ∧ (∀ i < F.n, F.bCheckAt i = true) ∧
    F.x0Check = true ∧ F.ithetaCheck = true ∧ gTabWalk F.d F.J F.IZM 0 F.gTab F.sinT = true := by
  unfold famCheck at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  exact ⟨h1, h2, h3, allIdx_sound h4, h5, h6, h7⟩

theorem Z_eq_Jsin (d : ℕ) : ∫ t in (0 : ℝ)..π, sin t ^ (d - 2) = Jsin (d - 2) 0 π :=
  integral_sin_pow_eq_Jsin _ _ _

theorem mem_IZ (h : F.famCheck = true) : Mem 64 F.IZ (1 / ∫ t in (0 : ℝ)..π, sin t ^ (F.d - 2)) := by
  rw [Z_eq_Jsin]
  exact mem_of_invCheck (mem_zEncl F.d) (famCheck_parts h).2.1

theorem mem_IZM (h : F.famCheck = true) :
    Mem PM F.IZM (1 / ∫ t in (0 : ℝ)..π, sin t ^ (F.d - 2)) :=
  mem_halve_scale (p := PM) (k := 16) (mem_IZ h)

theorem mem_LI (h : F.shapeCheck = true) : Mem PM F.LI F.L := mem_ofRat PM F.Lnum (Lden_pos h)

theorem grid_facts (h : F.famCheck = true) :
    F.cosT.length = F.J + 1 ∧ F.sinT.length = F.J + 1 ∧
    (∀ (m : ℕ) (g : Int × Int), F.Cbar[m]? = some g →
      Mem PM ⟨g.1, g.2⟩ (capMeasure F.d (m * F.h))) ∧
    (∀ (m : ℕ) (c : Int × Int), F.cosT[m]? = some c → Mem PM ⟨c.1, c.2⟩ (cos (m * F.h))) ∧
    (∀ (m : ℕ) (s : Int × Int), F.sinT[m]? = some s → Mem PM ⟨s.1, s.2⟩ (sin (m * F.h))) := by
  obtain ⟨hs, hinv, hg, -⟩ := famCheck_parts h
  have hIZ : Mem 64 F.IZ (1 / Jsin (F.d - 2) 0 π) := mem_of_invCheck (mem_zEncl F.d) hinv
  obtain ⟨hlen, hlc, hls, hC, hco, hsi⟩ := gridCheckG_sound (by have := three_le_d hs; omega)
    (J_pos hs) hIZ 0 _ _ _ hg
  have hCl := Cbar_length hs
  refine ⟨by omega, by omega, ?_, ?_, ?_⟩
  · intro m g hg; have := hC m g hg; rw [← grid_pt hs]; simp only [Nat.add_zero] at this; exact this
  · intro m c hc; have := hco m c hc; rw [← grid_pt hs]; simp only [Nat.add_zero] at this; exact this
  · intro m s hs'; have := hsi m s hs'; rw [← grid_pt hs]; simp only [Nat.add_zero] at this
    exact this

theorem mem_tI (hs : F.shapeCheck = true) (h3 : 0 < (sqrtNN PM (ofInt PM 3)).lo)
    (hL : 0 < F.LI.lo) : Mem PM F.tI (tHole F.L) := by
  unfold tI tHole
  have := mem_divPos hL (mem_sub (mem_divPos h3 (mem_ofNat PM 2) (mem_sqrtNN (mem_ofNat PM 3)))
    (mem_ofNat PM 1)) (mem_LI hs)
  push_cast at this
  exact this

theorem x0_facts (h : F.famCheck = true) :
    0 < F.x 0 ∧ F.x 0 ≤ gamma0 / 2 ∧ gamma0 / 2 ≤ F.x 1 ∧ F.x 0 < π / 2 ∧ F.x 1 ≤ π / 2 ∧
    F.L ≤ 2 * Real.sqrt 2 * cos (F.x 0) ∧ F.L * sin (F.x 0) ≤ 2 * cos (F.x 0) ∧
    (F.sInt : ℝ) / 2 ^ PM ≤
      (F.L / 2) ^ F.d * tan (F.x 0) ^ (F.d - 1) /
        ((F.d - 1 : ℕ) * ∫ t in (0 : ℝ)..π, sin t ^ (F.d - 2)) := by
  obtain ⟨hs, -, -, -, hx0, -⟩ := famCheck_parts h
  have hgrid := grid_facts h
  have hn := n_pos hs
  have hπ := Real.pi_pos
  have hhpos := h_pos hs
  unfold x0Check at hx0
  obtain ⟨m0, hm0, hx0⟩ := opt_eq_true hx0
  rw [nodes_some hs (by omega)] at hm0
  obtain rfl := Option.some.inj hm0
  obtain ⟨m1, hm1, hx0⟩ := opt_eq_true hx0
  rw [nodes_some hs hn] at hm1
  obtain rfl := Option.some.inj hm1
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hx0
  obtain ⟨⟨⟨hm01, hm0J⟩, hm1J⟩, hx0⟩ := hx0
  obtain ⟨c2, hc2, hx0⟩ := opt_eq_true hx0
  obtain ⟨c2', hc2', hx0⟩ := opt_eq_true hx0
  obtain ⟨c, hc, hx0⟩ := opt_eq_true hx0
  obtain ⟨s, hsn, hx0⟩ := opt_eq_true hx0
  simp only [Bool.and_eq_true, decide_eq_true_eq, ile_iff] at hx0
  obtain ⟨⟨⟨⟨⟨hc2lo, hc2hi⟩, hcpos⟩, hLc⟩, hLs⟩, hsI⟩ := hx0
  have hmc2 := hgrid.2.2.2.1 _ _ hc2
  have hmc2' := hgrid.2.2.2.1 _ _ hc2'
  have hmc := hgrid.2.2.2.1 _ _ hc
  have hms := hgrid.2.2.2.2 _ _ hsn
  push_cast at hmc2 hmc2' hmc hms
  rw [← x_def] at hmc hms
  have h2x0 : 2 * F.x 0 = 2 * (F.nodes.getD 0 F.J : ℝ) * F.h := by rw [x_def]; ring
  have h2x1 : 2 * F.x 1 = 2 * (F.nodes.getD 1 F.J : ℝ) * F.h := by rw [x_def]; ring
  have hx0pi : 2 * F.x 0 < π := by
    rw [h2x0, ← J_mul_h hs]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast hm0J) hhpos
  have hx1pi : 2 * F.x 1 ≤ π := by
    rw [h2x1, ← J_mul_h hs]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm1J) hhpos.le
  have hx0pos : 0 < F.x 0 := by
    rw [x_def]; exact mul_pos (by exact_mod_cast hm01) hhpos
  have hcos0 : 3 / 4 ≤ cos (2 * F.x 0) := by
    rw [h2x0]
    have := hmc2.lo_le
    have h34 : (3 / 4 : ℝ) ≤ (c2.1 : ℝ) / 2 ^ PM := by
      rw [le_div_iff₀ twoPM_pos]
      have : ((3 * twoPow PM : Int) : ℝ) ≤ ((4 * c2.1 : Int) : ℝ) := by exact_mod_cast hc2lo
      push_cast at this; rw [twoPow_cast] at this; linarith
    linarith
  have hcos1 : cos (2 * F.x 1) ≤ 3 / 4 := by
    rw [h2x1]
    have := hmc2'.le_hi
    have h34 : (c2'.2 : ℝ) / 2 ^ PM ≤ 3 / 4 := by
      rw [div_le_iff₀ twoPM_pos]
      have : ((4 * c2'.2 : Int) : ℝ) ≤ ((3 * twoPow PM : Int) : ℝ) := by exact_mod_cast hc2hi
      push_cast at this; rw [twoPow_cast] at this; linarith
    linarith
  refine ⟨hx0pos, ?_, ?_, by linarith, by linarith, ?_, ?_, ?_⟩
  · have := FamLit.le_gamma0_of_cos (by linarith) hx0pi.le hcos0; linarith
  · have := FamLit.gamma0_le_of_cos (by linarith [x_nonneg' F 1]) hx1pi hcos1; linarith
  · have hm := mem_mul (mem_mul (mem_ofNat PM 2) (mem_sqrtNN (mem_ofNat PM 2))) hmc
    have := (mem_LI hs).le_hi
    push_cast at hm
    linarith [div_le_div_intM hLc, hm.lo_le]
  · have hm1 := mem_mul (mem_LI hs) hms
    have hm2 := mem_mul (mem_ofNat PM 2) hmc
    push_cast at hm2
    linarith [div_le_div_intM hLs, hm1.le_hi, hm2.lo_le]
  · have hcpos' : 0 < (⟨c.1, c.2⟩ : DI).lo := hcpos
    have htn := mem_divPos hcpos' hms hmc
    have hv := mem_mul (mem_mul (mem_powSq (mem_divNat (p := PM) (n := 2) (by norm_num)
      (mem_LI hs)) 8 F.d) (mem_powSq htn 8 (F.d - 1))) (mem_divNat (p := PM) (n := F.d - 1)
        (by have := three_le_d hs; omega) (mem_IZM h))
    have hle := (div_le_div_intM hsI).trans hv.lo_le
    rw [tan_eq_sin_div_cos]
    have hd1 : (0 : ℝ) < ((F.d - 1 : ℕ) : ℝ) := by
      have := three_le_d hs; exact_mod_cast (by omega : 0 < F.d - 1)
    have hZ := integral_sin_pow_pos F.d
    convert hle using 1
    push_cast
    field_simp
    try ring

theorem itheta_facts (h : F.famCheck = true) :
    1 ≤ F.itheta ∧ F.itheta ≤ F.n ∧ ∀ i < F.itheta, F.x i < Real.arccos (tHole F.L) := by
  obtain ⟨hs, -, -, -, -, hi, -⟩ := famCheck_parts h
  have hgrid := grid_facts h
  unfold ithetaCheck at hi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, hL⟩, hrest⟩ := hi
  obtain ⟨m, hm, hrest⟩ := opt_eq_true hrest
  rw [nodes_some hs (by omega)] at hm
  obtain rfl := Option.some.inj hm
  obtain ⟨c, hc, hrest⟩ := opt_eq_true hrest
  simp only [decide_eq_true_eq] at hrest
  refine ⟨h1, h2, fun i hi => ?_⟩
  have hmc := hgrid.2.2.2.1 _ _ hc
  rw [← x_def] at hmc
  have htI := mem_tI hs h3 hL
  have hxi : F.x i ≤ F.x (F.itheta - 1) := x_le_x hs (by omega) (by omega)
  have hcos : tHole F.L < cos (F.x (F.itheta - 1)) := by
    have := hmc.lo_le
    have := htI.le_hi
    have : ((F.tI.hi : Int) : ℝ) / 2 ^ PM < (c.1 : ℝ) / 2 ^ PM :=
      div_lt_div_of_pos_right (by exact_mod_cast hrest) twoPM_pos
    linarith
  have ht := tHole_mem' (two_le_L hs)
  by_contra hle
  push Not at hle
  have := cos_le_cos_of_nonneg_of_le_pi (Real.arccos_nonneg _) (x_le_pi hs (by omega))
    (hle.trans hxi)
  rw [Real.cos_arccos (by linarith [ht.1]) ht.2] at this
  linarith

theorem b_le_kernel (h : F.famCheck = true) {i : ℕ} (hi : i < F.n) {t : ℝ}
    (ht : t ∈ Icc (F.x i) (F.x (i + 1))) : F.b i ≤ wKernel F.d F.L t := by
  obtain ⟨hs, -, -, hball, -⟩ := famCheck_parts h
  have hb := hball i hi
  have hgrid := grid_facts h
  have hL := two_le_L hs
  have hx0 := (x0_facts h).1
  unfold bCheckAt at hb
  obtain ⟨mi, hmi, hb⟩ := opt_eq_true hb
  rw [nodes_some hs (by omega)] at hmi
  obtain rfl := Option.some.inj hmi
  obtain ⟨mi1, hmi1, hb⟩ := opt_eq_true hb
  rw [nodes_some hs (by omega)] at hmi1
  obtain rfl := Option.some.inj hmi1
  obtain ⟨bi, hbi, hb⟩ := opt_eq_true hb
  rw [bL_some hs hi] at hbi
  obtain rfl := Option.some.inj hbi
  have hti0 : 0 ≤ t := (x_nonneg' F i).trans ht.1
  have htiπ : t ≤ π := ht.2.trans (x_le_pi hs (by omega))
  split_ifs at hb with hhalf
  · obtain ⟨c, hc, hb⟩ := opt_eq_true hb
    obtain ⟨s, hsn, hb⟩ := opt_eq_true hb
    simp only [Bool.and_eq_true, decide_eq_true_eq, ile_iff] at hb
    obtain ⟨⟨⟨hc2, hspos⟩, hr0⟩, hbi⟩ := hb
    have hmc := hgrid.2.2.2.1 _ _ hc
    have hms := hgrid.2.2.2.2 _ _ hsn
    rw [← x_def] at hmc hms
    have hxpos : 0 < F.x i := lt_of_lt_of_le hx0 (x_le_x hs (Nat.zero_le _) (by omega))
    have hx1half : F.x (i + 1) ≤ π / 2 := by
      rw [x_def, ← J_mul_h hs]
      have : (F.nodes.getD (i + 1) F.J : ℝ) ≤ F.J / 2 := by
        rw [le_div_iff₀ (by norm_num)]
        exact_mod_cast (by linarith : F.nodes.getD (i + 1) F.J * 2 ≤ F.J)
      calc (F.nodes.getD (i + 1) F.J : ℝ) * F.h ≤ F.J / 2 * F.h :=
            mul_le_mul_of_nonneg_right this (h_pos hs).le
        _ = F.J * F.h / 2 := by ring
    have hm2 := mem_mul (mem_ofNat PM 2) hmc
    push_cast at hm2
    have hspos' : 0 < (⟨s.1, s.2⟩ : DI).lo := hspos
    have hr := mem_minI (mem_minI (mem_divPos hc2 (mem_LI hs) hm2) (mem_sqrtNN (mem_ofNat PM 2)))
      (mem_divPos hspos' (mem_ofNat PM 1) hms)
    push_cast at hr
    have hrd := mem_powSq hr 8 F.d
    have hr0' : 0 ≤ min (min (F.L / (2 * cos (F.x i))) (Real.sqrt 2)) (1 / sin (F.x (i + 1))) := by
      have := hr.lo_le
      have h0 : (0 : ℝ) ≤ (((minI (minI (divPos PM F.LI (mul PM (ofInt PM 2) ⟨c.1, c.2⟩))
          (sqrtNN PM (ofInt PM 2))) (divPos PM (ofInt PM 1) ⟨s.1, s.2⟩)).lo : Int) : ℝ) / 2 ^ PM :=
        div_nonneg (by exact_mod_cast hr0) twoPM_pos.le
      linarith
    calc F.b i = (F.bL.getD i 0 : ℝ) / 2 ^ PM := rfl
      _ ≤ _ := div_le_div_intM hbi
      _ ≤ _ := hrd.lo_le
      _ ≤ wKernel F.d F.L t :=
          wKernel_band_lower hL hxpos (lt_of_lt_of_le (x_mono' hs hi) hx1half) ht.1 ht.2 hx1half
            hr0' le_rfl
  · simp only [ile_iff] at hb
    calc F.b i = (F.bL.getD i 0 : ℝ) / 2 ^ PM := rfl
      _ ≤ (twoPow PM : ℝ) / 2 ^ PM := div_le_div_intM hb
      _ = 1 := by rw [twoPow_cast]; exact div_self twoPM_pos.ne'
      _ ≤ wKernel F.d F.L t := one_le_wKernel hL hti0 htiπ

theorem gTabWalk_sound {d J : Nat} (hJ : 0 < J) {IZM : DI} (hIZM : Mem PM IZM (1 / ∫ t in (0 : ℝ)..π, sin t ^ (d - 2)))
    {sinT : List (Int × Int)}
    (hsin : ∀ (m : ℕ) (s : Int × Int), sinT[m]? = some s → Mem PM ⟨s.1, s.2⟩ (sin (m * (π / J)))) :
    ∀ (m₀ : ℕ) (gs : List Int), gTabWalk d J IZM m₀ gs (sinT.drop m₀) = true →
      ∀ m, m₀ ≤ m → m ≤ J / 2 → ∃ v : Int, gs[m - m₀]? = some v ∧
        π / J * capDensity d (m * (π / J)) ≤ (v : ℝ) / 2 ^ PM := by
  intro m₀ gs
  induction gs generalizing m₀ with
  | nil =>
    intro h m hm hmJ
    unfold gTabWalk at h
    simp only [decide_eq_true_eq] at h
    omega
  | cons v vs ih =>
    intro h m hm hmJ
    rcases hd : sinT.drop m₀ with _ | ⟨s, ss⟩
    · rw [hd] at h; simp [gTabWalk] at h
    · rw [hd] at h
      simp only [gTabWalk, Bool.and_eq_true, ile_iff] at h
      obtain ⟨hv, hrest⟩ := h
      rcases lt_or_eq_of_le hm with hlt | rfl
      · have hss : ss = sinT.drop (m₀ + 1) := by
          rw [← List.drop_drop, hd]; rfl
        rw [hss] at hrest
        obtain ⟨w, hw, hle⟩ := ih (m₀ + 1) hrest m (by omega) hmJ
        refine ⟨w, ?_, hle⟩
        rw [show m - m₀ = (m - (m₀ + 1)) + 1 by omega, List.getElem?_cons_succ]
        exact hw
      · refine ⟨v, by simp, ?_⟩
        have hsm : sinT[m₀]? = some s := by
          rw [← Nat.add_zero m₀, ← List.getElem?_drop, hd]; rfl
        have hms0 := hsin m₀ s hsm
        have hJr : (0 : ℝ) < J := by exact_mod_cast hJ
        have hsin0 : 0 ≤ sin (m₀ * (π / J)) := by
          apply sin_nonneg_of_nonneg_of_le_pi (by positivity)
          have : (m₀ : ℝ) ≤ J := by exact_mod_cast (by omega : m₀ ≤ J)
          calc (m₀ : ℝ) * (π / J) ≤ J * (π / J) :=
                mul_le_mul_of_nonneg_right this (by positivity)
            _ = π := by field_simp
        have hms := mem_clamp0 hms0 hsin0
        have hπJ := mem_divNat (p := PM) (n := J) hJ (mem_piI PM)
        have hval := mem_mul (mem_mul hπJ hIZM) (mem_powSq hms 8 (d - 2))
        unfold capDensity
        calc π / J * (sin (m₀ * (π / J)) ^ (d - 2) / ∫ t in (0 : ℝ)..π, sin t ^ (d - 2))
            = π / J * (1 / ∫ t in (0 : ℝ)..π, sin t ^ (d - 2)) * sin (m₀ * (π / J)) ^ (d - 2) := by
              ring
          _ ≤ _ := hval.le_hi
          _ ≤ (v : ℝ) / 2 ^ PM := div_le_div_intM hv

/-- **The family gate gives the facts.** -/
theorem famFacts_of_check (h : F.famCheck = true) : FamFacts F := by
  obtain ⟨hs, -, -, -, -, -, hg⟩ := famCheck_parts h
  refine ⟨hs, (grid_facts h).2.2.1, x0_facts h, itheta_facts h, fun i hi t ht => b_le_kernel h hi ht,
    ?_⟩
  intro m hm
  have hsin : ∀ (m : ℕ) (s : Int × Int), F.sinT[m]? = some s →
      Mem PM ⟨s.1, s.2⟩ (sin (m * (π / F.J))) := fun m s hs' => (grid_facts h).2.2.2.2 m s hs'
  obtain ⟨v, hv, hle⟩ := gTabWalk_sound (J_pos hs) (mem_IZM h) hsin 0 F.gTab (by simpa using hg) m
    (Nat.zero_le _) hm
  exact ⟨v, by simpa using hv, hle⟩

end FamG

/-! ### Reading the row gate -/

namespace RowG

variable {F : FamG} {R : RowG}

theorem row_parts (hR : R.rowCheck F = true) :
    1 ≤ R.k ∧ R.ML.length = F.n + 1 ∧ R.aL.length = F.n + 1 ∧ R.fL.length = F.n + 1 ∧
    R.startCheck F = true ∧ (∀ i ≤ F.n, R.bandCheckAt F i = true) ∧ R.deltaCheck F = true := by
  unfold rowCheck at hR
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hR
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hR
  exact ⟨h1, h2, h3, h4, h5, fun i hi => allIdx_sound h6 i (by omega), h7⟩

theorem gL_length (hR : R.rowCheck F = true) : R.gL.length = F.n + 1 := by
  have := (row_parts hR).2.2.2.2.2.2
  unfold deltaCheck at this
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact this.1.2

theorem band_facts (hF : F.famCheck = true) (hR : R.rowCheck F = true) {i : ℕ} (hi : i ≤ F.n) :
    F.nodes.getD i F.J ≤ R.ML.getD i F.J ∧ R.ML.getD i F.J ≤ F.J ∧
    (R.ML.getD i F.J = F.J ∨
      (R.k * capMeasure F.d (F.x i) < 1 ∧
        R.k * capMeasure F.d (F.x i) ≤ capMeasure F.d (R.ML.getD i F.J * F.h))) ∧
    R.aL.getD i 0 + F.nodes.getD i F.J ≤ F.J ∧
    (R.aL.getD i 0 = 0 ∨
      capMeasure F.d ((R.aL.getD i 0 + F.nodes.getD i F.J : ℕ) * F.h) ≤
        (R.fL.getD i 0 : ℝ) / 2 ^ PM) ∧
    (0 : ℝ) ≤ (R.fL.getD i 0 : ℝ) / 2 ^ PM ∧ (R.fL.getD i 0 : ℝ) / 2 ^ PM ≤ 1 ∧
    F.h * capDensity F.d
        ((if i = 0 then min (F.nodes.getD 0 F.J + R.ju) (F.J / 2)
          else min (R.ML.getD i F.J) (F.J / 2) : ℕ) * F.h) ≤ (R.gL.getD i 0 : ℝ) / 2 ^ PM := by
  have hFF := FamG.famFacts_of_check hF
  have hs := hFF.shape
  obtain ⟨-, hML, haL, hfL, -, hband, -⟩ := row_parts hR
  have hb := hband i hi
  have hgL := gL_length hR
  unfold bandCheckAt at hb
  obtain ⟨mi, hmi, hb⟩ := opt_eq_true hb
  rw [FamG.nodes_some hs hi] at hmi
  obtain rfl := Option.some.inj hmi
  obtain ⟨Mi, hMi, hb⟩ := opt_eq_true hb
  rw [getElem?_eq_getD F.J (by omega)] at hMi
  obtain rfl := Option.some.inj hMi
  obtain ⟨ai, hai, hb⟩ := opt_eq_true hb
  rw [getElem?_eq_getD 0 (by omega)] at hai
  obtain rfl := Option.some.inj hai
  obtain ⟨fi, hfi, hb⟩ := opt_eq_true hb
  rw [getElem?_eq_getD 0 (by omega)] at hfi
  obtain rfl := Option.some.inj hfi
  obtain ⟨gi, hgi, hb⟩ := opt_eq_true hb
  rw [getElem?_eq_getD 0 (by omega)] at hgi
  obtain rfl := Option.some.inj hgi
  obtain ⟨m0, hm0, hb⟩ := opt_eq_true hb
  rw [FamG.nodes_some hs (Nat.zero_le _)] at hm0
  obtain rfl := Option.some.inj hm0
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, ile_iff] at hb
  obtain ⟨⟨⟨⟨⟨⟨⟨hmM, hMJ⟩, hceil⟩, haJ⟩, hfloor⟩, hf0⟩, hf1⟩, hg⟩ := hb
  have hk0 : (0 : ℝ) ≤ R.k := by positivity
  refine ⟨hmM, hMJ, ?_, haJ, ?_, ?_, ?_, ?_⟩
  · rcases hceil with hMJ' | hceil
    · exact Or.inl hMJ'
    · right
      obtain ⟨g, hg0, hceil⟩ := opt_eq_true hceil
      obtain ⟨gM, hgM, hceil⟩ := opt_eq_true hceil
      simp only [Bool.and_eq_true, decide_eq_true_eq, ile_iff] at hceil
      have hm0 := hFF.Cbar_mem _ _ hg0
      have hmM' := hFF.Cbar_mem _ _ hgM
      rw [← FamG.x_def] at hm0
      have h1 : (R.k : ℝ) * capMeasure F.d (F.x i) ≤ (((R.k : Int) * g.2 : Int) : ℝ) / 2 ^ PM := by
        push_cast; rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hm0.le_hi hk0
      constructor
      · have : (((R.k : Int) * g.2 : Int) : ℝ) / 2 ^ PM < ((twoPow PM : Int) : ℝ) / 2 ^ PM :=
          div_lt_div_of_pos_right (by exact_mod_cast hceil.1) twoPM_pos
        rw [twoPow_cast, div_self twoPM_pos.ne'] at this
        linarith
      · exact h1.trans ((div_le_div_intM hceil.2).trans hmM'.lo_le)
  · rcases hfloor with ha0 | hfloor
    · exact Or.inl ha0
    · right
      obtain ⟨g, hg0, hfloor⟩ := opt_eq_true hfloor
      simp only [ile_iff] at hfloor
      have hm := hFF.Cbar_mem _ _ hg0
      exact hm.le_hi.trans (div_le_div_intM hfloor)
  · exact div_nonneg (by exact_mod_cast hf0) twoPM_pos.le
  · have := div_le_div_intM hf1; rwa [twoPow_cast, div_self twoPM_pos.ne'] at this
  · obtain ⟨v, hv, hle⟩ := opt_eq_true hg
    simp only [ile_iff] at hle
    have htop : (if i = 0 then min (F.nodes.getD 0 F.J + R.ju) (F.J / 2)
        else min (R.ML.getD i F.J) (F.J / 2)) ≤ F.J / 2 := by
      split_ifs <;> exact min_le_right _ _
    obtain ⟨w, hw, hwle⟩ := hFF.gTab _ htop
    rw [hv] at hw
    obtain rfl := Option.some.inj hw
    exact hwle.trans (div_le_div_intM hle)

theorem start_facts (hF : F.famCheck = true) (hR : R.rowCheck F = true) :
    F.nodes.getD 0 F.J + R.ju ≤ F.J ∧ R.js < R.ju ∧ R.fL.getD 0 0 = 0 ∧
    capMeasure F.d ((F.nodes.getD 0 F.J + R.js : ℕ) * F.h) ≤ R.k * capMeasure F.d (F.x 0) ∧
    R.k * capMeasure F.d (F.x 0) ≤ capMeasure F.d ((F.nodes.getD 0 F.J + R.ju : ℕ) * F.h) ∧
    R.k * capMeasure F.d (F.x 1) < 1 := by
  have hFF := FamG.famFacts_of_check hF
  have hs := hFF.shape
  obtain ⟨hk1, -, -, -, hst, -, -⟩ := row_parts hR
  have hd2 : 2 ≤ F.d := by have := FamG.three_le_d hs; omega
  unfold startCheck at hst
  obtain ⟨m0, hm0, hst⟩ := opt_eq_true hst
  rw [FamG.nodes_some hs (Nat.zero_le _)] at hm0
  obtain rfl := Option.some.inj hm0
  obtain ⟨m1, hm1, hst⟩ := opt_eq_true hst
  rw [FamG.nodes_some hs (FamG.n_pos hs)] at hm1
  obtain rfl := Option.some.inj hm1
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hst
  obtain ⟨⟨⟨hJ, hjsju⟩, hf0⟩, hst⟩ := hst
  obtain ⟨g0, hg0, hst⟩ := opt_eq_true hst
  obtain ⟨gu, hgu, hst⟩ := opt_eq_true hst
  obtain ⟨g1, hg1, hst⟩ := opt_eq_true hst
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, ile_iff] at hst
  obtain ⟨⟨hjs, hub⟩, hsmall⟩ := hst
  have hm0 := hFF.Cbar_mem _ _ hg0
  have hmu := hFF.Cbar_mem _ _ hgu
  have hm1 := hFF.Cbar_mem _ _ hg1
  rw [← FamG.x_def] at hm0 hm1
  have hk0 : (0 : ℝ) ≤ R.k := by positivity
  have hx0π : 0 ≤ F.x 0 ∧ F.x 0 ≤ π := ⟨FamG.x_nonneg' F 0, FamG.x_le_pi hs (Nat.zero_le _)⟩
  refine ⟨hJ, hjsju, ?_, ?_, ?_, ?_⟩
  · rw [List.getD_eq_getElem?_getD, hf0]; rfl
  · rcases hjs with hjs0 | hjs
    · rw [hjs0, Nat.add_zero, ← FamG.x_def]
      have hC0 := capMeasure_nonneg' hd2 hx0π.1 hx0π.2
      have hk1' : (1 : ℝ) ≤ R.k := by exact_mod_cast hk1
      nlinarith
    · obtain ⟨gj, hgj, hjs⟩ := opt_eq_true hjs
      simp only [ile_iff] at hjs
      have hmj := hFF.Cbar_mem _ _ hgj
      calc capMeasure F.d _ ≤ _ := hmj.le_hi
        _ ≤ (((R.k : Int) * g0.1 : Int) : ℝ) / 2 ^ PM := div_le_div_intM hjs
        _ = R.k * ((g0.1 : ℝ) / 2 ^ PM) := by push_cast; ring
        _ ≤ R.k * capMeasure F.d (F.x 0) := mul_le_mul_of_nonneg_left hm0.lo_le hk0
  · calc (R.k : ℝ) * capMeasure F.d (F.x 0) ≤ R.k * ((g0.2 : ℝ) / 2 ^ PM) :=
          mul_le_mul_of_nonneg_left hm0.le_hi hk0
      _ = (((R.k : Int) * g0.2 : Int) : ℝ) / 2 ^ PM := by push_cast; ring
      _ ≤ _ := div_le_div_intM hub
      _ ≤ _ := hmu.lo_le
  · calc (R.k : ℝ) * capMeasure F.d (F.x 1) ≤ R.k * ((g1.2 : ℝ) / 2 ^ PM) :=
          mul_le_mul_of_nonneg_left hm1.le_hi hk0
      _ = (((R.k : Int) * g1.2 : Int) : ℝ) / 2 ^ PM := by push_cast; ring
      _ < ((twoPow PM : Int) : ℝ) / 2 ^ PM :=
          div_lt_div_of_pos_right (by exact_mod_cast hsmall) twoPM_pos
      _ = 1 := by rw [twoPow_cast, div_self twoPM_pos.ne']

/-- **The row gate gives the facts** (and the list lengths `row_bound` reads). -/
theorem rowFacts_of_check (hF : F.famCheck = true) (hR : R.rowCheck F = true) :
    RowFacts F R ∧ R.ML.length = F.n + 1 ∧ R.aL.length = F.n + 1 := by
  obtain ⟨hk1, hML, haL, -, -, -, hdc⟩ := row_parts hR
  refine ⟨⟨hk1, fun i hi => band_facts hF hR hi, start_facts hF hR, ?_⟩, hML, haL⟩
  unfold deltaCheck at hdc
  simp only [Bool.and_eq_true, decide_eq_true_eq, ile_iff] at hdc
  exact hdc.2

end RowG

end Sausage.AllD.DPMid
