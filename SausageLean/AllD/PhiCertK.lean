module

public import SausageLean.AllD.PhiRight
public import SausageLean.Cert1D.PhiGen

@[expose] public section

/-!
# A `d`-generic enclosure of `K_d`, and the glue shared by the per-`d` certificates of
`Φ_d > 0`

`K_d = κ_d / κ_{d−1}` obeys `K_{n+3} = (n+2)/(n+3) · K_{n+1}`, which is `K_mul_succ`
(`K_{n+2} K_{n+1} = 2π/(n+2)`) taken at `n` and `n + 1` and divided. With
`K_1 = 2` and `K_2 = π/2` this makes `K_d` an explicit rational at odd `d` and an explicit
rational times `π` at even `d` (`kWallis`, `K_eq_kWallis`), so `KgenDI p d` encloses `K_d` at
scale `2^p` for every `d ≥ 1` (`mem_KgenDI`). The certificates of `Φ_d > 0` evaluate it
once per `d` and pass a literal superset of it to the panel checker (`inclDI`,
`mem_of_inclDI`), so no panel recomputes `K_d`.

The rest is what a per-`d` certificate built on `Cert1D.checkPhiRange` needs besides the panels:
`Φ_d > 0` on `[R_*, 2π/3]` by hand at every `d ≥ 10` (`Phi_pos_head_low`, `Phi_pos_head_high`),
the start guard of the panels (`twoThirdsGuard`), an end guard whose `C_d` evaluations involve
no `π` (`endGuard`), a block of panels on integer endpoints (`phi_block_int`), and the join of two
adjacent intervals (`phi_join`).

The guards, in words: `inclDI I J` holds when `J`'s lower end is at most `I`'s and `J`'s
upper end is at least `I`'s, i.e. when `J` contains `I`; `twoThirdsGuard p Rs` holds when `3 Rs`
is at most twice the lower end of the enclosure of `π`, i.e. when `Rs / 2^p ≤ 2π/3`; `endGuard`
holds when the upper end of `∫_0^{r₀} sin^{d−2}` is at most the lower end of
`m ∫_0^{g_lo/2} sin^{d−2}` (with the cos and range checks), i.e. when `C_d(r₀) ≤ m C_d(γ₀/2)`.
-/

open Real Sausage Sausage.Cert Sausage.Cert.DI

namespace Sausage.AllD.PhiCert

/-! ### `K_d` as a Wallis product -/

/-- `(num, den)` with `K_d = num/den` at odd `d` and `K_d = (num/den) π` at even `d ≥ 2`
(the value at `d = 0` is not used). -/
def kWallis : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | 1 => (2, 1)
  | 2 => (1, 2)
  | n + 3 => ((kWallis (n + 1)).1 * (n + 2), (kWallis (n + 1)).2 * (n + 3))

theorem kWallis_den_pos : ∀ d, 0 < (kWallis d).2
  | 0 => by simp [kWallis]
  | 1 => by simp [kWallis]
  | 2 => by simp [kWallis]
  | n + 3 => by
    simp only [kWallis]
    exact Nat.mul_pos (kWallis_den_pos (n + 1)) (by omega)

theorem K_one : K 1 = 2 := by
  have h := K_mul_succ 0
  rw [K_two] at h
  have hpi := Real.pi_pos
  norm_num at h
  field_simp at h
  linarith

/-- `K_{n+3} = (n+2)/(n+3) · K_{n+1}`. -/
theorem K_add_three (n : ℕ) : K (n + 3) = ((n : ℝ) + 2) / ((n : ℝ) + 3) * K (n + 1) := by
  have h1 := K_mul_succ (n + 1)
  have h0 := K_mul_succ n
  have hK2 := K_pos (n + 2)
  push_cast at h1 h0
  rw [show n + 1 + 2 = n + 3 by ring, show n + 1 + 1 = n + 2 by ring] at h1
  have e1 : K (n + 3) = 2 * π / ((n : ℝ) + 1 + 2) / K (n + 2) := eq_div_of_mul_eq hK2.ne' h1
  have e0 : K (n + 1) = 2 * π / ((n : ℝ) + 2) / K (n + 2) :=
    eq_div_of_mul_eq hK2.ne' (by rw [mul_comm]; exact h0)
  rw [e1, e0]
  have : (n : ℝ) + 3 ≠ 0 := by positivity
  have : (n : ℝ) + 2 ≠ 0 := by positivity
  field_simp
  ring

/-- **`K_d` in closed form**, every `d ≥ 1`. -/
theorem K_eq_kWallis : ∀ d, 1 ≤ d →
    K d = ((kWallis d).1 : ℝ) / ((kWallis d).2 : ℝ) * (if d % 2 = 1 then 1 else π)
  | 0, h => absurd h (by omega)
  | 1, _ => by simp [kWallis, K_one]
  | 2, _ => by simp [kWallis, K_two]; ring
  | n + 3, _ => by
    rw [K_add_three, K_eq_kWallis (n + 1) (by omega)]
    simp only [kWallis, show (n + 3) % 2 = (n + 1) % 2 by omega]
    have h1 : (((kWallis (n + 1)).2 : ℕ) : ℝ) ≠ 0 := by
      have := kWallis_den_pos (n + 1); positivity
    push_cast
    field_simp

/-- `K_d` at scale `2^p`: the Wallis rational, times the enclosure of `π` at even `d`. -/
def KgenDI (p d : ℕ) : DI :=
  if d % 2 = 1 then ofRat p (kWallis d).1 (kWallis d).2
  else mul p (piI p) (ofRat p (kWallis d).1 (kWallis d).2)

theorem mem_KgenDI (p : ℕ) {d : ℕ} (hd : 1 ≤ d) : Mem p (KgenDI p d) (K d) := by
  have hq := mem_ofRat p ((kWallis d).1 : Int) (kWallis_den_pos d)
  push_cast at hq
  rw [K_eq_kWallis d hd]
  unfold KgenDI
  split_ifs with h
  · simpa using hq
  · rw [mul_comm]
    exact mem_mul (mem_piI p) hq

/-! ### Literal supersets -/

/-- `J ⊇ I`. -/
def inclDI (I J : DI) : Bool := ile J.lo I.lo && ile I.hi J.hi

theorem mem_of_inclDI {p : ℕ} {I J : DI} {x : ℝ} (hx : Mem p I x) (h : inclDI I J = true) :
    Mem p J x := by
  unfold inclDI at h
  simp only [Bool.and_eq_true, ile_iff] at h
  have h2p := twoPow_cast_pos p
  refine ⟨le_trans ?_ hx.1, le_trans hx.2 ?_⟩
  · exact div_le_div_of_nonneg_right (by exact_mod_cast h.1) h2p.le
  · exact div_le_div_of_nonneg_right (by exact_mod_cast h.2) h2p.le

/-! ### The head of the interval, by hand: `Φ_d > 0` on `[R_*, 2π/3]` once `d ≥ 10`

`Phi_pos_left_aux` gives `(π/4, π/2]` at every `d ≥ 4`, and regime (i) of `PhiRight.lean` gives
`[π/2, 2π/3]` at every `d` with `X_d = T_d 2^{−(d−2)/2} < 1/6` (`Phi_pos_regime_one`), which holds
from `d = 10` on (`X_10 = 0.1617`; `X_d` is non-increasing, `Xphi_anti`). So the certificates need
panels only on `[2π/3, R_max]` at `d ≥ 10`. -/

/-- `X_10 < 1/6`, from `T_10² ≤ 22/π < 64/9` (`T_sq_le`). -/
theorem Xphi_ten_lt : Xphi 10 < 1 / 6 := by
  have hT := T_pos 10
  have hsq := T_sq_le (d := 10) (by norm_num)
  have hpi := Real.pi_gt_d2
  have h2 : Real.sqrt 2 ^ 8 = 16 := by
    rw [show 8 = 2 * 4 by norm_num, pow_mul, Real.sq_sqrt (by norm_num)]; norm_num
  have hB : T 10 ^ 2 < (8 / 3) ^ 2 := by
    refine hsq.trans_lt ?_
    rw [div_lt_iff₀ (by positivity)]
    push_cast
    nlinarith
  have hTB : T 10 < 8 / 3 := lt_of_pow_lt_pow_left₀ 2 (by positivity) hB
  unfold Xphi
  rw [show 10 - 2 = 8 by norm_num, h2, div_lt_iff₀ (by positivity)]
  linarith

theorem Xphi_lt_of_ten {d : ℕ} (hd : 10 ≤ d) : Xphi d < 1 / 6 :=
  (Xphi_anti (by norm_num) hd).trans_lt Xphi_ten_lt

/-- `R_* = arccos t(2) > π/4` (`t(2) = 0.077 < √2/2`). -/
theorem quarter_pi_lt_Rstar : π / 4 < Real.arccos (tHole 2) := by
  have e : Real.arccos (√2 / 2) = π / 4 := by
    rw [← Real.cos_pi_div_four, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  have h3 : (1.7 : ℝ) < √3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : (1.4 : ℝ) < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2' : √2 < 1.5 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hq : 2 / √3 < 2 / 1.7 := div_lt_div_of_pos_left (by norm_num) (by norm_num) h3
  have hq0 : 0 < 2 / √3 := by positivity
  rw [← e]
  apply Real.arccos_lt_arccos <;> (try unfold tHole) <;> nlinarith

/-- **`Φ_d > 0` on `[R_*, 2π/3]`** at every `d ≥ 10`: `Phi_pos_left_aux` and regime (i)
(`Phi_pos_regime_one`). -/
theorem Phi_pos_head_low {d : ℕ} (hd : 10 ≤ d) {R : ℝ} (h1 : Real.arccos (tHole 2) ≤ R)
    (h2 : R ≤ 2 * π / 3) : 0 < Phi d R := by
  rcases le_total R (π / 2) with h | h
  · exact Phi_pos_left_aux (by omega) (quarter_pi_lt_Rstar.trans_le h1) h
  · exact Phi_pos_regime_one (by omega) (Xphi_lt_of_ten hd) h h2

/-- **`Φ_d > 0` on `[π/2, 2π/3]`** at every `d ≥ 10`: regime (i) (`Phi_pos_regime_one`). -/
theorem Phi_pos_head_high {d : ℕ} (hd : 10 ≤ d) {R : ℝ} (h1 : π / 2 ≤ R)
    (h2 : R ≤ 2 * π / 3) : 0 < Phi d R :=
  Phi_pos_regime_one (by omega) (Xphi_lt_of_ten hd) h1 h2

/-! ### The ends of the panel cover -/

/-- Start guard of the panels at `d ≥ 10`: `3 Rs ≤ 2 π.lo`, so `Rs / 2^p ≤ 2π/3`. -/
def twoThirdsGuard (p : ℕ) (Rs : Int) : Bool := ile (3 * Rs) (2 * (piI p).lo)

theorem twoThirdsGuard_sound {p : ℕ} {Rs : Int} (h : twoThirdsGuard p Rs = true) :
    (Rs : ℝ) / 2 ^ p ≤ 2 * π / 3 := by
  unfold twoThirdsGuard at h
  have h' : ((3 * Rs : Int) : ℝ) ≤ ((2 * (piI p).lo : Int) : ℝ) := Int.cast_le.2 ((ile_iff _ _).1 h)
  push_cast at h'
  have hpi := (mem_piI p).1
  have h2p := twoPow_cast_pos p
  rw [div_le_iff₀ h2p] at hpi ⊢
  linarith

/-- A dyadic point `g ∈ [0, π]` with `cos g ≥ 3/4` is `≤ γ₀`. -/
private lemma aux_pck_le_gamma0 {p m : ℕ} {g : Int} (h0 : 0 ≤ (g : ℝ) / 2 ^ p)
    (hπ : (g : ℝ) / 2 ^ p ≤ π) (hc : ile (3 * twoPow p) (4 * (cosC p m ⟨g, g⟩).lo) = true) :
    (g : ℝ) / 2 ^ p ≤ gamma0 := by
  have h2p := twoPow_cast_pos p
  have hm := mem_cosC (p := p) (m := m) (X := ⟨g, g⟩) (x := (g : ℝ) / 2 ^ p) ⟨le_rfl, le_rfl⟩
  have h34 : (3 : ℝ) / 4 ≤ Real.cos ((g : ℝ) / 2 ^ p) := by
    refine le_trans ?_ hm.1
    have h' : ((3 * twoPow p : Int) : ℝ) ≤ ((4 * (cosC p m ⟨g, g⟩).lo : Int) : ℝ) :=
      Int.cast_le.2 ((ile_iff _ _).1 hc)
    push_cast [twoPow_cast] at h'
    rw [le_div_iff₀ h2p]; linarith
  have := Real.arccos_le_arccos h34
  rwa [Real.arccos_cos h0 hπ] at this

/-- A dyadic point `g ∈ [0, π]` with `cos g ≤ 3/4` is `≥ γ₀`. -/
private lemma aux_pck_gamma0_le {p m : ℕ} {g : Int} (h0 : 0 ≤ (g : ℝ) / 2 ^ p)
    (hπ : (g : ℝ) / 2 ^ p ≤ π) (hc : ile (4 * (cosC p m ⟨g, g⟩).hi) (3 * twoPow p) = true) :
    gamma0 ≤ (g : ℝ) / 2 ^ p := by
  have h2p := twoPow_cast_pos p
  have hm := mem_cosC (p := p) (m := m) (X := ⟨g, g⟩) (x := (g : ℝ) / 2 ^ p) ⟨le_rfl, le_rfl⟩
  have h34 : Real.cos ((g : ℝ) / 2 ^ p) ≤ 3 / 4 := by
    refine le_trans hm.2 ?_
    have h' : ((4 * (cosC p m ⟨g, g⟩).hi : Int) : ℝ) ≤ ((3 * twoPow p : Int) : ℝ) :=
      Int.cast_le.2 ((ile_iff _ _).1 hc)
    push_cast [twoPow_cast] at h'
    rw [div_le_iff₀ h2p]; linarith
  have := Real.arccos_le_arccos h34
  rwa [Real.arccos_cos h0 hπ] at this

/-- **End guard, with no `π` inside a `C_d` argument.** At scale `2^pe`: `γ₀ ∈ [g_lo, g_hi]` by two
`cos` checks; a dyadic `r₀ ∈ [(g_hi − g_lo)/2, π]` with
`∫_0^{r₀} sin^{d−2} ≤ m ∫_0^{g_lo/2} sin^{d−2}`
(both sides by the `Jsin` recursion at dyadic points; the common factor `1/N_d` of `C_d` cancels);
and `π + g_hi/2 − r₀ ≤ B / 2^p` (`p ≤ pe`). Then `R_max(m, γ₀) ≤ B / 2^p` (`end_guard_sound`).
`Cert1D.phiEndGuards` evaluates `C_d` at `π + g_hi/2 − R_e`, where the `20`-digit enclosure of `π`
enters the `Jsin` recursion's first term and swamps `C_d(γ₀/2) ≈ 0.35^d` from `d ≈ 35` on. -/
def endGuard (pe me d mst : ℕ) (glo ghi r0 : Int) (p : ℕ) (B : Int) : Bool :=
  let cl := cosC pe me ⟨glo, glo⟩
  let ch := cosC pe me ⟨ghi, ghi⟩
  let jr := Cert1D.JsinPtK pe me 2 ⟨0, 0⟩ ⟨r0, r0⟩ (d - 2)
  let jg := Cert1D.JsinPtK pe me 2 ⟨0, 0⟩ (halve ⟨glo, glo⟩ 1) (d - 2)
  decide (p ≤ pe) && ile 0 glo && ile glo ghi && ile ghi (piI pe).lo &&
    ile (3 * twoPow pe) (4 * cl.lo) && ile (4 * ch.hi) (3 * twoPow pe) &&
    ile (ghi - glo) (2 * r0) && ile r0 (piI pe).lo &&
    ile jr.hi (mul pe (ofInt pe mst) jg).lo &&
    ile (2 * (piI pe).hi + ghi - 2 * r0) (2 * (B * twoPow (pe - p)))

theorem endGuard_sound {pe me d mst : ℕ} (hd : 2 ≤ d) {glo ghi r0 : Int} {p : ℕ} {B : Int}
    (hg : endGuard pe me d mst glo ghi r0 p B = true) :
    Rmax d mst gamma0 ≤ (B : ℝ) / 2 ^ p := by
  have h2p := twoPow_cast_pos pe
  have hpi := mem_piI pe
  unfold endGuard at hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hp, h0⟩, hlh⟩, hπ⟩, hcl⟩, hch⟩, hr1⟩, hr2⟩, hJ⟩, hB⟩ := hg
  have cast_le : ∀ {a b : Int}, ile a b = true → (a : ℝ) ≤ b := fun h =>
    by exact_mod_cast (ile_iff _ _).1 h
  have hglo0 : (0 : ℝ) ≤ (glo : ℝ) / 2 ^ pe := div_nonneg (by simpa using cast_le h0) h2p.le
  have hlh' : (glo : ℝ) / 2 ^ pe ≤ (ghi : ℝ) / 2 ^ pe :=
    div_le_div_of_nonneg_right (cast_le hlh) h2p.le
  have hghiπ : (ghi : ℝ) / 2 ^ pe ≤ π :=
    (div_le_div_of_nonneg_right (cast_le hπ) h2p.le).trans hpi.1
  have hgl := aux_pck_le_gamma0 (m := me) hglo0 (hlh'.trans hghiπ) hcl
  have hgh := aux_pck_gamma0_le (m := me) (hglo0.trans hlh') hghiπ hch
  set r : ℝ := (r0 : ℝ) / 2 ^ pe with hr
  have hr1' : ((ghi : ℝ) - glo) / 2 ^ pe ≤ 2 * r := by
    rw [hr, mul_div_assoc']
    exact div_le_div_of_nonneg_right (by have := cast_le hr1; push_cast at this; linarith) h2p.le
  have hrπ : r ≤ π := (div_le_div_of_nonneg_right (cast_le hr2) h2p.le).trans hpi.1
  have hr0 : 0 ≤ r := by
    have : (0 : ℝ) ≤ ((ghi : ℝ) - glo) / 2 ^ pe := by rw [sub_div]; linarith
    linarith
  -- the cap comparison, through `C_d = Jsin (d−2) 0 · / Jsin (d−2) 0 π`
  have hjr := Cert1D.mem_JsinPtK (p := pe) (m := me) (k := 2) (X := ⟨0, 0⟩) (Y := ⟨r0, r0⟩)
    (x := 0) (y := r) (by unfold Mem; simp) ⟨le_rfl, le_rfl⟩ (d - 2)
  have hgm : Mem pe (halve ⟨glo, glo⟩ 1) ((glo : ℝ) / 2 ^ pe / 2) := by
    have := mem_halve (p := pe) 1
      (show Mem pe ⟨glo, glo⟩ ((glo : ℝ) / 2 ^ pe) from ⟨le_rfl, le_rfl⟩)
    simpa using this
  have hjg := Cert1D.mem_JsinPtK (p := pe) (m := me) (k := 2) (X := ⟨0, 0⟩) (x := 0)
    (by unfold Mem; simp) hgm (d - 2)
  have hmst : Mem pe (ofInt pe mst) (mst : ℝ) := by simpa using mem_ofInt pe mst
  have hle := hjr.le_of_hi_le (mem_mul hmst hjg) ((ile_iff _ _).1 hJ)
  have hN := Cert1D.Jsin_pi_pos (d - 2)
  have hC : capMeasure d r ≤ mst * capMeasure d ((glo : ℝ) / 2 ^ pe / 2) := by
    rw [Cert1D.capMeasure_eq_Jsin, Cert1D.capMeasure_eq_Jsin, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hle hN.le
  -- `R_max ≤ π + g_hi/2 − r`
  have hRe := Cert1D.Rmax_le_of_bounds (m := mst) hd hgl hgh hglo0 hghiπ
    (Re := π + (ghi : ℝ) / 2 ^ pe / 2 - r)
    (by linarith) (by rw [sub_div] at hr1'; linarith)
    (by rw [show π + (ghi : ℝ) / 2 ^ pe / 2 - (π + (ghi : ℝ) / 2 ^ pe / 2 - r) = r by ring]
        exact hC)
  refine hRe.trans ?_
  -- `π + g_hi/2 − r ≤ B / 2^p`
  have hB' : (2 * ((piI pe).hi : ℝ) + ghi - 2 * r0) ≤ 2 * ((B : ℝ) * 2 ^ (pe - p)) := by
    have := cast_le hB; push_cast [twoPow_cast] at this; exact this
  have hpe : (2 : ℝ) ^ pe = 2 ^ p * 2 ^ (pe - p) := by rw [← pow_add, Nat.add_sub_cancel' hp]
  have hpihi : π ≤ ((piI pe).hi : ℝ) / 2 ^ pe := hpi.2
  have e : (B : ℝ) / 2 ^ p = (B : ℝ) * 2 ^ (pe - p) / 2 ^ pe := by
    rw [hpe]; field_simp
  rw [e, hr]
  rw [le_div_iff₀ h2p] at hpihi
  have : (π + (ghi : ℝ) / 2 ^ pe / 2 - (r0 : ℝ) / 2 ^ pe) * 2 ^ pe =
      π * 2 ^ pe + (ghi : ℝ) / 2 - r0 := by field_simp
  rw [le_div_iff₀ h2p, this]
  linarith

/-- **A block of panels on integer endpoints**: `checkPhiPanel` on every panel `i ∈ [lo, hi)` of
width `W` gives `0 < Φ_d R` on `[A, B] / 2^p`, `A = lo W`, `B = hi W` (`Cert1D.phi_block_sound`). -/
theorem phi_block_int {p m d : ℕ} (hd : 3 ≤ d) {K : DI} (hK : Mem p K (Sausage.K d))
    (hT : T d ≤ √2 ^ d) {W : Int} (hW : 0 < W) {lo hi : ℕ} (hlh : lo < hi)
    (hpan : ∀ i, lo ≤ i → i < hi →
      Cert1D.checkPhiPanel p m d K (i * W) ((i + 1) * W) = true)
    {A B : Int} (hA : (lo : Int) * W = A) (hB : (hi : Int) * W = B) :
    ∀ R : ℝ, (A : ℝ) / 2 ^ p ≤ R → R ≤ (B : ℝ) / 2 ^ p → 0 < Phi d R := by
  intro R h1 h2
  have hA' : (A : ℝ) = (lo : ℝ) * W := by rw [← hA]; push_cast; ring
  have hB' : (B : ℝ) = (hi : ℝ) * W := by rw [← hB]; push_cast; ring
  rw [hA'] at h1
  rw [hB'] at h2
  exact Cert1D.phi_block_sound hd hK hT hW hlh hpan R h1 h2

/-- Two adjacent intervals on which `Φ_d > 0`. -/
theorem phi_join {p d : ℕ} {A B C : Int}
    (h1 : ∀ R : ℝ, (A : ℝ) / 2 ^ p ≤ R → R ≤ (B : ℝ) / 2 ^ p → 0 < Phi d R)
    (h2 : ∀ R : ℝ, (B : ℝ) / 2 ^ p ≤ R → R ≤ (C : ℝ) / 2 ^ p → 0 < Phi d R) :
    ∀ R : ℝ, (A : ℝ) / 2 ^ p ≤ R → R ≤ (C : ℝ) / 2 ^ p → 0 < Phi d R := by
  intro R ha hc
  rcases le_total R ((B : ℝ) / 2 ^ p) with hb | hb
  · exact h1 R ha hb
  · exact h2 R hb hc

end Sausage.AllD.PhiCert
