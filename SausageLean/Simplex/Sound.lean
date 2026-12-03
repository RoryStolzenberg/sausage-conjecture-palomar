module

public import SausageLean.Simplex.Arith
public import SausageLean.Simplex.Walk
public import SausageLean.Simplex.Slice
public import SausageLean.Simplex.Base

@[expose] public section

/-!
# Soundness of the certified tables

A certificate's walks succeed (`Simplex/Core.lean`, specs in `Simplex/Walk.lean`); this file turns
that into the bounds the tables claim, level by level:

* `trig_sound`: the trig table encloses `cos(mπ/M)`, `sin(mπ/M)`;
* `base_two_sound`, `base_one_sound`: the base level (`k = 1`) against `1 − C_n` and `S^0`;
* `level_upper_sound`: an upper table for `(n, k, ρ)` from a lower table for
  `(n − 1, k − 1, ρ/(1+ρ))`, by `simplexF_step` (the recursion step) and the panel bracketing
  (the panel enclosure), the running sums `A` being lower bounds for the integral up to each node;
* `level_lower_sound`: the mirror image.

Every statement quantifies over all regular families, so the induction over the levels needs no
congruence between configurations. Tables are read on their flattened form with `getD`, always
under `m ≤ M`.
-/

namespace Sausage.Simplex

open MeasureTheory Set Real Sausage.Simplex.Core
open scoped RealInnerProductSpace Real

/-! ### Table predicates -/

/-- The trig table: `cosF[m] ∋ cos(mπ/M)`, `sinF[m] ∋ sin(mπ/M)` for `m ≤ M`. -/
def TrigTab (P M : ℕ) (cosF sinF : List IV) : Prop :=
  ∀ m ≤ M, Mem P (cosF.getD m (0, 0)) (cos (m * π / M)) ∧ Mem P (sinF.getD m (0, 0)) (sin (m * π / M))

/-- An upper table for `(n, k, ρ)`: `F_ξ(cos(mπ/M)) ≤ T[m]/2^P` for every regular family. -/
def UpperTab (P M n k : ℕ) (ρ : ℝ) (T : List Int) : Prop :=
  ∀ ξ : Fin k → E n, IsRegularFam ξ ρ → ∀ m ≤ M,
    simplexF ξ (cos (m * π / M)) ≤ (T.getD m 0 : ℝ) / 2 ^ P

/-- A lower table for `(n, k, ρ)`. -/
def LowerTab (P M n k : ℕ) (ρ : ℝ) (T : List Int) : Prop :=
  ∀ ξ : Fin k → E n, IsRegularFam ξ ρ → ∀ m ≤ M,
    (T.getD m 0 : ℝ) / 2 ^ P ≤ simplexF ξ (cos (m * π / M))

theorem twoP_pos' (P : ℕ) : (0 : ℝ) < 2 ^ P := by positivity

theorem two_two_pow (P : ℕ) : (2 : ℝ) ^ (2 * P) = 2 ^ P * 2 ^ P := by rw [two_mul, pow_add]

theorem getD_drop_one {α : Type} (l : List α) (i : ℕ) (d : α) :
    (l.drop 1).getD i d = l.getD (i + 1) d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_comm]

/-- `Mem` unpacked at the scale: `I.1 ≤ x 2^P ≤ I.2`. -/
theorem Core.Mem.scaled {P : ℕ} {I : IV} {x : ℝ} (h : Mem P I x) :
    (I.1 : ℝ) ≤ x * 2 ^ P ∧ x * 2 ^ P ≤ I.2 := by
  have h2p := twoP_pos' P
  exact ⟨by rw [← div_le_iff₀ h2p]; exact h.1, by rw [← le_div_iff₀ h2p]; exact h.2⟩

/-! ### The trig table -/

theorem trigStep_sound {P : ℕ} {Ch Sh : IV} {h : ℝ} (hC : Mem P Ch (cos h)) (hS : Mem P Sh (sin h))
    {nd : Node} {c1 s1 : IV} {x : ℝ} (hc : Mem P nd.c (cos x)) (hs : Mem P nd.s (sin x))
    (hstep : trigStep P Ch Sh nd c1 s1 = true) : Mem P c1 (cos (x + h)) ∧ Mem P s1 (sin (x + h)) := by
  unfold trigStep at hstep
  simp only [Bool.and_eq_true, ile_iff] at hstep
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hstep
  have hcos := mem_ivSub (mem_ivMul hc hC) (mem_ivMul hs hS)
  have hsin := mem_ivAdd (mem_ivMul hs hC) (mem_ivMul hc hS)
  rw [cos_add, sin_add]
  have h2p := twoP_pos' P
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact (div_le_div_of_nonneg_right (by exact_mod_cast h1) h2p.le).trans hcos.1
  · exact hcos.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast h2) h2p.le)
  · exact (div_le_div_of_nonneg_right (by exact_mod_cast h3) h2p.le).trans hsin.1
  · exact hsin.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast h4) h2p.le)

/-- **The trig table is sound**: from the head (`cos 0 = 1`, `sin 0 = 0`) and the chain of
steps over the flattened table. -/
theorem trig_sound {P M : ℕ} (hM : 0 < M) {Ch Sh : IV} (hC : Mem P Ch (cos (π / M)))
    (hS : Mem P Sh (sin (π / M))) {cosF sinF : List IV}
    (hhead : trigHead P (cosF.getD 0 (0, 0)) (sinF.getD 0 (0, 0)) = true)
    (hchain : ∀ m < M, trigStep P Ch Sh ⟨m, cosF.getD m (0, 0), sinF.getD m (0, 0)⟩
      (cosF.getD (m + 1) (0, 0)) (sinF.getD (m + 1) (0, 0)) = true) :
    TrigTab P M cosF sinF := by
  intro m
  induction m with
  | zero =>
    intro _
    unfold trigHead at hhead
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hhead
    rw [hhead.1, hhead.2]
    simp only [Nat.cast_zero, zero_mul, zero_div, cos_zero, sin_zero]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [twoPow_cast]; exact (div_self (twoP_pos' P).ne').le
    · rw [twoPow_cast]; exact (div_self (twoP_pos' P).ne').ge
    · simp
    · simp
  | succ m ih =>
    intro hm
    obtain ⟨hc, hs⟩ := ih (by omega)
    have := trigStep_sound hC hS (nd := ⟨m, cosF.getD m (0, 0), sinF.getD m (0, 0)⟩) hc hs
      (hchain m (by omega))
    have hx : ((m + 1 : ℕ) : ℝ) * π / M = m * π / M + π / M := by push_cast; ring
    rw [hx]
    exact this

/-- The node at position `m` of the full trig walk from the first node is the table's node `m`. -/
theorem nodeAt_full (cosF sinF : List IV) (m : ℕ) :
    nodeAt ⟨0, cosF.getD 0 (0, 0), sinF.getD 0 (0, 0)⟩ (cosF.drop 1) (sinF.drop 1) m =
      ⟨m, cosF.getD m (0, 0), sinF.getD m (0, 0)⟩ := by
  cases m with
  | zero => rfl
  | succ i =>
    simp only [nodeAt, Nat.zero_add, List.getD_eq_getElem?_getD, List.getElem?_drop]
    rw [Nat.add_comm 1 i]

/-- **The trig table from its full walk.** -/
theorem trig_sound_of_walk {P M : ℕ} (hM : 0 < M) {Ch Sh : IV} (hC : Mem P Ch (cos (π / M)))
    (hS : Mem P Sh (sin (π / M))) {cosF sinF : List IV} (hlen : cosF.length = M + 1)
    (hhead : trigHead P (cosF.getD 0 (0, 0)) (sinF.getD 0 (0, 0)) = true) {nd0 ndEnd : Node}
    (hnd0 : nd0 = ⟨0, cosF.getD 0 (0, 0), sinF.getD 0 (0, 0)⟩)
    (hwalk : trigWalk P Ch Sh nd0 (cosF.drop 1) (sinF.drop 1) = some ndEnd) :
    TrigTab P M cosF sinF := by
  subst hnd0
  obtain ⟨-, -, hcells⟩ := trigWalk_spec P Ch Sh _ _ _ _ hwalk
  rw [List.length_drop, hlen, Nat.add_sub_cancel] at hcells
  refine trig_sound hM hC hS hhead fun m hm => ?_
  have h := hcells m hm
  rw [nodeAt_full, getD_drop_one, getD_drop_one] at h
  exact h

/-! ### The constants of a certificate, from `Cert/Dyadic` and `Cert/Fast` -/

/-- Containment of a `Cert.DI` enclosure in a literal pair transfers `Mem`. -/
theorem mem_of_DI_sub {P : ℕ} {I : IV} {J : Sausage.Cert.DI} {x : ℝ} (hJ : Sausage.Cert.DI.Mem P J x)
    (h : (ile I.1 J.lo && ile J.hi I.2) = true) : Mem P I x := by
  simp only [Bool.and_eq_true, ile_iff] at h
  have h2p := twoP_pos' P
  exact ⟨(div_le_div_of_nonneg_right (by exact_mod_cast h.1) h2p.le).trans hJ.1,
    hJ.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast h.2) h2p.le)⟩

/-- `cos(π/M)` from `cosU` on the enclosure `piI/M`. -/
theorem mem_Ch {P M : ℕ} (hM : 0 < M) {Ch : IV} (m : ℕ)
    (h : (ile Ch.1 (Sausage.Cert.Fast.cosU P (Sausage.Cert.DI.divNat (Sausage.Cert.DI.piI P) M) m).lo &&
      ile (Sausage.Cert.Fast.cosU P (Sausage.Cert.DI.divNat (Sausage.Cert.DI.piI P) M) m).hi Ch.2) = true) :
    Mem P Ch (cos (π / M)) :=
  mem_of_DI_sub (Sausage.Cert.Fast.mem_cosU (Sausage.Cert.DI.mem_divNat hM (Sausage.Cert.DI.mem_piI P)) m) h

theorem mem_Sh {P M : ℕ} (hM : 0 < M) {Sh : IV} (m : ℕ)
    (h : (ile Sh.1 (Sausage.Cert.Fast.sinU P (Sausage.Cert.DI.divNat (Sausage.Cert.DI.piI P) M) m).lo &&
      ile (Sausage.Cert.Fast.sinU P (Sausage.Cert.DI.divNat (Sausage.Cert.DI.piI P) M) m).hi Sh.2) = true) :
    Mem P Sh (sin (π / M)) :=
  mem_of_DI_sub (Sausage.Cert.Fast.mem_sinU (Sausage.Cert.DI.mem_divNat hM (Sausage.Cert.DI.mem_piI P)) m) h

/-- `1/π` from `divPos 1 piI`. -/
theorem mem_invPi {P : ℕ} {invPi : IV} (hpos : 0 < (Sausage.Cert.DI.piI P).lo)
    (h : (ile invPi.1 (Sausage.Cert.DI.divPos P (Sausage.Cert.DI.ofInt P 1) (Sausage.Cert.DI.piI P)).lo &&
      ile (Sausage.Cert.DI.divPos P (Sausage.Cert.DI.ofInt P 1) (Sausage.Cert.DI.piI P)).hi invPi.2) = true) :
    Mem P invPi (1 / π) := by
  have := Sausage.Cert.DI.mem_divPos hpos (Sausage.Cert.DI.mem_ofInt P 1) (Sausage.Cert.DI.mem_piI P)
  push_cast at this
  exact mem_of_DI_sub this h

/-- `ρ_j = 3/(4+3j)`. -/
noncomputable def rhoJ (j : ℕ) : ℝ := 3 / (4 + 3 * j)

theorem rhoJ_pos (j : ℕ) : 0 < rhoJ j := by unfold rhoJ; positivity
theorem rhoJ_lt_one (j : ℕ) : rhoJ j < 1 := by
  unfold rhoJ
  rw [div_lt_one (by positivity)]
  have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  linarith
theorem rhoJ_succ (j : ℕ) : rhoJ j / (1 + rhoJ j) = rhoJ (j + 1) := by
  unfold rhoJ
  have : (4 + 3 * (j : ℝ)) ≠ 0 := by positivity
  field_simp
  push_cast
  ring
theorem rhoJ_zero : rhoJ 0 = cos gamma0 := by
  unfold rhoJ gamma0
  rw [Real.cos_arccos (by norm_num) (by norm_num)]
  norm_num

/-- `c_j = √((1−ρ_j)/(1+ρ_j)) = √((1+3j)/(7+3j))`, from `sqrtNN` of the rational. -/
theorem mem_cj {P : ℕ} (j : ℕ) {cj : IV}
    (h : (ile cj.1 (Sausage.Cert.DI.sqrtNN P (Sausage.Cert.DI.ofRat P (1 + 3 * j) (7 + 3 * j))).lo &&
      ile (Sausage.Cert.DI.sqrtNN P (Sausage.Cert.DI.ofRat P (1 + 3 * j) (7 + 3 * j))).hi cj.2) = true) :
    Mem P cj (Real.sqrt ((1 - rhoJ j) / (1 + rhoJ j))) := by
  have hm := Sausage.Cert.DI.mem_sqrtNN (Sausage.Cert.DI.mem_ofRat P (1 + 3 * j : Int)
    (den := 7 + 3 * j) (by omega))
  have heq : (1 - rhoJ j) / (1 + rhoJ j) = ((1 + 3 * j : Int) : ℝ) / ((7 + 3 * j : ℕ) : ℝ) := by
    unfold rhoJ
    have : (4 + 3 * (j : ℝ)) ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  rw [heq]
  exact mem_of_DI_sub hm h

/-! ### Helpers on the nodes and the cotangent -/

theorem node_nonneg (M m : ℕ) : 0 ≤ (m : ℝ) * π / M := by positivity

theorem node_le_pi {M m : ℕ} (hM : 0 < M) (hm : m ≤ M) : (m : ℝ) * π / M ≤ π := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  rw [div_le_iff₀ hMr]
  have : (m : ℝ) ≤ M := by exact_mod_cast hm
  nlinarith [Real.pi_pos]

theorem node_lt_succ {M m : ℕ} (hM : 0 < M) : (m : ℝ) * π / M < ((m + 1 : ℕ) : ℝ) * π / M := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  push_cast
  apply div_lt_div_of_pos_right _ hMr
  nlinarith [Real.pi_pos]

theorem node_pos {M m : ℕ} (hM : 0 < M) (hm : 1 ≤ m) : 0 < (m : ℝ) * π / M := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have : (0 : ℝ) < m := by exact_mod_cast hm
  positivity

/-- `cot` is strictly decreasing on `(0, π)`. -/
theorem cot_lt_cot {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < π) :
    cos b / sin b < cos a / sin a := by
  have hsa : 0 < sin a := sin_pos_of_pos_of_lt_pi ha (hab.trans hb)
  have hsb : 0 < sin b := sin_pos_of_pos_of_lt_pi (ha.trans hab) hb
  have hsub : 0 < sin (b - a) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rw [sin_sub] at hsub
  rw [div_lt_iff₀ hsb, div_mul_eq_mul_div, lt_div_iff₀ hsa]
  linarith

/-- If `sin x > 0` and `0 ≤ x ≤ π` then `0 < x < π`. -/
theorem lt_pi_of_sin_pos {x : ℝ} (hx0 : 0 ≤ x) (hxπ : x ≤ π) (hs : 0 < sin x) : 0 < x ∧ x < π := by
  constructor
  · rcases hx0.lt_or_eq with h | h
    · exact h
    · rw [← h, sin_zero] at hs; exact absurd hs (lt_irrefl 0)
  · rcases hxπ.lt_or_eq with h | h
    · exact h
    · rw [h, sin_pi] at hs; exact absurd hs (lt_irrefl 0)

/-- A positive lower end of an enclosure of `sin x` gives `sin x > 0`. -/
theorem sin_pos_of_mem {P : ℕ} {sq : IV} {x : ℝ} (hs : Mem P sq (sin x)) (h1 : (1 : Int) ≤ sq.1) :
    0 < sin x := by
  have h2p := twoP_pos' P
  have : (0 : ℝ) < (sq.1 : ℝ) / 2 ^ P := by
    apply div_pos _ h2p
    exact_mod_cast (show (0 : Int) < sq.1 by omega)
  exact this.trans_le hs.1

/-! ### The lookups -/

/-- `lookupLe` certifies `cos x_r ≤ c · cos x_q / sin x_q` (and `sin x_q > 0`). -/
theorem lookupLe_sound {P : ℕ} {cj cr cq sq : IV} {c xr xq : ℝ} (hcj : Mem P cj c)
    (hcr : Mem P cr (cos xr)) (hcq : Mem P cq (cos xq)) (hsq : Mem P sq (sin xq))
    (h : lookupLe cj cr cq sq = true) : 0 < sin xq ∧ cos xr ≤ c * (cos xq / sin xq) := by
  unfold lookupLe at h
  simp only [Bool.and_eq_true, ile_iff] at h
  obtain ⟨⟨h1, h0⟩, hle⟩ := h
  have hsin := sin_pos_of_mem hsq h1
  refine ⟨hsin, ?_⟩
  obtain ⟨hS1, hS2⟩ := hsq.scaled
  obtain ⟨hR1, hR2⟩ := hcr.scaled
  obtain ⟨hJ1, hJ2⟩ := hcj.scaled
  obtain ⟨hQ1, hQ2⟩ := hcq.scaled
  have hA := le_mulNNHi (by omega : 0 ≤ sq.1) hS1 hS2 hR1 hR2
  have hB := mulNNLo_le h0 hJ1 hJ2 hQ1 hQ2
  have hle' : ((mulNNHi sq cr : Int) : ℝ) ≤ mulNNLo cj cq := by exact_mod_cast hle
  have key : sin xq * 2 ^ P * (cos xr * 2 ^ P) ≤ c * 2 ^ P * (cos xq * 2 ^ P) :=
    hA.trans (hle'.trans hB)
  have hpos : (0 : ℝ) < 2 ^ P * 2 ^ P := by positivity
  have key' : sin xq * cos xr ≤ c * cos xq := by
    have : (sin xq * cos xr) * (2 ^ P * 2 ^ P) ≤ (c * cos xq) * (2 ^ P * 2 ^ P) := by
      nlinarith [key]
    exact le_of_mul_le_mul_right this hpos
  rw [mul_div_assoc', le_div_iff₀ hsin]
  linarith

/-- `lookupGe` certifies `cos x_r ≥ c · cos x_q / sin x_q` (and `sin x_q > 0`). -/
theorem lookupGe_sound {P : ℕ} {cj cr cq sq : IV} {c xr xq : ℝ} (hcj : Mem P cj c)
    (hcr : Mem P cr (cos xr)) (hcq : Mem P cq (cos xq)) (hsq : Mem P sq (sin xq))
    (h : lookupGe cj cr cq sq = true) : 0 < sin xq ∧ c * (cos xq / sin xq) ≤ cos xr := by
  unfold lookupGe at h
  simp only [Bool.and_eq_true, ile_iff] at h
  obtain ⟨⟨h1, h0⟩, hle⟩ := h
  have hsin := sin_pos_of_mem hsq h1
  refine ⟨hsin, ?_⟩
  obtain ⟨hS1, hS2⟩ := hsq.scaled
  obtain ⟨hR1, hR2⟩ := hcr.scaled
  obtain ⟨hJ1, hJ2⟩ := hcj.scaled
  obtain ⟨hQ1, hQ2⟩ := hcq.scaled
  have hA := le_mulNNHi h0 hJ1 hJ2 hQ1 hQ2
  have hB := mulNNLo_le (by omega : 0 ≤ sq.1) hS1 hS2 hR1 hR2
  have hle' : ((mulNNHi cj cq : Int) : ℝ) ≤ mulNNLo sq cr := by exact_mod_cast hle
  have key : c * 2 ^ P * (cos xq * 2 ^ P) ≤ sin xq * 2 ^ P * (cos xr * 2 ^ P) :=
    hA.trans (hle'.trans hB)
  have hpos : (0 : ℝ) < 2 ^ P * 2 ^ P := by positivity
  have key' : c * cos xq ≤ sin xq * cos xr := by
    have : (c * cos xq) * (2 ^ P * 2 ^ P) ≤ (sin xq * cos xr) * (2 ^ P * 2 ^ P) := by
      nlinarith [key]
    exact le_of_mul_le_mul_right this hpos
  rw [mul_div_assoc', div_le_iff₀ hsin]
  linarith

/-! ### The integrand of the step -/

section integrand

variable {n k : ℕ} {ζ : Fin k → E n} {c : ℝ}

/-- `Φ(x) = F_ζ(c · cos x / sin x)`. -/
noncomputable def Phi (ζ : Fin k → E n) (c : ℝ) (x : ℝ) : ℝ :=
  simplexF ζ (c * (cos x / sin x))

theorem Phi_measurable (ζ : Fin k → E n) (c : ℝ) : Measurable (Phi ζ c) :=
  (simplexF_mono ζ).measurable.comp
    (measurable_const.mul (Real.measurable_cos.div Real.measurable_sin))

theorem Phi_nonneg (ζ : Fin k → E n) (c x : ℝ) : 0 ≤ Phi ζ c x := simplexF_nonneg _ _

theorem Phi_le_one (hn : 1 ≤ n) (ζ : Fin k → E n) (c x : ℝ) : Phi ζ c x ≤ 1 :=
  simplexF_le_one hn _ _

theorem Phi_abs_le_one (hn : 1 ≤ n) (ζ : Fin k → E n) (c : ℝ) : ∀ x, |Phi ζ c x| ≤ 1 := fun x =>
  abs_le.2 ⟨by linarith [Phi_nonneg ζ c x], Phi_le_one hn ζ c x⟩

/-- `Φ` is non-increasing on `(0, π)`. -/
theorem Phi_antitone (hc : 0 ≤ c) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < π) :
    Phi ζ c b ≤ Phi ζ c a := by
  rcases hab.lt_or_eq with h | h
  · exact simplexF_mono ζ (mul_le_mul_of_nonneg_left (cot_lt_cot ha h hb).le hc)
  · rw [h]

end integrand

/-! ### One cell -/

section cell

variable {P M capn : ℕ} {par : Par} {cosF sinF : List IV} {n k : ℕ} {ζ : Fin k → E n} {c : ℝ}

/-- The panel mass from the enclosures of `C_n` at the two ends. -/
theorem mu_bounds (hM : 0 < M) (hcapn2 : 2 ≤ capn) (hcapn13 : capn ≤ 13) {invPi : IV}
    (hpi : Mem P invPi (1 / π)) (htrig : TrigTab P M cosF sinF) {Q : ℕ} (hQ : Q < M) :
    let cap0 := capN P M capn Q invPi (cosF.getD Q (0, 0)) (sinF.getD Q (0, 0))
    let cap1 := capN P M capn (Q + 1) invPi (cosF.getD (Q + 1) (0, 0)) (sinF.getD (Q + 1) (0, 0))
    let μ := capMeasure capn (((Q + 1 : ℕ) : ℝ) * π / M) - capMeasure capn (Q * π / M)
    ((imax 0 (isub cap1.1 cap0.2) : Int) : ℝ) / 2 ^ P ≤ μ ∧ μ ≤ ((isub cap1.2 cap0.1 : Int) : ℝ) / 2 ^ P := by
  intro cap0 cap1 μ
  obtain ⟨hcQ, hsQ⟩ := htrig Q hQ.le
  obtain ⟨hcQ1, hsQ1⟩ := htrig (Q + 1) hQ
  have hcap0 := (mem_capN hcapn2 hcapn13 hM hpi hcQ hsQ).scaled
  have hcap1 := (mem_capN hcapn2 hcapn13 hM hpi hcQ1 hsQ1).scaled
  have hmono : capMeasure capn (Q * π / M) ≤ capMeasure capn (((Q + 1 : ℕ) : ℝ) * π / M) :=
    capMeasure_mono hcapn2 ⟨node_nonneg M Q, node_le_pi hM hQ.le⟩
      ⟨node_nonneg M (Q + 1), node_le_pi hM hQ⟩ (node_lt_succ hM).le
  have h2p := twoP_pos' P
  constructor
  · rw [imax_eq, isub_eq, div_le_iff₀ h2p]
    push_cast
    apply max_le
    · nlinarith
    · simp only [μ, sub_mul]
      linarith [hcap0.2, hcap1.1]
  · rw [isub_eq, le_div_iff₀ h2p]
    push_cast
    simp only [μ, sub_mul]
    linarith [hcap0.1, hcap1.2]

/-- The lower-table lookup at `r`: `max(0, Lr)/2^P ≤ Φ` on the panel `(x_Q, x_{Q+1})` when the
lookup certifies `cos x_r ≤ c cot x_{Q+1}`; `0 ≤ Φ` otherwise. -/
theorem alpha_le_Phi (hM : 0 < M) (hn1 : 1 ≤ n) (hc0 : 0 ≤ c) {cj : IV} (hcj : Mem P cj c)
    (htrig : TrigTab P M cosF sinF) {Lf : List Int}
    (hL : ∀ r ≤ M, (Lf.getD r 0 : ℝ) / 2 ^ P ≤ simplexF ζ (cos (r * π / M)))
    (hLlen : Lf.length = M + 1) {Q : ℕ} (hQ : Q < M) {r : ℕ} {Lr : Int} {cr : IV}
    (hLr : (Lf.drop r).head? = some Lr) (hcr : (cosF.drop r).head? = some cr) :
    ∀ y ∈ Ioo (Q * π / M : ℝ) (((Q + 1 : ℕ) : ℝ) * π / M),
      ((if lookupLe cj cr (cosF.getD (Q + 1) (0, 0)) (sinF.getD (Q + 1) (0, 0)) then imax 0 Lr
        else 0 : Int) : ℝ) / 2 ^ P ≤ Phi ζ c y := by
  intro y hy
  have h2p := twoP_pos' P
  split_ifs with hlook
  · -- the index `r` is in range and its entries are the table's
    have hrlen : r < Lf.length := by
      by_contra h
      push_neg at h
      rw [List.drop_eq_nil_of_le h] at hLr
      simp at hLr
    have hrM : r ≤ M := by omega
    have hLr' : Lf.getD r 0 = Lr := by
      rw [List.getD_eq_getElem?_getD, ← List.head?_drop, hLr]; rfl
    have hcr' : cosF.getD r (0, 0) = cr := by
      rw [List.getD_eq_getElem?_getD, ← List.head?_drop, hcr]; rfl
    obtain ⟨hcQ1, hsQ1⟩ := htrig (Q + 1) hQ
    have hcrm : Mem P cr (cos (r * π / M)) := hcr' ▸ (htrig r hrM).1
    obtain ⟨hsin, hle⟩ := lookupLe_sound hcj hcrm hcQ1 hsQ1 hlook
    have hx1 := lt_pi_of_sin_pos (node_nonneg M (Q + 1)) (node_le_pi hM hQ) hsin
    -- `max(0, Lr)/2^P ≤ F_ζ(cos x_r) ≤ F_ζ(c cot x_{Q+1}) = Φ(x_{Q+1}) ≤ Φ(y)`
    have h1 : ((imax 0 Lr : Int) : ℝ) / 2 ^ P ≤ simplexF ζ (cos (r * π / M)) := by
      rw [imax_eq, div_le_iff₀ h2p]
      push_cast
      apply max_le
      · exact mul_nonneg (simplexF_nonneg _ _) h2p.le
      · rw [← div_le_iff₀ h2p, ← hLr']; exact hL r hrM
    have h2 : simplexF ζ (cos (r * π / M)) ≤ Phi ζ c (((Q + 1 : ℕ) : ℝ) * π / M) :=
      simplexF_mono ζ hle
    have h3 : Phi ζ c (((Q + 1 : ℕ) : ℝ) * π / M) ≤ Phi ζ c y :=
      Phi_antitone hc0 ((node_nonneg M Q).trans_lt hy.1) hy.2.le hx1.2
    exact h1.trans (h2.trans h3)
  · simp only [Int.cast_zero, zero_div]
    exact Phi_nonneg ζ c y

/-- The upper-table lookup at `r`: `Φ ≤ min(1, Ur)/2^P` on the panel `(x_Q, x_{Q+1})` when `Q ≥ 1`
and the lookup certifies `cos x_r ≥ c cot x_Q`; `Φ ≤ 1` otherwise. -/
theorem Phi_le_beta (hM : 0 < M) (hn1 : 1 ≤ n) (hc0 : 0 ≤ c) {cj : IV} (hcj : Mem P cj c)
    (htrig : TrigTab P M cosF sinF) {Uf : List Int}
    (hU : ∀ r ≤ M, simplexF ζ (cos (r * π / M)) ≤ (Uf.getD r 0 : ℝ) / 2 ^ P)
    (hUlen : Uf.length = M + 1) {Q : ℕ} (hQ : Q < M) {r : ℕ} {Ur : Int} {cr : IV}
    (hUr : (Uf.drop r).head? = some Ur) (hcr : (cosF.drop r).head? = some cr) :
    ∀ y ∈ Ioo (Q * π / M : ℝ) (((Q + 1 : ℕ) : ℝ) * π / M),
      Phi ζ c y ≤ ((if (1 ≤ Q ∧ lookupGe cj cr (cosF.getD Q (0, 0)) (sinF.getD Q (0, 0)) = true)
        then imin (twoPow P) Ur else twoPow P : Int) : ℝ) / 2 ^ P := by
  intro y hy
  have h2p := twoP_pos' P
  split_ifs with hlook
  · obtain ⟨hQ1, hlook⟩ := hlook
    have hrlen : r < Uf.length := by
      by_contra h
      push_neg at h
      rw [List.drop_eq_nil_of_le h] at hUr
      simp at hUr
    have hrM : r ≤ M := by omega
    have hUr' : Uf.getD r 0 = Ur := by
      rw [List.getD_eq_getElem?_getD, ← List.head?_drop, hUr]; rfl
    have hcr' : cosF.getD r (0, 0) = cr := by
      rw [List.getD_eq_getElem?_getD, ← List.head?_drop, hcr]; rfl
    obtain ⟨hcQ, hsQ⟩ := htrig Q hQ.le
    have hcrm : Mem P cr (cos (r * π / M)) := hcr' ▸ (htrig r hrM).1
    obtain ⟨hsin, hge⟩ := lookupGe_sound hcj hcrm hcQ hsQ hlook
    have hxQ := lt_pi_of_sin_pos (node_nonneg M Q) (node_le_pi hM hQ.le) hsin
    have hyπ : y < π := hy.2.trans_le (node_le_pi hM hQ)
    -- `Φ(y) ≤ Φ(x_Q) = F_ζ(c cot x_Q) ≤ F_ζ(cos x_r) ≤ Ur/2^P`, and `Φ ≤ 1`
    have h1 : Phi ζ c y ≤ Phi ζ c (Q * π / M) := Phi_antitone hc0 hxQ.1 hy.1.le hyπ
    have h2 : Phi ζ c (Q * π / M) ≤ simplexF ζ (cos (r * π / M)) := simplexF_mono ζ hge
    have h3 : simplexF ζ (cos (r * π / M)) ≤ (Ur : ℝ) / 2 ^ P := hUr' ▸ hU r hrM
    rw [imin_eq, le_div_iff₀ h2p]
    push_cast
    rw [twoPow_cast]
    apply le_min
    · have := Phi_le_one hn1 ζ c y
      nlinarith
    · rw [← le_div_iff₀ h2p]
      exact h1.trans (h2.trans h3)
  · rw [twoPow_cast, div_self h2p.ne']
    exact Phi_le_one hn1 ζ c y

end cell

/-! ### The levels -/

section level

variable {P M : ℕ} {par : Par} {cosF sinF : List IV}

/-- The state before cell `Q` of the full walk from the first node (`A[0] = 0`, `r = 0`): the
form `stAt` takes on the lists `Tf.drop 1`, `Aw`, `Df`, `cosF.drop 1`, `sinF.drop 1`. -/
theorem stAt_full (par : Par) (cosF sinF : List IV) (Aw Df : List Int) (Q : ℕ) :
    stAt par ⟨⟨0, cosF.getD 0 (0, 0), sinF.getD 0 (0, 0)⟩,
        capN par.p par.M par.n 0 par.invPi (cosF.getD 0 (0, 0)) (sinF.getD 0 (0, 0)), 0, 0⟩
      Aw Df (cosF.drop 1) (sinF.drop 1) Q =
      ⟨⟨Q, cosF.getD Q (0, 0), sinF.getD Q (0, 0)⟩,
        capN par.p par.M par.n Q par.invPi (cosF.getD Q (0, 0)) (sinF.getD Q (0, 0)),
        (if Q = 0 then 0 else Aw.getD (Q - 1) 0), sumToNat (Df.take Q)⟩ := by
  cases Q with
  | zero => simp [stAt, sumToNat]
  | succ i =>
    simp only [stAt, Nat.zero_add, List.getD_eq_getElem?_getD, List.getElem?_drop,
      Nat.add_sub_cancel, if_neg (Nat.succ_ne_zero i), Nat.zero_add]
    rw [Nat.add_comm 1 i]

/-- The integral of `Φ C_n′` up to the node `Q`, split at the node. -/
theorem integral_split (hM : 0 < M) {capn n k : ℕ} (hn1 : 1 ≤ n) (ζ : Fin k → E n) (c : ℝ) (Q : ℕ) :
    ∫ y in (0 : ℝ)..((Q + 1 : ℕ) : ℝ) * π / M, Phi ζ c y * capDensity capn y =
      (∫ y in (0 : ℝ)..Q * π / M, Phi ζ c y * capDensity capn y) +
        ∫ y in (Q * π / M : ℝ)..((Q + 1 : ℕ) : ℝ) * π / M, Phi ζ c y * capDensity capn y := by
  rw [intervalIntegral.integral_add_adjacent_intervals]
  · exact intervalIntegrable_mul_capDensity (Phi_measurable ζ c) (Phi_abs_le_one hn1 ζ c) _ _
  · exact intervalIntegrable_mul_capDensity (Phi_measurable ζ c) (Phi_abs_le_one hn1 ζ c) _ _

/-- **An upper level is sound.** `(n + 1, k + 1, ρ)` from a lower table for `(n, k, ρ/(1+ρ))`:
if the head and the full walk pass, `Tf` is an upper table. -/
theorem level_upper_sound (hM : 0 < M) {n k : ℕ} (hn1 : 1 ≤ n) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hpar : par.p = P ∧ par.M = M ∧ par.n = n + 1 ∧ par.k = k + 1) (hn13 : n + 1 ≤ 13)
    (hcj : Mem P par.cj (Real.sqrt ((1 - ρ) / (1 + ρ)))) (hpi : Mem P par.invPi (1 / π))
    (htrig : TrigTab P M cosF sinF) {Lf : List Int} (hL : LowerTab P M n k (ρ / (1 + ρ)) Lf)
    (hLlen : Lf.length = M + 1) {Tf Aw Df : List Int} (hTlen : Tf.length = M + 1)
    (hhead : levelHead P true (Tf.getD 0 0) = true) {st0 stEnd : St}
    (hst0 : st0 = ⟨⟨0, cosF.getD 0 (0, 0), sinF.getD 0 (0, 0)⟩,
        capN par.p par.M par.n 0 par.invPi (cosF.getD 0 (0, 0)) (sinF.getD 0 (0, 0)), 0, 0⟩)
    (hwalk : levelWalk par true st0 (Tf.drop 1) Aw Df (cosF.drop 1) (sinF.drop 1) Lf cosF = some stEnd) :
    UpperTab P M (n + 1) (k + 1) ρ Tf := by
  obtain ⟨hpP, hpM, hpn, hpk⟩ := hpar
  subst hst0
  have h2p := twoP_pos' P
  have h22 : (0 : ℝ) < 2 ^ (2 * P) := by positivity
  have hc0 : 0 ≤ Real.sqrt ((1 - ρ) / (1 + ρ)) := Real.sqrt_nonneg _
  obtain ⟨hAlen, hDlen, -, -, -, hcells⟩ := levelWalk_spec par true _ _ _ _ _ _ _ _ _ hwalk
  rw [List.length_drop, hTlen, Nat.add_sub_cancel] at hAlen hDlen hcells
  intro ξ hξ m hm
  -- the step: the slice family `ζ` and the integral identity at every node
  obtain ⟨ζ, hζ, hstep⟩ := simplexF_step hn1 hξ hρ0 hρ1
  set c := Real.sqrt ((1 - ρ) / (1 + ρ)) with hc
  have hLζ : ∀ r ≤ M, (Lf.getD r 0 : ℝ) / 2 ^ P ≤ simplexF ζ (cos (r * π / M)) := hL ζ hζ
  -- the running sums bound the integral up to each node
  have hA : ∀ Q ≤ M, ((if Q = 0 then 0 else Aw.getD (Q - 1) 0 : Int) : ℝ) / 2 ^ (2 * P) ≤
      ∫ y in (0 : ℝ)..Q * π / M, Phi ζ c y * capDensity (n + 1) y := by
    intro Q
    induction Q with
    | zero => intro _; simp
    | succ Q ih =>
      intro hQ
      have hih := ih (by omega)
      obtain ⟨-, Lr, cr, hLr, hcr, hcell⟩ := hcells Q (by omega)
      rw [stAt_full] at hcell
      simp only [getD_drop_one] at hcell
      -- read the cell
      unfold cellOK upperCell at hcell
      simp only [if_true, Bool.and_eq_true, ile_iff, hpP, hpM, hpn, hpk] at hcell
      obtain ⟨hAineq, -⟩ := hcell
      -- the panel: `α μ⁻ ≤ ∫ Φ C′` over `(x_Q, x_{Q+1})`
      have hμ := (mu_bounds (P := P) hM (by omega) hn13 (invPi := par.invPi) hpi htrig
        (Q := Q) (by omega)).1
      have hα := alpha_le_Phi (P := P) hM hn1 hc0 hcj htrig hLζ hLlen (Q := Q) (by omega) hLr hcr
      have hbr := (panel_bracket (n := n + 1) (Phi_measurable ζ c) (Phi_abs_le_one hn1 ζ c)
        (node_nonneg M Q) (node_lt_succ hM).le (node_le_pi hM hQ) hα
        (fun y _ => Phi_le_one hn1 ζ c y)).1
      -- assemble
      rw [integral_split hM hn1 ζ c Q, if_neg (Nat.succ_ne_zero Q), Nat.add_sub_cancel]
      have hAr : ((Aw.getD Q 0 : Int) : ℝ) ≤ ((if Q = 0 then 0 else Aw.getD (Q - 1) 0 : Int) : ℝ) +
          ((if lookupLe par.cj cr (cosF.getD (Q + 1) (0, 0)) (sinF.getD (Q + 1) (0, 0)) then
            imax 0 Lr else 0 : Int) : ℝ) *
          ((imax 0 (isub (capN P M (n + 1) (Q + 1) par.invPi (cosF.getD (Q + 1) (0, 0))
            (sinF.getD (Q + 1) (0, 0))).1 (capN P M (n + 1) Q par.invPi (cosF.getD Q (0, 0))
            (sinF.getD Q (0, 0))).2) : Int) : ℝ) := by
        exact_mod_cast hAineq
      have hα0 : (0 : ℝ) ≤ ((if lookupLe par.cj cr (cosF.getD (Q + 1) (0, 0))
          (sinF.getD (Q + 1) (0, 0)) then imax 0 Lr else 0 : Int) : ℝ) := by
        split_ifs
        · rw [imax_eq]; push_cast; exact le_max_left _ _
        · simp
      have hμ0 : (0 : ℝ) ≤ ((imax 0 (isub (capN P M (n + 1) (Q + 1) par.invPi
          (cosF.getD (Q + 1) (0, 0)) (sinF.getD (Q + 1) (0, 0))).1
          (capN P M (n + 1) Q par.invPi (cosF.getD Q (0, 0)) (sinF.getD Q (0, 0))).2) : Int) : ℝ) := by
        rw [imax_eq]; push_cast; exact le_max_left _ _
      -- `α/2^P · μ⁻/2^P ≤ α/2^P · μ ≤ ∫`
      set α : ℝ := ((if lookupLe par.cj cr (cosF.getD (Q + 1) (0, 0)) (sinF.getD (Q + 1) (0, 0)) then
        imax 0 Lr else 0 : Int) : ℝ) with hαdef
      set μl : ℝ := ((imax 0 (isub (capN P M (n + 1) (Q + 1) par.invPi (cosF.getD (Q + 1) (0, 0))
        (sinF.getD (Q + 1) (0, 0))).1 (capN P M (n + 1) Q par.invPi (cosF.getD Q (0, 0))
        (sinF.getD Q (0, 0))).2) : Int) : ℝ) with hμldef
      have hprod : α / 2 ^ P * (μl / 2 ^ P) ≤
          ∫ y in (Q * π / M : ℝ)..((Q + 1 : ℕ) : ℝ) * π / M, Phi ζ c y * capDensity (n + 1) y := by
        calc α / 2 ^ P * (μl / 2 ^ P) ≤ α / 2 ^ P * (capMeasure (n + 1) (((Q + 1 : ℕ) : ℝ) * π / M) -
              capMeasure (n + 1) (Q * π / M)) :=
              mul_le_mul_of_nonneg_left hμ (div_nonneg hα0 h2p.le)
          _ ≤ _ := hbr
      calc ((Aw.getD Q 0 : Int) : ℝ) / 2 ^ (2 * P)
          ≤ (((if Q = 0 then 0 else Aw.getD (Q - 1) 0 : Int) : ℝ) + α * μl) / 2 ^ (2 * P) :=
            div_le_div_of_nonneg_right hAr h22.le
        _ = ((if Q = 0 then 0 else Aw.getD (Q - 1) 0 : Int) : ℝ) / 2 ^ (2 * P) +
            α / 2 ^ P * (μl / 2 ^ P) := by rw [two_two_pow]; field_simp
        _ ≤ _ := add_le_add hih hprod
  -- the table at the node `m`
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · unfold levelHead at hhead
    simp only [if_true, ile_iff] at hhead
    simp only [Nat.cast_zero, zero_mul, zero_div, cos_zero]
    rw [simplexF_of_one_le (by omega) hξ.1 le_rfl]
    have : ((twoPow P : Int) : ℝ) ≤ Tf.getD 0 0 := by exact_mod_cast hhead
    rw [twoPow_cast] at this
    rw [le_div_iff₀ h2p]
    linarith
  · obtain ⟨Q, rfl⟩ : ∃ Q, m = Q + 1 := ⟨m - 1, by omega⟩
    obtain ⟨-, Lr, cr, hLr, hcr, hcell⟩ := hcells Q (by omega)
    rw [stAt_full] at hcell
    simp only [getD_drop_one] at hcell
    unfold cellOK upperCell at hcell
    simp only [if_true, Bool.and_eq_true, ile_iff, hpP, hpM, hpn, hpk] at hcell
    obtain ⟨-, hTineq⟩ := hcell
    have hAQ := hA (Q + 1) hm
    rw [if_neg (Nat.succ_ne_zero Q), Nat.add_sub_cancel] at hAQ
    have hF := hstep (((Q + 1 : ℕ) : ℝ) * π / M) ⟨node_nonneg M (Q + 1), node_le_pi hM hm⟩
    rw [hF]
    -- `1 − (k+1) ∫ ≤ 1 − (k+1) A/2^{2P} ≤ T/2^P`
    set I : ℝ := ∫ y in (0 : ℝ)..((Q + 1 : ℕ) : ℝ) * π / M, Phi ζ c y * capDensity (n + 1) y
      with hI
    have hT : (2 : ℝ) ^ P * 2 ^ P - ((k : ℝ) + 1) * (Aw.getD Q 0 : ℝ) ≤
        (Tf.getD (Q + 1) 0 : ℝ) * 2 ^ P := by
      have := hTineq
      rw [isub_eq] at this
      have h' : ((twoPow (2 * P) - (k + 1 : ℕ) * Aw.getD Q 0 : Int) : ℝ) ≤
          ((Tf.getD (Q + 1) 0 * twoPow P : Int) : ℝ) := by exact_mod_cast this
      push_cast at h'
      rw [twoPow_cast, twoPow_cast, two_two_pow] at h'
      exact h'
    have hk0 : (0 : ℝ) ≤ k + 1 := by positivity
    have hAQ' : ((Aw.getD Q 0 : Int) : ℝ) ≤ 2 ^ P * 2 ^ P * I := by
      rw [div_le_iff₀ h22, two_two_pow] at hAQ; linarith
    have h1 : ((k : ℝ) + 1) * (Aw.getD Q 0 : ℝ) ≤ ((k : ℝ) + 1) * (2 ^ P * 2 ^ P * I) :=
      mul_le_mul_of_nonneg_left hAQ' hk0
    have hint : ∫ x in (0 : ℝ)..((Q + 1 : ℕ) : ℝ) * π / M,
        simplexF ζ (c * (cos x / sin x)) * capDensity (n + 1) x = I := rfl
    rw [hint, le_div_iff₀ h2p]
    have h2 : (2 : ℝ) ^ P * ((1 - ((k : ℝ) + 1) * I) * 2 ^ P) ≤ 2 ^ P * Tf.getD (Q + 1) 0 := by
      nlinarith [hT, h1]
    push_cast
    exact le_of_mul_le_mul_left h2 h2p


/-- **A lower level is sound.** `(n + 1, k + 1, ρ)` from an upper table for `(n, k, ρ/(1+ρ))`:
if the head and the full walk pass, `Tf` is a lower table. -/
theorem level_lower_sound (hM : 0 < M) {n k : ℕ} (hn1 : 1 ≤ n) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hpar : par.p = P ∧ par.M = M ∧ par.n = n + 1 ∧ par.k = k + 1) (hn13 : n + 1 ≤ 13)
    (hcj : Mem P par.cj (Real.sqrt ((1 - ρ) / (1 + ρ)))) (hpi : Mem P par.invPi (1 / π))
    (htrig : TrigTab P M cosF sinF) {Uf : List Int} (hU : UpperTab P M n k (ρ / (1 + ρ)) Uf)
    (hUlen : Uf.length = M + 1) {Tf Bw Df : List Int} (hTlen : Tf.length = M + 1)
    (hhead : levelHead P false (Tf.getD 0 0) = true) {st0 stEnd : St}
    (hst0 : st0 = ⟨⟨0, cosF.getD 0 (0, 0), sinF.getD 0 (0, 0)⟩,
        capN par.p par.M par.n 0 par.invPi (cosF.getD 0 (0, 0)) (sinF.getD 0 (0, 0)), 0, 0⟩)
    (hwalk : levelWalk par false st0 (Tf.drop 1) Bw Df (cosF.drop 1) (sinF.drop 1) Uf cosF = some stEnd) :
    LowerTab P M (n + 1) (k + 1) ρ Tf := by
  obtain ⟨hpP, hpM, hpn, hpk⟩ := hpar
  subst hst0
  have h2p := twoP_pos' P
  have h22 : (0 : ℝ) < 2 ^ (2 * P) := by positivity
  have hc0 : 0 ≤ Real.sqrt ((1 - ρ) / (1 + ρ)) := Real.sqrt_nonneg _
  obtain ⟨hBlen, hDlen, -, -, -, hcells⟩ := levelWalk_spec par false _ _ _ _ _ _ _ _ _ hwalk
  rw [List.length_drop, hTlen, Nat.add_sub_cancel] at hBlen hDlen hcells
  intro ξ hξ m hm
  obtain ⟨ζ, hζ, hstep⟩ := simplexF_step hn1 hξ hρ0 hρ1
  set c := Real.sqrt ((1 - ρ) / (1 + ρ)) with hc
  have hUζ : ∀ r ≤ M, simplexF ζ (cos (r * π / M)) ≤ (Uf.getD r 0 : ℝ) / 2 ^ P := hU ζ hζ
  -- the running sums dominate the integral up to each node
  have hB : ∀ Q ≤ M, ∫ y in (0 : ℝ)..Q * π / M, Phi ζ c y * capDensity (n + 1) y ≤
      ((if Q = 0 then 0 else Bw.getD (Q - 1) 0 : Int) : ℝ) / 2 ^ (2 * P) := by
    intro Q
    induction Q with
    | zero => intro _; simp
    | succ Q ih =>
      intro hQ
      have hih := ih (by omega)
      obtain ⟨-, Ur, cr, hUr, hcr, hcell⟩ := hcells Q (by omega)
      rw [stAt_full] at hcell
      simp only [getD_drop_one] at hcell
      unfold cellOK lowerCell at hcell
      simp only [Bool.false_eq_true, if_false, Bool.and_eq_true, decide_eq_true_eq, ile_iff, hpP,
        hpM, hpn, hpk] at hcell
      obtain ⟨hBineq, -⟩ := hcell
      have hμ := (mu_bounds (P := P) hM (by omega) hn13 (invPi := par.invPi) hpi htrig
        (Q := Q) (by omega)).2
      have hβ := Phi_le_beta (P := P) hM hn1 hc0 hcj htrig hUζ hUlen (Q := Q) (by omega) hUr hcr
      have hbr := (panel_bracket (n := n + 1) (Phi_measurable ζ c) (Phi_abs_le_one hn1 ζ c)
        (node_nonneg M Q) (node_lt_succ hM).le (node_le_pi hM hQ)
        (fun y _ => Phi_nonneg ζ c y) hβ).2
      rw [integral_split hM hn1 ζ c Q, if_neg (Nat.succ_ne_zero Q), Nat.add_sub_cancel]
      have hBr : ((if Q = 0 then 0 else Bw.getD (Q - 1) 0 : Int) : ℝ) +
          ((if (1 ≤ Q ∧ lookupGe par.cj cr (cosF.getD Q (0, 0)) (sinF.getD Q (0, 0)) = true) then
            imin (twoPow P) Ur else twoPow P : Int) : ℝ) *
          ((isub (capN P M (n + 1) (Q + 1) par.invPi (cosF.getD (Q + 1) (0, 0))
            (sinF.getD (Q + 1) (0, 0))).2 (capN P M (n + 1) Q par.invPi (cosF.getD Q (0, 0))
            (sinF.getD Q (0, 0))).1 : Int) : ℝ) ≤ ((Bw.getD Q 0 : Int) : ℝ) := by
        exact_mod_cast hBineq
      set β : ℝ := ((if (1 ≤ Q ∧ lookupGe par.cj cr (cosF.getD Q (0, 0))
        (sinF.getD Q (0, 0)) = true) then imin (twoPow P) Ur else twoPow P : Int) : ℝ) with hβdef
      set μh : ℝ := ((isub (capN P M (n + 1) (Q + 1) par.invPi (cosF.getD (Q + 1) (0, 0))
        (sinF.getD (Q + 1) (0, 0))).2 (capN P M (n + 1) Q par.invPi (cosF.getD Q (0, 0))
        (sinF.getD Q (0, 0))).1 : Int) : ℝ) with hμhdef
      have hβ0 : 0 ≤ β := by
        have := hβ (Q * π / M + (((Q + 1 : ℕ) : ℝ) * π / M - Q * π / M) / 2)
          ⟨by linarith [node_lt_succ (M := M) (m := Q) hM], by linarith [node_lt_succ (M := M) (m := Q) hM]⟩
        have h0 := Phi_nonneg ζ c (Q * π / M + (((Q + 1 : ℕ) : ℝ) * π / M - Q * π / M) / 2)
        have := h0.trans this
        rwa [div_nonneg_iff] at this |> fun h => by
          rcases h with h | h
          · exact h.1
          · linarith [h.2, h2p]
      have hprod : ∫ y in (Q * π / M : ℝ)..((Q + 1 : ℕ) : ℝ) * π / M,
          Phi ζ c y * capDensity (n + 1) y ≤ β / 2 ^ P * (μh / 2 ^ P) := by
        calc _ ≤ β / 2 ^ P * (capMeasure (n + 1) (((Q + 1 : ℕ) : ℝ) * π / M) -
              capMeasure (n + 1) (Q * π / M)) := hbr
          _ ≤ β / 2 ^ P * (μh / 2 ^ P) := mul_le_mul_of_nonneg_left hμ (div_nonneg hβ0 h2p.le)
      calc _ ≤ ((if Q = 0 then 0 else Bw.getD (Q - 1) 0 : Int) : ℝ) / 2 ^ (2 * P) +
            β / 2 ^ P * (μh / 2 ^ P) := add_le_add hih hprod
        _ = (((if Q = 0 then 0 else Bw.getD (Q - 1) 0 : Int) : ℝ) + β * μh) / 2 ^ (2 * P) := by
            rw [two_two_pow]; field_simp
        _ ≤ ((Bw.getD Q 0 : Int) : ℝ) / 2 ^ (2 * P) := div_le_div_of_nonneg_right hBr h22.le
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · unfold levelHead at hhead
    simp only [Bool.false_eq_true, if_false, ile_iff] at hhead
    simp only [Nat.cast_zero, zero_mul, zero_div, cos_zero]
    rw [simplexF_of_one_le (by omega) hξ.1 le_rfl]
    have : (Tf.getD 0 0 : ℝ) ≤ ((twoPow P : Int) : ℝ) := by exact_mod_cast hhead
    rw [twoPow_cast] at this
    rw [div_le_iff₀ h2p]
    linarith
  · obtain ⟨Q, rfl⟩ : ∃ Q, m = Q + 1 := ⟨m - 1, by omega⟩
    obtain ⟨-, Ur, cr, hUr, hcr, hcell⟩ := hcells Q (by omega)
    rw [stAt_full] at hcell
    simp only [getD_drop_one] at hcell
    unfold cellOK lowerCell at hcell
    simp only [Bool.false_eq_true, if_false, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      ile_iff, hpP, hpM, hpn, hpk] at hcell
    obtain ⟨-, hTineq⟩ := hcell
    have hBQ := hB (Q + 1) hm
    rw [if_neg (Nat.succ_ne_zero Q), Nat.add_sub_cancel] at hBQ
    have hF := hstep (((Q + 1 : ℕ) : ℝ) * π / M) ⟨node_nonneg M (Q + 1), node_le_pi hM hm⟩
    rw [hF]
    set I : ℝ := ∫ y in (0 : ℝ)..((Q + 1 : ℕ) : ℝ) * π / M, Phi ζ c y * capDensity (n + 1) y
      with hI
    have hint : ∫ x in (0 : ℝ)..((Q + 1 : ℕ) : ℝ) * π / M,
        simplexF ζ (c * (cos x / sin x)) * capDensity (n + 1) x = I := rfl
    rw [hint]
    have hk0 : (0 : ℝ) ≤ k + 1 := by positivity
    have hIB : 2 ^ P * 2 ^ P * I ≤ ((Bw.getD Q 0 : Int) : ℝ) := by
      rw [le_div_iff₀ h22, two_two_pow] at hBQ; linarith
    have h1 : ((k : ℝ) + 1) * (2 ^ P * 2 ^ P * I) ≤ ((k : ℝ) + 1) * (Bw.getD Q 0 : ℝ) :=
      mul_le_mul_of_nonneg_left hIB hk0
    rcases hTineq with hT0 | hT
    · -- `T ≤ 0 ≤ F`
      have : (Tf.getD (Q + 1) 0 : ℝ) ≤ 0 := by exact_mod_cast hT0
      have hF0 : 0 ≤ 1 - ((k : ℝ) + 1) * I := by
        have h := simplexF_nonneg ξ (cos (((Q + 1 : ℕ) : ℝ) * π / M))
        rw [hF, hint] at h
        push_cast at h
        exact h
      calc (Tf.getD (Q + 1) 0 : ℝ) / 2 ^ P ≤ 0 := div_nonpos_of_nonpos_of_nonneg this h2p.le
        _ ≤ _ := by push_cast; exact hF0
    · have hT' : (Tf.getD (Q + 1) 0 : ℝ) * 2 ^ P ≤ 2 ^ P * 2 ^ P - ((k : ℝ) + 1) * (Bw.getD Q 0 : ℝ) := by
        have h' : ((Tf.getD (Q + 1) 0 * twoPow P : Int) : ℝ) ≤
            ((twoPow (2 * P) - (k + 1 : ℕ) * Bw.getD Q 0 : Int) : ℝ) := by
          rw [← isub_eq]; exact_mod_cast hT
        push_cast at h'
        rw [twoPow_cast, twoPow_cast, two_two_pow] at h'
        exact h'
      rw [div_le_iff₀ h2p]
      have h2 : (2 : ℝ) ^ P * Tf.getD (Q + 1) 0 ≤ 2 ^ P * ((1 - ((k : ℝ) + 1) * I) * 2 ^ P) := by
        nlinarith [hT', h1]
      push_cast
      exact le_of_mul_le_mul_left h2 h2p

/-! ### The base levels -/

/-- **The base level `k = 1`, `n ≥ 2`**: `T` against `1 − C_n(x_m)`, both sides. -/
theorem base_two_sound (hM : 0 < M) {n : ℕ} (hn2 : 2 ≤ n) (hn13 : n ≤ 13) {invPi : IV}
    (hpi : Mem P invPi (1 / π)) (htrig : TrigTab P M cosF sinF) (upper : Bool) {Tf : List Int}
    (hTlen : Tf.length = M + 1) {mEnd : ℕ}
    (hwalk : baseWalk P M n invPi upper 0 Tf cosF sinF = some mEnd) :
    (upper = true → UpperTab P M n 1 ρ' Tf) ∧ (upper = false → LowerTab P M n 1 ρ' Tf) := by
  obtain ⟨-, -, -, hcells⟩ := baseWalk_spec P M n invPi upper 0 Tf cosF sinF mEnd hwalk
  rw [hTlen] at hcells
  have h2p := twoP_pos' P
  have key : ∀ (ξ : Fin 1 → E n), IsRegularFam ξ ρ' → ∀ m ≤ M,
      simplexF ξ (cos (m * π / M)) = 1 - capMeasure n (m * π / M) := by
    intro ξ hξ m hm
    rw [simplexF_one hn2 hξ.1 (neg_one_le_cos _) (cos_le_one _),
      Real.arccos_cos (node_nonneg M m) (node_le_pi hM hm)]
  constructor
  · rintro rfl ξ hξ m hm
    have hc := hcells m (by omega)
    obtain ⟨hcm, hsm⟩ := htrig m hm
    have hcap := (mem_capN hn2 hn13 hM hpi hcm hsm).scaled
    unfold baseOK at hc
    simp only [if_true, ile_iff, Nat.zero_add] at hc
    rw [key ξ hξ m hm, le_div_iff₀ h2p]
    have h' : ((twoPow P - (capN P M n m invPi (cosF.getD m (0, 0)) (sinF.getD m (0, 0))).1 : Int) : ℝ)
        ≤ Tf.getD m 0 := by rw [← isub_eq]; exact_mod_cast hc
    push_cast at h'
    rw [twoPow_cast] at h'
    linarith [hcap.1]
  · rintro rfl ξ hξ m hm
    have hc := hcells m (by omega)
    obtain ⟨hcm, hsm⟩ := htrig m hm
    have hcap := (mem_capN hn2 hn13 hM hpi hcm hsm).scaled
    unfold baseOK at hc
    simp only [Bool.false_eq_true, if_false, ile_iff, Nat.zero_add] at hc
    rw [key ξ hξ m hm, div_le_iff₀ h2p]
    have h' : (Tf.getD m 0 : ℝ) ≤
        ((twoPow P - (capN P M n m invPi (cosF.getD m (0, 0)) (sinF.getD m (0, 0))).2 : Int) : ℝ) := by
      rw [← isub_eq]; exact_mod_cast hc
    push_cast at h'
    rw [twoPow_cast] at h'
    linarith [hcap.2]

/-- **The base level in `S^0`** (`n = 1`, `k = 1`): `1` at the node `0`, `1/2` beyond. -/
theorem base_one_sound (hM : 0 < M) (hP : 1 ≤ P) (upper : Bool) {Tf : List Int}
    (hTlen : Tf.length = M + 1) {mEnd : ℕ} (hwalk : baseWalkOne P upper 0 Tf = some mEnd) :
    (upper = true → UpperTab P M 1 1 ρ' Tf) ∧ (upper = false → LowerTab P M 1 1 ρ' Tf) := by
  obtain ⟨-, hcells⟩ := baseWalkOne_spec P upper 0 Tf mEnd hwalk
  rw [hTlen] at hcells
  have h2p := twoP_pos' P
  have hhalf : ((twoPow (P - 1) : Int) : ℝ) / 2 ^ P = 1 / 2 := by
    rw [twoPow_cast]
    obtain ⟨P', rfl⟩ : ∃ P', P = P' + 1 := ⟨P - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ]
    field_simp
  have key : ∀ (ξ : Fin 1 → E 1), IsRegularFam ξ ρ' → ∀ m ≤ M,
      simplexF ξ (cos (m * π / M)) = if m = 0 then 1 else 1 / 2 := by
    intro ξ hξ m hm
    split_ifs with h0
    · subst h0
      simp only [Nat.cast_zero, zero_mul, zero_div, cos_zero]
      exact simplexF_of_one_le le_rfl hξ.1 le_rfl
    · apply simplexF_one_one hξ.1 (neg_one_le_cos _)
      have hpos : 0 < (m : ℝ) * π / M := node_pos hM (by omega)
      have := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl (0 : ℝ)) (node_le_pi hM hm) hpos
      rwa [cos_zero] at this
  constructor
  · rintro rfl ξ hξ m hm
    have hc := hcells m (by omega)
    unfold baseOneOK at hc
    simp only [if_true, ile_iff, Nat.zero_add] at hc
    rw [key ξ hξ m hm]
    split_ifs at hc ⊢ with h0
    · have : ((twoPow P : Int) : ℝ) ≤ Tf.getD m 0 := by exact_mod_cast hc
      rw [twoPow_cast] at this
      rw [le_div_iff₀ h2p]; linarith
    · have : ((twoPow (P - 1) : Int) : ℝ) ≤ Tf.getD m 0 := by exact_mod_cast hc
      rw [← hhalf]
      exact div_le_div_of_nonneg_right this h2p.le
  · rintro rfl ξ hξ m hm
    have hc := hcells m (by omega)
    unfold baseOneOK at hc
    simp only [Bool.false_eq_true, if_false, ile_iff, Nat.zero_add] at hc
    rw [key ξ hξ m hm]
    split_ifs at hc ⊢ with h0
    · have : (Tf.getD m 0 : ℝ) ≤ ((twoPow P : Int) : ℝ) := by exact_mod_cast hc
      rw [twoPow_cast] at this
      rw [div_le_iff₀ h2p]; linarith
    · have : (Tf.getD m 0 : ℝ) ≤ ((twoPow (P - 1) : Int) : ℝ) := by exact_mod_cast hc
      rw [← hhalf]
      exact div_le_div_of_nonneg_right this h2p.le

end level

end Sausage.Simplex
