module

public import SausageLean.Small.DPRow
public import SausageLean.Small.Frozen

@[expose] public section

/-!
# A generated row as `DPData`, and its `Valid`

`FamLit` holds the literals a family module ships (namely
`d, J, L = Lnum/Lden`, the nodes `m_0 < … < m_n = J`, the grid tables `C̄`, `cosT`, `sinT`, the
band coefficients `bL`, `sInt` with `s = k·sInt`, `itheta`); `RowLit` the per-row ones
(`k, j_s`, the Boole ceilings `ML`, the floors `aL`/`fL`, the slope bounds `gL`, `Δ`, the target).
`famCheck`/`rowCheck` are the Boolean gates decided once per family / per row; `rowData` is the
`DPData` they describe, `rowData_valid` its `Valid`, and `row_bound` the row's conclusion from
`dp_row_sound` once `dpCheck C = true` and `bandsMatch` tie the certificate to the data.

Real-valued data are read from the literal lists with `getD` (junk off the index range); that is
a definition of the mathematical object, not a gate — every gate below is an `opt`-guarded lookup
that fails on a missing entry. The floors `f_i` enter `rowData_valid` through the
hypothesis `hf` (`f_i ≤ G_E(x_i)` on the class): trivial for `f_i = 0` (FW off), and the Theorem
FW Riemann floor otherwise (`Small/DPRowFW.lean`).
-/

namespace Sausage.Small.DP

open Sausage Sausage.Cert Sausage.Cert.DI Real Set MeasureTheory
open scoped RealInnerProductSpace

/-- The scale of every row literal. -/
def PP : ℕ := 40

/-- A guarded lookup: `opt o f` is `f x` when `o = some x` and fails on `none`. -/
def opt {α : Type} (o : Option α) (f : α → Bool) : Bool :=
  match o with
  | some x => f x
  | none => false

theorem opt_eq_true {α : Type} {o : Option α} {f : α → Bool} (h : opt o f = true) :
    ∃ x, o = some x ∧ f x = true := by
  unfold opt at h
  cases o with
  | none => simp at h
  | some x => exact ⟨x, rfl, h⟩

/-- `∀ i < n, f i` over the index range, as a Boolean. -/
def allIdx (f : ℕ → Bool) (n : ℕ) : Bool := (List.range n).all f

theorem allIdx_sound {f : ℕ → Bool} {n : ℕ} (h : allIdx f n = true) : ∀ i < n, f i = true := by
  intro i hi
  unfold allIdx at h
  rw [List.all_eq_true] at h
  exact h i (List.mem_range.2 hi)

structure FamLit where
  d : ℕ
  J : ℕ
  Lnum : Int
  Lden : ℕ
  nodes : List ℕ
  Cbar : List (Int × Int)
  cosT : List (Int × Int)
  sinT : List (Int × Int)
  bL : List Int
  sInt : Int
  itheta : ℕ

structure RowLit where
  k : ℕ
  js : ℕ
  ML : List ℕ
  aL : List ℕ
  fL : List Int
  gL : List Int
  deltaHi : Int
  target : Int

namespace FamLit

variable (F : FamLit)

/-- `n`, the number of bands. -/
def n : ℕ := F.nodes.length - 1
/-- `L` as a real. -/
noncomputable def L : ℝ := (F.Lnum : ℝ) / F.Lden
/-- `h = π/J`. -/
noncomputable def h : ℝ := π / F.J
/-- `x_i = m_i h` (junk off the range). -/
noncomputable def x (i : ℕ) : ℝ := ((F.nodes.getD i F.J : ℕ) : ℝ) * F.h
/-- `b_i` (junk `0` off the range). -/
noncomputable def b (i : ℕ) : ℝ := ((F.bL.getD i 0 : Int) : ℝ) / 2 ^ PP
/-- `L` as an enclosure. -/
def LI : DI := ofRat PP F.Lnum F.Lden
/-- `t(L)` as an enclosure: `(2/√3 − 1)/L`. -/
def tI : DI := divPos PP (sub (divPos PP (ofInt PP 2) (sqrtNN PP (ofInt PP 3))) (ofInt PP 1)) F.LI

/-- Band `i` below `π/2` (`2 m_{i+1} ≤ J`): `bL[i] ≤ min(L/(2 cos x_i), √2, 1/sin x_{i+1})^d` in
interval arithmetic on the shipped tables (the divisors' lower ends checked positive); otherwise
`bL[i] ≤ 1`. -/
def bCheckAt (i : ℕ) : Bool :=
  opt F.nodes[i]? fun mi => opt F.nodes[i + 1]? fun mi1 => opt F.bL[i]? fun bi =>
    if 2 * mi1 ≤ F.J then
      opt F.cosT[mi]? fun c => opt F.sinT[mi1]? fun s =>
        let c2 := mul PP (ofInt PP 2) ⟨c.1, c.2⟩
        let r := minI (minI (divPos PP F.LI c2) (sqrtNN PP (ofInt PP 2)))
          (divPos PP (ofInt PP 1) ⟨s.1, s.2⟩)
        decide (0 < c2.lo) && decide (0 < s.1) && decide (0 ≤ r.lo) && ile bi (pow PP r F.d).lo
    else ile bi (twoPow PP)

/-- The checks on `x_0` and `s`: `m_0 ≥ 1`, `2 m_0 < J` (`x_0 < π/2`), `2 m_1 ≤ J`,
`cos(2 x_0) ≥ 3/4` (so `x_0 ≤ γ₀/2`), `cos(2 x_1) ≤ 3/4` (so `γ₀/2 ≤ x_1`), `L ≤ 2√2 cos x_0`,
`L sin x_0 ≤ 2 cos x_0`, and `sInt ≤ (L/2)^d tan^{d−1}(x_0) · (1/Z_d)/(d−1)`. -/
def x0Check : Bool :=
  opt F.nodes[0]? fun m0 => opt F.nodes[1]? fun m1 =>
    decide (1 ≤ m0) && decide (2 * m0 < F.J) && decide (2 * m1 ≤ F.J) &&
    (opt F.cosT[2 * m0]? fun c2 => opt F.cosT[2 * m1]? fun c2' => opt F.cosT[m0]? fun c =>
      opt F.sinT[m0]? fun s =>
        ile (3 * twoPow PP) (4 * c2.1) && ile (4 * c2'.2) (3 * twoPow PP) &&
        decide (0 < c.1) &&
        ile F.LI.hi (mul PP (mul PP (ofInt PP 2) (sqrtNN PP (ofInt PP 2))) ⟨c.1, c.2⟩).lo &&
        ile (mul PP F.LI ⟨s.1, s.2⟩).hi (mul PP (ofInt PP 2) ⟨c.1, c.2⟩).lo &&
        (let tn := divPos PP ⟨s.1, s.2⟩ ⟨c.1, c.2⟩
         let v := mul PP (mul PP (pow PP (divNat F.LI 2) F.d) (pow PP tn (F.d - 1)))
           (divNat (invZ PP F.d) (F.d - 1))
         ile F.sInt v.lo))

/-- `i_θ`: `1 ≤ i_θ ≤ n` and `cos x_{i_θ − 1} > t(L)`, with the divisors of `tI` positive. -/
def ithetaCheck : Bool :=
  decide (1 ≤ F.itheta) && decide (F.itheta ≤ F.n) &&
  decide (0 < (sqrtNN PP (ofInt PP 3)).lo) && decide (0 < F.LI.lo) &&
  (opt F.nodes[F.itheta - 1]? fun m => opt F.cosT[m]? fun c => decide (F.tI.hi < c.1))

/-- The nodes: `n ≥ 1`, strictly increasing, last `= J`; the tables of length `J + 1` and `bL` of
length `n`; `d ∈ {5, 6, 7}`, `J ≥ 2` even, `L ≥ 2` (`Lnum ≥ 2 Lden`, `Lden ≥ 1`). -/
def shapeCheck : Bool :=
  decide (1 ≤ F.n) && decide (F.nodes.Pairwise (· < ·)) &&
  decide (F.nodes.getLast? = some F.J) && decide (F.Cbar.length = F.J + 1) &&
  decide (F.bL.length = F.n) && decide (F.d = 5 ∨ F.d = 6 ∨ F.d = 7) && decide (2 ≤ F.J) &&
  decide (F.J % 2 = 0) && decide (1 ≤ F.Lden) && decide (2 * (F.Lden : Int) ≤ F.Lnum)

/-- **The family gate.** -/
def famCheck : Bool :=
  F.shapeCheck && gridCheck F.d F.J 0 F.Cbar F.cosT F.sinT && allIdx F.bCheckAt F.n &&
    F.x0Check && F.ithetaCheck

end FamLit

namespace RowLit

variable (F : FamLit) (R : RowLit)

/-- Boole's ceiling at band `i`: `m_i ≤ M_i ≤ J`, and `M_i = J` or `k C̄(m_i).hi < 1` with
`k C̄(m_i).hi ≤ C̄(M_i).lo`; `a_i + m_i ≤ J` and `a_i = 0` or `C̄(a_i + m_i).hi ≤ f_i`;
`0 ≤ f_i ≤ 1`; `g_i ≥ h sin^{d−2}(top_i h)/Z_d` with `top_0 = min(m_0 + j_s + 2, J/2)`,
`top_i = min(M_i, J/2)`. -/
def bandCheckAt (i : ℕ) : Bool :=
  opt F.nodes[i]? fun mi => opt R.ML[i]? fun Mi => opt R.aL[i]? fun ai => opt R.fL[i]? fun fi =>
  opt R.gL[i]? fun gi => opt F.nodes[0]? fun m0 =>
    decide (mi ≤ Mi) && decide (Mi ≤ F.J) &&
    (decide (Mi = F.J) ||
      (opt F.Cbar[mi]? fun g => opt F.Cbar[Mi]? fun gM =>
        decide ((R.k : Int) * g.2 < twoPow PP) && ile ((R.k : Int) * g.2) gM.1)) &&
    decide (ai + mi ≤ F.J) &&
    (decide (ai = 0) || (opt F.Cbar[ai + mi]? fun g => ile g.2 fi)) &&
    ile 0 fi && ile fi (twoPow PP) &&
    (opt F.sinT[if i = 0 then min (m0 + R.js + 2) (F.J / 2) else min Mi (F.J / 2)]? fun s =>
      decide (0 ≤ s.1) &&
      ile (mul PP (mul PP (divNat (piI PP) F.J) (invZ PP F.d)) (pow PP ⟨s.1, s.2⟩ (F.d - 2))).hi gi)

/-- `Σ_{i < m} |bL[i] − bL[i+1]| · gL[i+1]` (scale `2^{2p}`). -/
def tvSumIdx (bL gL : List Int) : ℕ → Int
  | 0 => 0
  | m + 1 => tvSumIdx bL gL m + |bL.getD m 0 - bL.getD (m + 1) 0| * gL.getD (m + 1) 0

/-- `Δ · 2^p ≥ 2 |b_0| g_0 + Σ_{i=1}^{n−1} |b_{i−1} − b_i| g_i`. -/
def deltaCheck : Bool :=
  decide (F.bL.length = F.n) && decide (R.gL.length = F.n + 1) &&
  ile (2 * |F.bL.getD 0 0| * R.gL.getD 0 0 + tvSumIdx F.bL R.gL (F.n - 1)) (R.deltaHi * twoPow PP)

/-- The start: `m_0 + j_s + 2 ≤ J`, `f_0 = 0`, `C̄(m_0 + j_s).hi ≤ k C̄(m_0).lo`,
`k C̄(m_0).hi ≤ C̄(m_0 + j_s + 2).lo`, `k C̄(m_1).hi < 1` (`k C_d(γ₀/2) < 1`). -/
def startCheck : Bool :=
  opt F.nodes[0]? fun m0 => opt F.nodes[1]? fun m1 =>
    decide (m0 + R.js + 2 ≤ F.J) && decide (R.fL[0]? = some 0) &&
    (opt F.Cbar[m0]? fun g0 => opt F.Cbar[m0 + R.js]? fun gj => opt F.Cbar[m0 + R.js + 2]? fun gj2 =>
      opt F.Cbar[m1]? fun g1 =>
        ile gj.2 ((R.k : Int) * g0.1) && ile ((R.k : Int) * g0.2) gj2.1 &&
        decide ((R.k : Int) * g1.2 < twoPow PP))

/-- **The row gate.** -/
def rowCheck : Bool :=
  decide (1 ≤ R.k) && decide (R.ML.length = F.n + 1) && decide (R.aL.length = F.n + 1) &&
  decide (R.fL.length = F.n + 1) && R.startCheck F && allIdx (R.bandCheckAt F) (F.n + 1) &&
  R.deltaCheck F

end RowLit

/-! ### The data -/

/-- The class of a row: `k`-codes of unit vectors at separation `γ₀` with `ζ(E) ≤ t(L)`. -/
def rowClass (d k : ℕ) (L : ℝ) : Set (Finset (E d)) :=
  {Ecode | Ecode.card = k ∧ (∀ η ∈ Ecode, ‖η‖ = 1) ∧ Separated Ecode gamma0 ∧ zeta Ecode ≤ tHole L}

/-- The kernel, clamped to `t ≥ 0` so that it is bounded on all of `ℝ` (`α_E ≥ 0`, so the
integrals agree). -/
noncomputable def kernelClamp (d : ℕ) (L t : ℝ) : ℝ := wKernel d L (max t 0)

/-- **The `DPData` of a row.** -/
noncomputable def rowData (F : FamLit) (R : RowLit) : DPData where
  k := R.k
  γ := gamma0
  θ0 := Real.arccos (tHole F.L)
  φ := kernelClamp F.d F.L
  n := F.n
  x := F.x
  J := F.J
  b := F.b
  s := R.k * ((F.sInt : ℝ) / 2 ^ PP)
  Ct := capMeasure F.d
  ε := 0
  chat := fun i => (((R.ML.getD i F.J : ℕ) : ℝ) - ((F.nodes.getD i F.J : ℕ) : ℝ)) * F.h
  D := Finset.Ico F.itheta (F.n + 1)
  f := fun i => ((R.fL.getD i 0 : Int) : ℝ) / 2 ^ PP
  js := R.js
  ubar0 := ((R.js : ℝ) + 2) * F.h

/-! ### Reading the gates -/

theorem twoP_pos : (0 : ℝ) < 2 ^ PP := by positivity

/-- `a ≤ b` as integers gives `a/2^p ≤ b/2^p`. -/
theorem div_le_div_int {a b : Int} (h : a ≤ b) : (a : ℝ) / 2 ^ PP ≤ (b : ℝ) / 2 ^ PP :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) twoP_pos.le

theorem div_lt_div_int {a b : Int} (h : a < b) : (a : ℝ) / 2 ^ PP < (b : ℝ) / 2 ^ PP :=
  div_lt_div_of_pos_right (by exact_mod_cast h) twoP_pos

/-- `some a = some b` from two lookups of the same index. -/
theorem some_eq {α : Type} {a b : α} (h1 : a = b) : True := trivial

namespace FamLit

variable {F : FamLit}

theorem shape_facts (h : F.shapeCheck = true) :
    1 ≤ F.n ∧ F.nodes.Pairwise (· < ·) ∧ F.nodes.getLast? = some F.J ∧ F.Cbar.length = F.J + 1 ∧
    F.bL.length = F.n ∧ (F.d = 5 ∨ F.d = 6 ∨ F.d = 7) ∧ 2 ≤ F.J ∧ F.J % 2 = 0 ∧ 1 ≤ F.Lden ∧
    2 * (F.Lden : Int) ≤ F.Lnum := by
  unfold shapeCheck at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

theorem Lden_pos (h : F.shapeCheck = true) : 0 < F.Lden := (shape_facts h).2.2.2.2.2.2.2.2.1

theorem two_le_L (h : F.shapeCheck = true) : 2 ≤ F.L := by
  have hden : (0 : ℝ) < F.Lden := by exact_mod_cast Lden_pos h
  unfold L
  rw [le_div_iff₀ hden]
  exact_mod_cast (shape_facts h).2.2.2.2.2.2.2.2.2

theorem mem_LI (h : F.shapeCheck = true) : Mem PP F.LI F.L := mem_ofRat PP F.Lnum (Lden_pos h)

theorem d_cases (h : F.shapeCheck = true) : F.d = 5 ∨ F.d = 6 ∨ F.d = 7 :=
  (shape_facts h).2.2.2.2.2.1

theorem three_le_d (h : F.shapeCheck = true) : 3 ≤ F.d := by
  rcases d_cases h with h | h | h <;> omega

theorem J_pos (h : F.shapeCheck = true) : 0 < F.J := by have := (shape_facts h).2.2.2.2.2.2.1; omega

theorem J_even (h : F.shapeCheck = true) : 2 * (F.J / 2) = F.J := by
  have := (shape_facts h).2.2.2.2.2.2.2.1; omega

theorem n_pos (h : F.shapeCheck = true) : 1 ≤ F.n := (shape_facts h).1

theorem nodes_length (h : F.shapeCheck = true) : F.nodes.length = F.n + 1 := by
  have := n_pos h; unfold n at *; omega

theorem Cbar_length (h : F.shapeCheck = true) : F.Cbar.length = F.J + 1 := (shape_facts h).2.2.2.1

theorem bL_length (h : F.shapeCheck = true) : F.bL.length = F.n := (shape_facts h).2.2.2.2.1

theorem nodes_some (h : F.shapeCheck = true) {i : ℕ} (hi : i ≤ F.n) :
    F.nodes[i]? = some (F.nodes.getD i F.J) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [nodes_length h]; omega)]
  rfl

theorem bL_some (h : F.shapeCheck = true) {i : ℕ} (hi : i < F.n) :
    F.bL[i]? = some (F.bL.getD i 0) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [bL_length h]; omega)]
  rfl

theorem nodes_strict (h : F.shapeCheck = true) {i j : ℕ} (hij : i < j) (hj : j ≤ F.n) :
    F.nodes.getD i F.J < F.nodes.getD j F.J := by
  have hp := List.pairwise_iff_getElem.1 (shape_facts h).2.1
  have hl := nodes_length h
  have := hp i j (by omega) (by omega) hij
  rwa [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
    List.getElem?_eq_getElem (by omega)]

theorem nodes_mono (h : F.shapeCheck = true) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ F.n) :
    F.nodes.getD i F.J ≤ F.nodes.getD j F.J := by
  rcases lt_or_eq_of_le hij with hlt | rfl
  · exact (nodes_strict h hlt hj).le
  · exact le_rfl

theorem nodes_n (h : F.shapeCheck = true) : F.nodes.getD F.n F.J = F.J := by
  have hl := nodes_length h
  have := (shape_facts h).2.2.1
  rw [List.getLast?_eq_getElem?, hl, Nat.add_sub_cancel] at this
  rw [List.getD_eq_getElem?_getD, this]; rfl

theorem nodes_le_J (h : F.shapeCheck = true) {i : ℕ} (hi : i ≤ F.n) : F.nodes.getD i F.J ≤ F.J := by
  have := nodes_mono h hi le_rfl; rwa [nodes_n h] at this

theorem h_pos (h : F.shapeCheck = true) : 0 < F.h := by
  unfold FamLit.h; exact div_pos Real.pi_pos (by exact_mod_cast J_pos h)

theorem J_mul_h (h : F.shapeCheck = true) : (F.J : ℝ) * F.h = π := by
  unfold FamLit.h
  have : (F.J : ℝ) ≠ 0 := by exact_mod_cast (J_pos h).ne'
  rw [mul_comm]; exact div_mul_cancel₀ π this

theorem x_eq (F : FamLit) (i : ℕ) : F.x i = ((F.nodes.getD i F.J : ℕ) : ℝ) * π / F.J := by
  unfold x FamLit.h; ring

theorem x_def (F : FamLit) (i : ℕ) : F.x i = ((F.nodes.getD i F.J : ℕ) : ℝ) * F.h := rfl

theorem x_nonneg' (F : FamLit) (i : ℕ) : 0 ≤ F.x i := by
  unfold x FamLit.h; positivity

theorem x_le_pi (h : F.shapeCheck = true) {i : ℕ} (hi : i ≤ F.n) : F.x i ≤ π := by
  unfold x
  rw [← J_mul_h h]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast nodes_le_J h hi) (h_pos h).le

theorem x_n (h : F.shapeCheck = true) : F.x F.n = π := by
  unfold x; rw [nodes_n h, J_mul_h h]

theorem x_mono' (h : F.shapeCheck = true) {i : ℕ} (hi : i < F.n) : F.x i < F.x (i + 1) := by
  unfold x
  exact mul_lt_mul_of_pos_right (by exact_mod_cast nodes_strict h (Nat.lt_succ_self i) hi) (h_pos h)

theorem x_le_x (h : F.shapeCheck = true) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ F.n) : F.x i ≤ F.x j := by
  unfold x
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast nodes_mono h hij hj) (h_pos h).le

/-- `m h ≤ π` for `m ≤ J`. -/
theorem grid_le_pi (h : F.shapeCheck = true) {m : ℕ} (hm : m ≤ F.J) : (m : ℝ) * F.h ≤ π := by
  rw [← J_mul_h h]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (h_pos h).le

theorem grid_pt (h : F.shapeCheck = true) (m : ℕ) : (m : ℝ) * π / F.J = m * F.h := by
  unfold FamLit.h; ring

theorem shape_of_fam (h : F.famCheck = true) : F.shapeCheck = true := by
  unfold famCheck at h; simp only [Bool.and_eq_true] at h; exact h.1.1.1.1

theorem grid_facts (h : F.famCheck = true) :
    F.cosT.length = F.J + 1 ∧ F.sinT.length = F.J + 1 ∧
    (∀ (m : ℕ) (g : Int × Int), F.Cbar[m]? = some g →
      Mem PP ⟨g.1, g.2⟩ (capMeasure F.d (m * F.h))) ∧
    (∀ (m : ℕ) (c : Int × Int), F.cosT[m]? = some c → Mem PP ⟨c.1, c.2⟩ (cos (m * F.h))) ∧
    (∀ (m : ℕ) (s : Int × Int), F.sinT[m]? = some s → Mem PP ⟨s.1, s.2⟩ (sin (m * F.h))) := by
  have hs := shape_of_fam h
  unfold famCheck at h; simp only [Bool.and_eq_true] at h
  obtain ⟨hlen, hlc, hls, hC, hco, hsi⟩ := gridCheck_sound (d_cases hs) (J_pos hs)
    (by unfold threePiPos; decide +kernel) 0 _ _ _ h.1.1.1.2
  have hCl := Cbar_length hs
  refine ⟨by omega, by omega, ?_, ?_, ?_⟩
  · intro m g hg; have := hC m g hg; rw [← grid_pt hs]; simp only [Nat.add_zero] at this; exact this
  · intro m c hc; have := hco m c hc; rw [← grid_pt hs]; simp only [Nat.add_zero] at this; exact this
  · intro m s hs'; have := hsi m s hs'; rw [← grid_pt hs]; simp only [Nat.add_zero] at this
    exact this

theorem Cbar_some (h : F.famCheck = true) {m : ℕ} (hm : m ≤ F.J) :
    ∃ g, F.Cbar[m]? = some g ∧ Mem PP ⟨g.1, g.2⟩ (capMeasure F.d (m * F.h)) := by
  have hl := Cbar_length (shape_of_fam h)
  refine ⟨F.Cbar[m]'(by omega), List.getElem?_eq_getElem (by omega), ?_⟩
  exact (grid_facts h).2.2.1 m _ (List.getElem?_eq_getElem (by omega))

theorem bCheck_of_fam (h : F.famCheck = true) : ∀ i < F.n, F.bCheckAt i = true := by
  unfold famCheck at h; simp only [Bool.and_eq_true] at h; exact allIdx_sound h.1.1.2

theorem x0Check_of_fam (h : F.famCheck = true) : F.x0Check = true := by
  unfold famCheck at h; simp only [Bool.and_eq_true] at h; exact h.1.2

theorem ithetaCheck_of_fam (h : F.famCheck = true) : F.ithetaCheck = true := by
  unfold famCheck at h; simp only [Bool.and_eq_true] at h; exact h.2

theorem mem_tI (hs : F.shapeCheck = true) (h3 : 0 < (sqrtNN PP (ofInt PP 3)).lo)
    (hL : 0 < F.LI.lo) : Mem PP F.tI (tHole F.L) := by
  unfold tI tHole
  have := mem_divPos hL (mem_sub (mem_divPos h3 (mem_ofNat PP 2) (mem_sqrtNN (mem_ofNat PP 3)))
    (mem_ofNat PP 1)) (mem_LI hs)
  push_cast at this
  exact this

theorem tHole_mem (hL : 2 ≤ F.L) : 0 ≤ tHole F.L ∧ tHole F.L ≤ 1 := by
  unfold tHole
  have h3 : Real.sqrt 3 < 2 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h3' : 1 ≤ Real.sqrt 3 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 3 := by linarith
  constructor
  · apply div_nonneg _ (by linarith)
    rw [sub_nonneg, le_div_iff₀ hpos]; linarith
  · rw [div_le_one (by linarith)]
    have : 2 / Real.sqrt 3 ≤ 2 := by rw [div_le_iff₀ hpos]; linarith
    linarith

/-- The two sub-claims of `cos(2x) ≥ 3/4 ⇒ 2x ≤ γ₀` and `cos(2x) ≤ 3/4 ⇒ γ₀ ≤ 2x` on `[0, π]`. -/
theorem le_gamma0_of_cos {y : ℝ} (hy0 : 0 ≤ y) (hyπ : y ≤ π) (hc : 3 / 4 ≤ cos y) : y ≤ gamma0 := by
  by_contra hlt
  push Not at hlt
  have := cos_lt_cos_of_nonneg_of_le_pi (Real.arccos_nonneg _) hyπ hlt
  rw [Real.cos_arccos (by norm_num) (by norm_num)] at this
  linarith

theorem gamma0_le_of_cos {y : ℝ} (hy0 : 0 ≤ y) (hyπ : y ≤ π) (hc : cos y ≤ 3 / 4) : gamma0 ≤ y := by
  by_contra hlt
  push Not at hlt
  have := cos_lt_cos_of_nonneg_of_le_pi hy0 (Real.arccos_le_pi _) hlt
  rw [Real.cos_arccos (by norm_num) (by norm_num)] at this
  linarith

/-- **`x_0 ≤ γ₀/2`, `γ₀/2 ≤ x_1`, `x_0 < π/2`, `0 < x_0`** and the `s` inputs, from `x0Check`. -/
theorem x0_facts (h : F.famCheck = true) :
    0 < F.x 0 ∧ F.x 0 ≤ gamma0 / 2 ∧ gamma0 / 2 ≤ F.x 1 ∧ F.x 0 < π / 2 ∧ F.x 1 ≤ π / 2 ∧
    F.L ≤ 2 * Real.sqrt 2 * cos (F.x 0) ∧ F.L * sin (F.x 0) ≤ 2 * cos (F.x 0) ∧
    (F.sInt : ℝ) / 2 ^ PP ≤
      (F.L / 2) ^ F.d * tan (F.x 0) ^ (F.d - 1) /
        ((F.d - 1 : ℕ) * ∫ t in (0 : ℝ)..π, sin t ^ (F.d - 2)) := by
  have hs := shape_of_fam h
  have hx0 := x0Check_of_fam h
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
    have h34 : (3 / 4 : ℝ) ≤ (c2.1 : ℝ) / 2 ^ PP := by
      rw [le_div_iff₀ twoP_pos]
      have : ((3 * twoPow PP : Int) : ℝ) ≤ ((4 * c2.1 : Int) : ℝ) := by exact_mod_cast hc2lo
      push_cast at this; rw [twoPow_cast] at this; linarith
    linarith
  have hcos1 : cos (2 * F.x 1) ≤ 3 / 4 := by
    rw [h2x1]
    have := hmc2'.le_hi
    have h34 : (c2'.2 : ℝ) / 2 ^ PP ≤ 3 / 4 := by
      rw [div_le_iff₀ twoP_pos]
      have : ((4 * c2'.2 : Int) : ℝ) ≤ ((3 * twoPow PP : Int) : ℝ) := by exact_mod_cast hc2hi
      push_cast at this; rw [twoPow_cast] at this; linarith
    linarith
  refine ⟨hx0pos, ?_, ?_, by linarith, by linarith, ?_, ?_, ?_⟩
  · have := le_gamma0_of_cos (by linarith) hx0pi.le hcos0; linarith
  · have := gamma0_le_of_cos (by linarith [x_nonneg' F 1]) hx1pi hcos1; linarith
  · have hm := mem_mul (mem_mul (mem_ofNat PP 2) (mem_sqrtNN (mem_ofNat PP 2))) hmc
    have := (mem_LI hs).le_hi
    push_cast at hm
    linarith [div_le_div_int hLc, hm.lo_le]
  · have hm1 := mem_mul (mem_LI hs) hms
    have hm2 := mem_mul (mem_ofNat PP 2) hmc
    push_cast at hm2
    linarith [div_le_div_int hLs, hm1.le_hi, hm2.lo_le]
  · have hcpos' : 0 < (⟨c.1, c.2⟩ : DI).lo := hcpos
    have htn := mem_divPos hcpos' hms hmc
    have hv := mem_mul (mem_mul (mem_pow (mem_divNat (p := PP) (n := 2) (by norm_num) (mem_LI hs)) F.d)
      (mem_pow htn (F.d - 1))) (mem_divNat (p := PP) (n := F.d - 1)
        (by have := three_le_d hs; omega)
        (mem_invZ PP (d_cases hs) (by unfold threePiPos; decide +kernel)))
    have hle := (div_le_div_int hsI).trans hv.lo_le
    rw [tan_eq_sin_div_cos]
    have hd1 : (0 : ℝ) < ((F.d - 1 : ℕ) : ℝ) := by
      have := three_le_d hs; exact_mod_cast (by omega : 0 < F.d - 1)
    have hZ := integral_sin_pow_pos F.d
    convert hle using 1
    push_cast
    field_simp
    try ring

/-- **`cos x_{i_θ−1} > t(L)`**, so `x_i < θ₀` for `i < i_θ`. -/
theorem itheta_facts (h : F.famCheck = true) :
    1 ≤ F.itheta ∧ F.itheta ≤ F.n ∧ ∀ i < F.itheta, F.x i < Real.arccos (tHole F.L) := by
  have hs := shape_of_fam h
  have hi := ithetaCheck_of_fam h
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
    have := div_lt_div_int hrest
    linarith
  have ht := tHole_mem (two_le_L hs)
  by_contra hle
  push Not at hle
  have := cos_le_cos_of_nonneg_of_le_pi (Real.arccos_nonneg _) (x_le_pi hs (by omega))
    (hle.trans hxi)
  rw [Real.cos_arccos (by linarith [ht.1]) ht.2] at this
  linarith

/-- **`b_i ≤ w_L` on band `i`.** -/
theorem b_le_kernel (h : F.famCheck = true) {i : ℕ} (hi : i < F.n) {t : ℝ}
    (ht : t ∈ Icc (F.x i) (F.x (i + 1))) : F.b i ≤ wKernel F.d F.L t := by
  have hs := shape_of_fam h
  have hb := bCheck_of_fam h i hi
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
    have hm2 := mem_mul (mem_ofNat PP 2) hmc
    push_cast at hm2
    have hspos' : 0 < (⟨s.1, s.2⟩ : DI).lo := hspos
    have hr := mem_minI (mem_minI (mem_divPos hc2 (mem_LI hs) hm2) (mem_sqrtNN (mem_ofNat PP 2)))
      (mem_divPos hspos' (mem_ofNat PP 1) hms)
    push_cast at hr
    have hrd := mem_pow hr F.d
    have hr0' : 0 ≤ min (min (F.L / (2 * cos (F.x i))) (Real.sqrt 2)) (1 / sin (F.x (i + 1))) := by
      have := hr.lo_le
      have h0 : (0 : ℝ) ≤ (((minI (minI (divPos PP F.LI (mul PP (ofInt PP 2) ⟨c.1, c.2⟩))
          (sqrtNN PP (ofInt PP 2))) (divPos PP (ofInt PP 1) ⟨s.1, s.2⟩)).lo : Int) : ℝ) / 2 ^ PP :=
        div_nonneg (by exact_mod_cast hr0) twoP_pos.le
      linarith
    calc F.b i = (F.bL.getD i 0 : ℝ) / 2 ^ PP := rfl
      _ ≤ _ := div_le_div_int hbi
      _ ≤ _ := hrd.lo_le
      _ ≤ wKernel F.d F.L t :=
          wKernel_band_lower hL hxpos (lt_of_lt_of_le (x_mono' hs hi) hx1half) ht.1 ht.2 hx1half
            hr0' le_rfl
  · simp only [ile_iff] at hb
    calc F.b i = (F.bL.getD i 0 : ℝ) / 2 ^ PP := rfl
      _ ≤ (twoPow PP : ℝ) / 2 ^ PP := div_le_div_int hb
      _ = 1 := by rw [twoPow_cast]; exact div_self twoP_pos.ne'
      _ ≤ wKernel F.d F.L t := one_le_wKernel hL hti0 htiπ

end FamLit

/-! ### `rowData.Valid` -/

theorem kernelClamp_eq {d : ℕ} {L t : ℝ} (ht : 0 ≤ t) : kernelClamp d L t = wKernel d L t := by
  unfold kernelClamp; rw [max_eq_left ht]

theorem measurable_kernelClamp (d : ℕ) (L : ℝ) : Measurable (kernelClamp d L) := by
  unfold kernelClamp wKernel
  exact ((measurable_wRad L).pow_const d).comp (measurable_id.max measurable_const)

theorem kernelClamp_bdd {d : ℕ} {L : ℝ} (hL : 2 ≤ L) (t : ℝ) :
    |kernelClamp d L t| ≤ Real.sqrt 2 ^ d := by
  unfold kernelClamp wKernel
  have h0 : 0 ≤ max t 0 := le_max_right _ _
  have hw0 : 0 ≤ wRad L (max t 0) := by
    by_cases hπ : max t 0 ≤ π
    · linarith [one_le_wRad hL h0 hπ]
    · push Not at hπ
      rw [wRad_of_half_pi_le (by linarith [Real.pi_pos])]; norm_num
  rw [abs_of_nonneg (pow_nonneg hw0 _)]
  exact pow_le_pow_left₀ hw0 (wRad_le_sqrt_two h0) d

/-- `α_E(u) ≥ arccos t` when `⟪u, η⟫ ≤ t` for every `η ∈ E` (unit vectors, `E ≠ ∅`). -/
theorem arccos_le_alphaE {d : ℕ} {Ecode : Finset (E d)} (hne : Ecode.Nonempty)
    (hE : ∀ η ∈ Ecode, ‖η‖ = 1) {u : E d} (hu : ‖u‖ = 1) {t : ℝ}
    (ht : ∀ η ∈ Ecode, ⟪u, η⟫ ≤ t) : Real.arccos t ≤ alphaE Ecode u := by
  unfold alphaE
  rw [dif_pos hne]
  apply Finset.le_inf'
  intro η hη
  unfold InnerProductGeometry.angle
  rw [hu, hE η hη, mul_one, div_one]
  exact Real.arccos_le_arccos (ht η hη)

theorem capInv_zero' {d : ℕ} (hd : 2 ≤ d) : capInv d 0 = 0 :=
  le_antisymm (capInv_le_of_le_capMeasure hd le_rfl le_rfl Real.pi_pos.le (by rw [capMeasure_zero]))
    (capInv_nonneg le_rfl)

namespace RowLit

variable {F : FamLit} {R : RowLit}

theorem row_facts (hR : R.rowCheck F = true) :
    1 ≤ R.k ∧ R.ML.length = F.n + 1 ∧ R.aL.length = F.n + 1 ∧ R.fL.length = F.n + 1 ∧
    R.startCheck F = true ∧ (∀ i ≤ F.n, R.bandCheckAt F i = true) ∧ R.deltaCheck F = true := by
  unfold rowCheck at hR
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hR
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hR
  exact ⟨h1, h2, h3, h4, h5, fun i hi => allIdx_sound h6 i (by omega), h7⟩

theorem ML_some (hR : R.rowCheck F = true) {i : ℕ} (hi : i ≤ F.n) :
    R.ML[i]? = some (R.ML.getD i F.J) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [(row_facts hR).2.1]; omega)]; rfl

theorem aL_some (hR : R.rowCheck F = true) {i : ℕ} (hi : i ≤ F.n) :
    R.aL[i]? = some (R.aL.getD i 0) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [(row_facts hR).2.2.1]; omega)]
  rfl

theorem fL_some (hR : R.rowCheck F = true) {i : ℕ} (hi : i ≤ F.n) :
    R.fL[i]? = some (R.fL.getD i 0) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [(row_facts hR).2.2.2.1]; omega)]
  rfl

theorem gL_some (hR : R.rowCheck F = true) {i : ℕ} (hi : i ≤ F.n) :
    R.gL[i]? = some (R.gL.getD i 0) := by
  have := (row_facts hR).2.2.2.2.2.2
  unfold deltaCheck at this
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [this.1.2]; omega)]; rfl

/-- The band facts, unpacked: `m_i ≤ M_i ≤ J`; the ceiling; the floor; `f_i ∈ [0, 1]`; `g_i`. -/
theorem band_facts (hF : F.famCheck = true) (hR : R.rowCheck F = true) {i : ℕ} (hi : i ≤ F.n) :
    F.nodes.getD i F.J ≤ R.ML.getD i F.J ∧ R.ML.getD i F.J ≤ F.J ∧
    (R.ML.getD i F.J = F.J ∨
      (R.k * capMeasure F.d (F.x i) < 1 ∧
        R.k * capMeasure F.d (F.x i) ≤ capMeasure F.d (R.ML.getD i F.J * F.h))) ∧
    R.aL.getD i 0 + F.nodes.getD i F.J ≤ F.J ∧
    (R.aL.getD i 0 = 0 ∨
      capMeasure F.d ((R.aL.getD i 0 + F.nodes.getD i F.J : ℕ) * F.h) ≤
        (R.fL.getD i 0 : ℝ) / 2 ^ PP) ∧
    (0 : ℝ) ≤ (R.fL.getD i 0 : ℝ) / 2 ^ PP ∧ (R.fL.getD i 0 : ℝ) / 2 ^ PP ≤ 1 ∧
    F.h * capDensity F.d
        ((if i = 0 then min (F.nodes.getD 0 F.J + R.js + 2) (F.J / 2)
          else min (R.ML.getD i F.J) (F.J / 2) : ℕ) * F.h) ≤ (R.gL.getD i 0 : ℝ) / 2 ^ PP := by
  have hs := FamLit.shape_of_fam hF
  have hb := (row_facts hR).2.2.2.2.2.1 i hi
  have hgrid := FamLit.grid_facts hF
  unfold bandCheckAt at hb
  obtain ⟨mi, hmi, hb⟩ := opt_eq_true hb
  rw [FamLit.nodes_some hs hi] at hmi
  obtain rfl := Option.some.inj hmi
  obtain ⟨Mi, hMi, hb⟩ := opt_eq_true hb
  rw [ML_some hR hi] at hMi
  obtain rfl := Option.some.inj hMi
  obtain ⟨ai, hai, hb⟩ := opt_eq_true hb
  rw [aL_some hR hi] at hai
  obtain rfl := Option.some.inj hai
  obtain ⟨fi, hfi, hb⟩ := opt_eq_true hb
  rw [fL_some hR hi] at hfi
  obtain rfl := Option.some.inj hfi
  obtain ⟨gi, hgi, hb⟩ := opt_eq_true hb
  rw [gL_some hR hi] at hgi
  obtain rfl := Option.some.inj hgi
  obtain ⟨m0, hm0, hb⟩ := opt_eq_true hb
  rw [FamLit.nodes_some hs (Nat.zero_le _)] at hm0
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
      have hm0 := hgrid.2.2.1 _ _ hg0
      have hmM' := hgrid.2.2.1 _ _ hgM
      rw [← FamLit.x_def] at hm0
      have h1 : (R.k : ℝ) * capMeasure F.d (F.x i) ≤ (((R.k : Int) * g.2 : Int) : ℝ) / 2 ^ PP := by
        push_cast; rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hm0.le_hi hk0
      constructor
      · have := div_lt_div_int hceil.1
        rw [twoPow_cast, div_self twoP_pos.ne'] at this
        linarith
      · exact h1.trans ((div_le_div_int hceil.2).trans hmM'.lo_le)
  · rcases hfloor with ha0 | hfloor
    · exact Or.inl ha0
    · right
      obtain ⟨g, hg0, hfloor⟩ := opt_eq_true hfloor
      simp only [ile_iff] at hfloor
      have hm := hgrid.2.2.1 _ _ hg0
      exact hm.le_hi.trans (div_le_div_int hfloor)
  · exact div_nonneg (by exact_mod_cast hf0) twoP_pos.le
  · have := div_le_div_int hf1; rwa [twoPow_cast, div_self twoP_pos.ne'] at this
  · obtain ⟨s, hsn, hg⟩ := opt_eq_true hg
    simp only [Bool.and_eq_true, decide_eq_true_eq, ile_iff] at hg
    have hms := hgrid.2.2.2.2 _ _ hsn
    have hmv := mem_mul (mem_mul (mem_divNat (p := PP) (FamLit.J_pos hs) (mem_piI PP))
      (mem_invZ PP (FamLit.d_cases hs) (by unfold threePiPos; decide +kernel)))
      (mem_pow hms (F.d - 2))
    unfold capDensity
    have hh : F.h = π / F.J := rfl
    calc F.h * (sin (_ * F.h) ^ (F.d - 2) / ∫ t in (0 : ℝ)..π, sin t ^ (F.d - 2))
        = π / F.J * (1 / ∫ t in (0 : ℝ)..π, sin t ^ (F.d - 2)) * sin (_ * F.h) ^ (F.d - 2) := by
          rw [hh]; ring
      _ ≤ _ := hmv.le_hi
      _ ≤ _ := div_le_div_int hg.2

theorem start_facts (hF : F.famCheck = true) (hR : R.rowCheck F = true) :
    F.nodes.getD 0 F.J + R.js + 2 ≤ F.J ∧ R.fL.getD 0 0 = 0 ∧
    capMeasure F.d ((F.nodes.getD 0 F.J + R.js : ℕ) * F.h) ≤ R.k * capMeasure F.d (F.x 0) ∧
    R.k * capMeasure F.d (F.x 0) ≤ capMeasure F.d ((F.nodes.getD 0 F.J + R.js + 2 : ℕ) * F.h) ∧
    R.k * capMeasure F.d (F.x 1) < 1 := by
  have hs := FamLit.shape_of_fam hF
  have hst := (row_facts hR).2.2.2.2.1
  have hgrid := FamLit.grid_facts hF
  unfold startCheck at hst
  obtain ⟨m0, hm0, hst⟩ := opt_eq_true hst
  rw [FamLit.nodes_some hs (Nat.zero_le _)] at hm0
  obtain rfl := Option.some.inj hm0
  obtain ⟨m1, hm1, hst⟩ := opt_eq_true hst
  rw [FamLit.nodes_some hs (FamLit.n_pos hs)] at hm1
  obtain rfl := Option.some.inj hm1
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hst
  obtain ⟨⟨hJ, hf0⟩, hst⟩ := hst
  obtain ⟨g0, hg0, hst⟩ := opt_eq_true hst
  obtain ⟨gj, hgj, hst⟩ := opt_eq_true hst
  obtain ⟨gj2, hgj2, hst⟩ := opt_eq_true hst
  obtain ⟨g1, hg1, hst⟩ := opt_eq_true hst
  simp only [Bool.and_eq_true, decide_eq_true_eq, ile_iff] at hst
  obtain ⟨⟨hjs, hub⟩, hsmall⟩ := hst
  have hm0 := hgrid.2.2.1 _ _ hg0
  have hmj := hgrid.2.2.1 _ _ hgj
  have hmj2 := hgrid.2.2.1 _ _ hgj2
  have hm1 := hgrid.2.2.1 _ _ hg1
  rw [← FamLit.x_def] at hm0 hm1
  have hk0 : (0 : ℝ) ≤ R.k := by positivity
  refine ⟨hJ, ?_, ?_, ?_, ?_⟩
  · rw [List.getD_eq_getElem?_getD, hf0]; rfl
  · calc capMeasure F.d _ ≤ _ := hmj.le_hi
      _ ≤ (((R.k : Int) * g0.1 : Int) : ℝ) / 2 ^ PP := div_le_div_int hjs
      _ = R.k * ((g0.1 : ℝ) / 2 ^ PP) := by push_cast; ring
      _ ≤ R.k * capMeasure F.d (F.x 0) := mul_le_mul_of_nonneg_left hm0.lo_le hk0
  · calc (R.k : ℝ) * capMeasure F.d (F.x 0) ≤ R.k * ((g0.2 : ℝ) / 2 ^ PP) :=
          mul_le_mul_of_nonneg_left hm0.le_hi hk0
      _ = (((R.k : Int) * g0.2 : Int) : ℝ) / 2 ^ PP := by push_cast; ring
      _ ≤ _ := div_le_div_int hub
      _ ≤ _ := hmj2.lo_le
  · calc (R.k : ℝ) * capMeasure F.d (F.x 1) ≤ R.k * ((g1.2 : ℝ) / 2 ^ PP) :=
          mul_le_mul_of_nonneg_left hm1.le_hi hk0
      _ = (((R.k : Int) * g1.2 : Int) : ℝ) / 2 ^ PP := by push_cast; ring
      _ < (twoPow PP : ℝ) / 2 ^ PP := div_lt_div_int hsmall
      _ = 1 := by rw [twoPow_cast, div_self twoP_pos.ne']

/-- **`rowData` is `Valid`** on the row's class, given the floors. -/
theorem rowData_valid (hF : F.famCheck = true) (hR : R.rowCheck F = true)
    (hf : ∀ i ≤ F.n, ∀ Ecode ∈ rowClass F.d R.k F.L,
      (R.fL.getD i 0 : ℝ) / 2 ^ PP ≤ G Ecode (F.x i)) :
    (rowData F R).Valid F.d (rowClass F.d R.k F.L) := by
  have hs := FamLit.shape_of_fam hF
  have hd := FamLit.three_le_d hs
  have hd2 : 2 ≤ F.d := by omega
  have hL := FamLit.two_le_L hs
  have hπ := Real.pi_pos
  have hhpos := FamLit.h_pos hs
  obtain ⟨hx0pos, hx0γ, hγx1, hx0half, hx1half, hLc, hLs, hsI⟩ := FamLit.x0_facts hF
  obtain ⟨hiθ1, hiθn, hiθ⟩ := FamLit.itheta_facts hF
  obtain ⟨hk1, -, -, -, -, -, -⟩ := row_facts hR
  obtain ⟨hJ, hf0, hjs, hub, hsmall⟩ := start_facts hF hR
  have hk0 : (0 : ℝ) ≤ R.k := by positivity
  have hγ0 := gamma0_pos
  have hγπ : gamma0 < π := by
    show Real.arccos (3 / 4) < π
    exact Real.arccos_lt_pi.2 (by norm_num)
  have hCmono := capMeasure_mono hd2
  refine
    { k_pos := hk1
      γ_pos := hγ0
      γ_lt := hγπ
      small := ?_
      θ0_mem := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
      class_code := fun Ecode hE => ⟨hE.1, hE.2.1, hE.2.2.1⟩
      class_hole := ?_
      φ_meas := measurable_kernelClamp F.d F.L
      φ_bdd := ⟨Real.sqrt 2 ^ F.d, kernelClamp_bdd hL⟩
      n_pos := FamLit.n_pos hs
      x0_pos := hx0pos
      x0 := hx0γ
      xn := FamLit.x_n hs
      x_mono := fun i hi => FamLit.x_mono' hs hi
      J_pos := FamLit.J_pos hs
      b_le := ?_
      s_le := ?_
      Ct_mem := fun t ht => ⟨capMeasure_nonneg' hd2 ht.1 ht.2, capMeasure_le_one' hd2 ht.1 ht.2⟩
      Ct_pi := capMeasure_pi hd2
      Ct_close := fun t _ => by
        change |capMeasure F.d t - capMeasure F.d t| ≤ 0
        simp
      chat_ge := ?_
      D_sup := ?_
      D_range := fun i hi => by
        rw [show (rowData F R).D = Finset.Ico F.itheta (F.n + 1) from rfl, Finset.mem_Ico] at hi
        change 1 ≤ i ∧ i ≤ F.n
        exact ⟨by omega, by omega⟩
      f_mem := fun i hi =>
        ⟨(band_facts hF hR hi).2.2.2.2.2.1, (band_facts hF hR hi).2.2.2.2.2.2.1⟩
      f_le := fun i hi Ecode hE => hf i hi Ecode hE
      js_ge := ?_
      js_le := ?_
      ubar0_ge := ?_ }
  · -- `k C_d(γ₀/2) ≤ k C_d(x₁) < 1`
    show (R.k : ℝ) * capMeasure F.d (gamma0 / 2) < 1
    have := hCmono ⟨by linarith, by linarith⟩
      ⟨FamLit.x_nonneg' F 1, FamLit.x_le_pi hs (FamLit.n_pos hs)⟩ hγx1
    calc (R.k : ℝ) * capMeasure F.d (gamma0 / 2) ≤ R.k * capMeasure F.d (F.x 1) :=
          mul_le_mul_of_nonneg_left this hk0
      _ < 1 := hsmall
  · -- the hole: `ζ(E) ≤ t(L)` gives `u` with `α_E(u) ≥ arccos t(L)`
    intro Ecode hE
    obtain ⟨hcard, hunit, -, hζ⟩ := hE
    have ht := FamLit.tHole_mem hL
    rw [zeta_le_iff (by omega) Ecode (by linarith [ht.1])] at hζ
    obtain ⟨u, hu1, hu⟩ := hζ
    refine ⟨⟨u, by simpa using hu1⟩, ?_⟩
    have hne : Ecode.Nonempty := Finset.card_pos.1 (by rw [hcard]; exact hk1)
    exact arccos_le_alphaE hne hunit hu1 hu
  · intro i hi t ht
    show F.b i ≤ kernelClamp F.d F.L t
    rw [kernelClamp_eq ((FamLit.x_nonneg' F i).trans ht.1)]
    exact FamLit.b_le_kernel hF hi ht
  · -- `s`
    show (R.k : ℝ) * ((F.sInt : ℝ) / 2 ^ PP) ≤
      R.k * ∫ t in (0 : ℝ)..F.x 0, kernelClamp F.d F.L t * capDensity F.d t
    apply mul_le_mul_of_nonneg_left _ hk0
    have hcongr : ∫ t in (0 : ℝ)..F.x 0, kernelClamp F.d F.L t * capDensity F.d t =
        ∫ t in (0 : ℝ)..F.x 0, wKernel F.d F.L t * capDensity F.d t := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hx0pos.le] at ht
      show kernelClamp F.d F.L t * capDensity F.d t = wKernel F.d F.L t * capDensity F.d t
      rw [kernelClamp_eq ht.1]
    rw [hcongr, s_closed_form hd hL hx0pos.le hx0half hLc hLs]
    exact hsI
  · -- `ĉ_i`
    intro i hi
    obtain ⟨hmM, hMJ, hceil, -⟩ := band_facts hF hR hi
    show π - F.x i ≤ _ ∨ (R.k * capMeasure F.d (F.x i) < 1 ∧
      capInv F.d (R.k * capMeasure F.d (F.x i)) - F.x i ≤ _) ∨ _
    rcases hceil with hMJ' | ⟨hlt, hle⟩
    · left
      show π - F.x i ≤ ((R.ML.getD i F.J : ℝ) - (F.nodes.getD i F.J : ℝ)) * F.h
      rw [hMJ', sub_mul, FamLit.J_mul_h hs, FamLit.x_def]
    · right; left
      refine ⟨hlt, ?_⟩
      show capInv F.d (R.k * capMeasure F.d (F.x i)) - F.x i ≤
        ((R.ML.getD i F.J : ℝ) - (F.nodes.getD i F.J : ℝ)) * F.h
      have hMπ : (R.ML.getD i F.J : ℝ) * F.h ≤ π := FamLit.grid_le_pi hs hMJ
      have := capInv_le_of_le_capMeasure hd2 (mul_nonneg hk0 (capMeasure_nonneg' hd2
        (FamLit.x_nonneg' F i) (FamLit.x_le_pi hs hi))) (by positivity) hMπ hle
      rw [sub_mul, ← FamLit.x_def]
      linarith
  · -- `𝒟 ⊇ {i : k C_d(x_i) ≥ 1, x_i ≥ θ₀}`
    intro i hi1 hin hkC hθ
    change i ≤ F.n at hin
    show i ∈ Finset.Ico F.itheta (F.n + 1)
    rw [Finset.mem_Ico]
    refine ⟨?_, by omega⟩
    by_contra hlt
    push Not at hlt
    have := hiθ i hlt
    exact absurd hθ (not_le.2 this)
  · -- `a₀ ≤ j_s`: `f₀ = 0`, so `a₀ = 0`
    show ⌊(capInv F.d ((R.fL.getD 0 0 : ℝ) / 2 ^ PP) - F.x 0) / F.h⌋₊ ≤ R.js
    rw [hf0]
    simp only [Int.cast_zero, zero_div, capInv_zero' hd2, zero_sub]
    rw [Nat.floor_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hhpos.le)]
    exact Nat.zero_le _
  · -- `j_s h ≤ u₀`
    show (R.js : ℝ) ≤ (capInv F.d (R.k * capMeasure F.d (F.x 0)) - F.x 0) / F.h
    rw [le_div_iff₀ hhpos]
    have hxpi : ((F.nodes.getD 0 F.J + R.js : ℕ) : ℝ) * F.h ≤ π :=
      FamLit.grid_le_pi hs (by omega)
    have := le_capInv_of_capMeasure_le (d := F.d) (by positivity) hxpi hjs
    push_cast at this
    linarith [FamLit.x_def F 0]
  · -- `u₀ ≤ ū₀ = (j_s + 2) h`
    show capInv F.d (R.k * capMeasure F.d (F.x 0)) - F.x 0 ≤ ((R.js : ℝ) + 2) * F.h
    have hxpi : ((F.nodes.getD 0 F.J + R.js + 2 : ℕ) : ℝ) * F.h ≤ π := FamLit.grid_le_pi hs hJ
    have := capInv_le_of_le_capMeasure hd2 (mul_nonneg hk0 (capMeasure_nonneg' hd2 hx0pos.le
      (FamLit.x_le_pi hs (Nat.zero_le _)))) (by positivity) hxpi hub
    push_cast at this
    linarith [FamLit.x_def F 0]

end RowLit

/-! ### From the certificate to the row's bound -/

namespace RowLit

variable {F : FamLit} {R : RowLit}

/-- The certificate's shape against the data, per band `i < n`: `b_i`, `Ĝ_i = bandG C̄ m_i`, `a_i`,
`c_i ≥ M_i − m_i` (a larger `c` only admits more paths, so it is sound; the generator ships
`c_i = J` where there is no Boole ceiling), `[i ∈ 𝒟]`. -/
def bandsMatchAt (F : FamLit) (R : RowLit) (C : DPCert) (i : ℕ) : Bool :=
  opt C.bands[i]? fun B => opt F.nodes[i]? fun m => opt F.bL[i]? fun b => opt R.aL[i]? fun a =>
  opt R.ML[i]? fun M =>
    decide (B.b = b) && decide (B.G = bandG F.Cbar m) && decide (B.a = a) &&
      decide (M - m ≤ B.c) && decide (B.inD = decide (F.itheta ≤ i))

/-- Scale `p`, `J`, `j_s`, `s = k·sInt`, `Δ`, the target, `[n ∈ 𝒟]`, `n` bands, each matching. -/
def bandsMatch (F : FamLit) (R : RowLit) (C : DPCert) : Bool :=
  decide (C.p = PP) && decide (C.J = F.J) && decide (C.js = R.js) &&
  decide (C.s = R.k * F.sInt) && decide (C.deltaHi = R.deltaHi) && decide (C.target = R.target) &&
  decide (C.lastInD = decide (F.itheta ≤ F.n)) && decide (C.bands.length = F.n) &&
  allIdx (R.bandsMatchAt F C) F.n

theorem bandsMatch_facts {C : DPCert} (hB : R.bandsMatch F C = true) :
    C.p = PP ∧ C.J = F.J ∧ C.js = R.js ∧ C.s = R.k * F.sInt ∧ C.deltaHi = R.deltaHi ∧
    C.target = R.target ∧ C.lastInD = decide (F.itheta ≤ F.n) ∧ C.bands.length = F.n ∧
    ∀ i < F.n, R.bandsMatchAt F C i = true := by
  unfold bandsMatch at hB
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hB
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := hB
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, allIdx_sound h9⟩

theorem band_of_match (hF : F.famCheck = true) (hR : R.rowCheck F = true) {C : DPCert}
    (hB : R.bandsMatch F C = true) {i : ℕ} {B : Band} (hi : C.bands[i]? = some B) :
    i < F.n ∧ B.b = F.bL.getD i 0 ∧ B.G = bandG F.Cbar (F.nodes.getD i F.J) ∧
    B.a = R.aL.getD i 0 ∧ R.ML.getD i F.J - F.nodes.getD i F.J ≤ B.c ∧
    B.inD = decide (F.itheta ≤ i) := by
  have hs := FamLit.shape_of_fam hF
  obtain ⟨-, -, -, -, -, -, -, hlen, hall⟩ := bandsMatch_facts hB
  have hin : i < F.n := by
    obtain ⟨h, -⟩ := List.getElem?_eq_some_iff.1 hi
    omega
  have h := hall i hin
  unfold bandsMatchAt at h
  obtain ⟨B', hB', h⟩ := opt_eq_true h
  rw [hi] at hB'
  obtain rfl := Option.some.inj hB'
  obtain ⟨m, hm, h⟩ := opt_eq_true h
  rw [FamLit.nodes_some hs hin.le] at hm
  obtain rfl := Option.some.inj hm
  obtain ⟨b, hb, h⟩ := opt_eq_true h
  rw [FamLit.bL_some hs hin] at hb
  obtain rfl := Option.some.inj hb
  obtain ⟨a, ha, h⟩ := opt_eq_true h
  rw [aL_some hR hin.le] at ha
  obtain rfl := Option.some.inj ha
  obtain ⟨M, hM, h⟩ := opt_eq_true h
  rw [ML_some hR hin.le] at hM
  obtain rfl := Option.some.inj hM
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨hin, h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem tvSumIdx_eq (bL gL : List Int) (m : ℕ) :
    tvSumIdx bL gL m =
      ∑ i ∈ Finset.range m, |bL.getD i 0 - bL.getD (i + 1) 0| * gL.getD (i + 1) 0 := by
  induction m with
  | zero => simp [tvSumIdx]
  | succ m ih => rw [tvSumIdx, ih, Finset.sum_range_succ]

/-- `(min a (J/2)) h = min (a h) (π/2)` (`J` even). -/
theorem min_half (hs : F.shapeCheck = true) (a : ℕ) :
    ((min a (F.J / 2) : ℕ) : ℝ) * F.h = min ((a : ℝ) * F.h) (π / 2) := by
  have hhpos := FamLit.h_pos hs
  have hhalf : ((F.J / 2 : ℕ) : ℝ) * F.h = π / 2 := by
    rw [← FamLit.J_mul_h hs]
    have h2 : ((F.J / 2 : ℕ) : ℝ) = F.J / 2 := by
      rw [eq_div_iff (by norm_num), mul_comm]
      exact_mod_cast FamLit.J_even hs
    rw [h2]; ring
  rw [← hhalf]
  rcases le_total a (F.J / 2) with h | h
  · rw [min_eq_left h, min_eq_left (mul_le_mul_of_nonneg_right (by exact_mod_cast h) hhpos.le)]
  · rw [min_eq_right h, min_eq_right (mul_le_mul_of_nonneg_right (by exact_mod_cast h) hhpos.le)]

/-- **`Δ ≤ Δ_lit / 2^p`.** -/
theorem delta_le (hF : F.famCheck = true) (hR : R.rowCheck F = true) :
    (rowData F R).Delta F.d ≤ (R.deltaHi : ℝ) / 2 ^ PP := by
  have hs := FamLit.shape_of_fam hF
  have hhpos := FamLit.h_pos hs
  have hπ := Real.pi_pos
  have hdc := (row_facts hR).2.2.2.2.2.2
  unfold deltaCheck at hdc
  simp only [Bool.and_eq_true, decide_eq_true_eq, ile_iff] at hdc
  obtain ⟨⟨hbl, hgl⟩, hΔ⟩ := hdc
  obtain ⟨hJ, -, -, -, -⟩ := start_facts hF hR
  -- `g_0 ≤ 2 gL[0]/2^p`
  have hg0 : (rowData F R).g F.d 0 ≤ 2 * ((R.gL.getD 0 0 : ℝ) / 2 ^ PP) := by
    obtain ⟨-, -, -, -, -, -, -, hgi⟩ := band_facts hF hR (Nat.zero_le F.n)
    rw [if_pos rfl] at hgi
    have hub : F.x 0 + ((R.js : ℝ) + 2) * F.h =
        ((F.nodes.getD 0 F.J + R.js + 2 : ℕ) : ℝ) * F.h := by
      rw [FamLit.x_def]; push_cast; ring
    have hsup := sSup_capDensity_le (d := F.d) (a := F.x 0)
      (b := ((F.nodes.getD 0 F.J + R.js + 2 : ℕ) : ℝ) * F.h) (FamLit.x_nonneg' F 0)
      (by rw [FamLit.x_def]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega :
            F.nodes.getD 0 F.J ≤ F.nodes.getD 0 F.J + R.js + 2)) hhpos.le)
      (FamLit.grid_le_pi hs hJ)
    rw [← min_half hs] at hsup
    have hU : (rowData F R).U R.js = R.js * F.h := rfl
    have hg0e : (rowData F R).g F.d 0 = (0 + (((R.js : ℝ) + 2) * F.h - (rowData F R).U R.js) *
        sSup (capDensity F.d '' Icc (F.x 0) (F.x 0 + ((R.js : ℝ) + 2) * F.h))) := by
      unfold DPData.g; rw [if_pos rfl]; rfl
    rw [hg0e, hU, hub]
    have : ((R.js : ℝ) + 2) * F.h - R.js * F.h = 2 * F.h := by ring
    rw [this, zero_add]
    calc 2 * F.h * sSup (capDensity F.d ''
          Icc (F.x 0) (((F.nodes.getD 0 F.J + R.js + 2 : ℕ) : ℝ) * F.h))
        ≤ 2 * F.h * capDensity F.d ((min (F.nodes.getD 0 F.J + R.js + 2) (F.J / 2) : ℕ) * F.h) :=
          mul_le_mul_of_nonneg_left hsup (by positivity)
      _ = 2 * (F.h * capDensity F.d
          ((min (F.nodes.getD 0 F.J + R.js + 2) (F.J / 2) : ℕ) * F.h)) := by ring
      _ ≤ 2 * ((R.gL.getD 0 0 : ℝ) / 2 ^ PP) := mul_le_mul_of_nonneg_left hgi (by norm_num)
  -- `g_i ≤ gL[i]/2^p` for `1 ≤ i ≤ n`
  have hg : ∀ i, 1 ≤ i → i ≤ F.n → (rowData F R).g F.d i ≤ (R.gL.getD i 0 : ℝ) / 2 ^ PP := by
    intro i hi1 hin
    obtain ⟨hmM, hMJ, -, -, -, -, -, hgi⟩ := band_facts hF hR hin
    rw [if_neg (by omega)] at hgi
    have hchat : F.x i + (((R.ML.getD i F.J : ℕ) : ℝ) - ((F.nodes.getD i F.J : ℕ) : ℝ)) * F.h =
        (R.ML.getD i F.J : ℝ) * F.h := by rw [FamLit.x_def]; ring
    have hMπ : (R.ML.getD i F.J : ℝ) * F.h ≤ π := FamLit.grid_le_pi hs hMJ
    have hgie : (rowData F R).g F.d i = 0 + F.h * sSup (capDensity F.d ''
        Icc (F.x i) (min π (F.x i + (((R.ML.getD i F.J : ℕ) : ℝ) -
          ((F.nodes.getD i F.J : ℕ) : ℝ)) * F.h))) := by
      unfold DPData.g; rw [if_neg (by omega : i ≠ 0)]; rfl
    rw [hgie, zero_add, hchat, min_eq_right hMπ]
    have hsup := sSup_capDensity_le (d := F.d) (a := F.x i) (b := (R.ML.getD i F.J : ℝ) * F.h)
      (FamLit.x_nonneg' F i)
      (by rw [FamLit.x_def]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hmM) hhpos.le) hMπ
    rw [← min_half hs] at hsup
    calc F.h * sSup (capDensity F.d '' Icc (F.x i) ((R.ML.getD i F.J : ℝ) * F.h))
        ≤ F.h * capDensity F.d ((min (R.ML.getD i F.J) (F.J / 2) : ℕ) * F.h) :=
          mul_le_mul_of_nonneg_left hsup hhpos.le
      _ ≤ _ := hgi
  -- assemble
  unfold DPData.Delta
  simp only [rowData]
  have h1 : |F.b 0| * (rowData F R).g F.d 0 ≤
      |(F.bL.getD 0 0 : ℝ)| / 2 ^ PP * (2 * ((R.gL.getD 0 0 : ℝ) / 2 ^ PP)) := by
    rw [show F.b 0 = (F.bL.getD 0 0 : ℝ) / 2 ^ PP from rfl, abs_div, abs_of_pos twoP_pos]
    exact mul_le_mul_of_nonneg_left hg0 (by positivity)
  have h2 : ∑ i ∈ Finset.Ico 1 F.n, |F.b (i - 1) - F.b i| * (rowData F R).g F.d i ≤
      ∑ i ∈ Finset.Ico 1 F.n, |(F.bL.getD (i - 1) 0 : ℝ) - F.bL.getD i 0| / 2 ^ PP *
        ((R.gL.getD i 0 : ℝ) / 2 ^ PP) := by
    apply Finset.sum_le_sum
    intro i hi
    rw [Finset.mem_Ico] at hi
    rw [show F.b (i - 1) - F.b i = ((F.bL.getD (i - 1) 0 : ℝ) - F.bL.getD i 0) / 2 ^ PP by
      simp only [FamLit.b]; ring, abs_div, abs_of_pos twoP_pos]
    exact mul_le_mul_of_nonneg_left (hg i hi.1 hi.2.le) (by positivity)
  have hsum : ∑ i ∈ Finset.Ico 1 F.n, |(F.bL.getD (i - 1) 0 : ℝ) - F.bL.getD i 0| / 2 ^ PP *
      ((R.gL.getD i 0 : ℝ) / 2 ^ PP) =
      ((tvSumIdx F.bL R.gL (F.n - 1) : Int) : ℝ) / 2 ^ PP / 2 ^ PP := by
    rw [tvSumIdx_eq, Finset.sum_Ico_eq_sum_range]
    push_cast
    rw [Finset.sum_div, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi
    rw [show 1 + i - 1 = i by omega, show 1 + i = i + 1 by omega]
    ring
  have hΔ' : ((2 * |F.bL.getD 0 0| * R.gL.getD 0 0 + tvSumIdx F.bL R.gL (F.n - 1) : Int) : ℝ) ≤
      ((R.deltaHi * twoPow PP : Int) : ℝ) := by exact_mod_cast hΔ
  push_cast at hΔ'
  rw [twoPow_cast] at hΔ'
  calc |F.b 0| * (rowData F R).g F.d 0 +
        ∑ i ∈ Finset.Ico 1 F.n, |F.b (i - 1) - F.b i| * (rowData F R).g F.d i
      ≤ |(F.bL.getD 0 0 : ℝ)| / 2 ^ PP * (2 * ((R.gL.getD 0 0 : ℝ) / 2 ^ PP)) +
        ((tvSumIdx F.bL R.gL (F.n - 1) : Int) : ℝ) / 2 ^ PP / 2 ^ PP := by
        rw [← hsum]; exact add_le_add h1 h2
    _ = (2 * |(F.bL.getD 0 0 : ℝ)| * (R.gL.getD 0 0 : ℝ) +
        ((tvSumIdx F.bL R.gL (F.n - 1) : Int) : ℝ)) / 2 ^ PP / 2 ^ PP := by
        field_simp
    _ ≤ (R.deltaHi : ℝ) * 2 ^ PP / 2 ^ PP / 2 ^ PP := by gcongr
    _ = (R.deltaHi : ℝ) / 2 ^ PP := by field_simp

/-- **The row's bound**: a certified row gives `target / 2^p ≤ ∫ w_L(α_E) dω` on its class. -/
theorem row_bound (hF : F.famCheck = true) (hR : R.rowCheck F = true) {C : DPCert}
    (hB : R.bandsMatch F C = true) (hC : dpCheck C = true)
    (hf : ∀ i ≤ F.n, ∀ Ecode ∈ rowClass F.d R.k F.L,
      (R.fL.getD i 0 : ℝ) / 2 ^ PP ≤ G Ecode (F.x i)) :
    ∀ Ecode ∈ rowClass F.d R.k F.L,
      (R.target : ℝ) / 2 ^ PP ≤ ∫ u, wKernel F.d F.L (alphaE Ecode (u : E F.d)) ∂(omega F.d) := by
  have hs := FamLit.shape_of_fam hF
  have hd := FamLit.three_le_d hs
  have hd2 : 2 ≤ F.d := by omega
  have hhpos := FamLit.h_pos hs
  obtain ⟨hp, hJ, hjs, hsC, hΔ, htgt, hlast, hlen, -⟩ := bandsMatch_facts hB
  have hV := rowData_valid hF hR hf
  intro Ecode hE
  have hcongr : ∫ u, wKernel F.d F.L (alphaE Ecode (u : E F.d)) ∂(omega F.d) =
      ∫ u, (rowData F R).φ (alphaE Ecode (u : E F.d)) ∂(omega F.d) := by
    apply integral_congr_ae
    filter_upwards with u
    show wKernel F.d F.L (alphaE Ecode (u : E F.d)) = kernelClamp F.d F.L (alphaE Ecode (u : E F.d))
    rw [kernelClamp_eq (alphaE_nonneg _ _)]
  rw [hcongr, ← htgt, ← hp]
  refine dp_row_sound hd C hC (rowData F R) _ hV ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ Ecode hE
  · exact hlen.symm
  · exact hJ.symm
  · exact hjs.symm
  · intro i B hi
    obtain ⟨-, hb, -⟩ := band_of_match hF hR hB hi
    rw [hp, hb]; rfl
  · intro i j B g hi hg
    obtain ⟨hin, -, hG, -⟩ := band_of_match hF hR hB hi
    rw [hG] at hg
    have hCl := FamLit.Cbar_length hs
    have hjJ : j < F.Cbar.length := by
      by_contra hlt
      push Not at hlt
      rw [List.getElem?_eq_none_iff.2 (by rw [bandG_length]; exact hlt)] at hg
      exact absurd hg (by simp)
    rw [bandG_getElem? _ _ _ hjJ, hCl, Nat.add_sub_cancel] at hg
    have hm := (FamLit.grid_facts hF).2.2.1 _ _ hg
    -- `Ĝ_i(j) = C_d(min{(j + m_i) h, π}) = C_d(min{j + m_i, J} h)`
    have hGhat : (rowData F R).Ghat i j =
        capMeasure F.d ((min (j + F.nodes.getD i F.J) F.J : ℕ) * F.h) := by
      change capMeasure F.d (min ((j : ℝ) * F.h + F.x i) π) = _
      congr 1
      rw [FamLit.x_def, ← FamLit.J_mul_h hs]
      rcases le_total (j + F.nodes.getD i F.J) F.J with h | h
      · have h' : (j : ℝ) + F.nodes.getD i F.J ≤ F.J := by exact_mod_cast h
        rw [← add_mul, min_eq_left h, min_eq_left (mul_le_mul_of_nonneg_right h' hhpos.le)]
        push_cast; ring
      · have h' : (F.J : ℝ) ≤ j + F.nodes.getD i F.J := by exact_mod_cast h
        rw [← add_mul, min_eq_right h, min_eq_right (mul_le_mul_of_nonneg_right h' hhpos.le)]
    rw [hGhat, hp]
    exact ⟨hm.lo_le, hm.le_hi⟩
  · intro i B hi1 hi
    obtain ⟨hin, -, -, ha, -⟩ := band_of_match hF hR hB hi
    obtain ⟨-, -, -, haJ, hfloor, -⟩ := band_facts hF hR hin.le
    rw [ha]
    show R.aL.getD i 0 ≤ ⌊(capInv F.d ((R.fL.getD i 0 : ℝ) / 2 ^ PP) - F.x i) / F.h⌋₊
    rcases hfloor with ha0 | hfloor
    · rw [ha0]; exact Nat.zero_le _
    · apply Nat.le_floor
      rw [le_div_iff₀ hhpos]
      have hxpi : ((R.aL.getD i 0 + F.nodes.getD i F.J : ℕ) : ℝ) * F.h ≤ π :=
        FamLit.grid_le_pi hs haJ
      have := le_capInv_of_capMeasure_le (d := F.d) (by positivity) hxpi hfloor
      push_cast at this
      rw [FamLit.x_def]
      linarith
  · intro i B hi1 hi
    obtain ⟨hin, -, -, -, hc, -⟩ := band_of_match hF hR hB hi
    obtain ⟨hmM, -⟩ := band_facts hF hR hin.le
    show min F.J ⌈(((R.ML.getD i F.J : ℕ) : ℝ) - ((F.nodes.getD i F.J : ℕ) : ℝ)) * F.h / F.h⌉₊ ≤ _
    rw [mul_div_assoc, div_self hhpos.ne', mul_one, ← Nat.cast_sub hmM, Nat.ceil_natCast]
    exact (min_le_right _ _).trans hc
  · intro i B hi1 hi hD
    obtain ⟨-, -, -, -, -, hinD⟩ := band_of_match hF hR hB hi
    rw [hinD, decide_eq_true_eq]
    rw [show (rowData F R).D = Finset.Ico F.itheta (F.n + 1) from rfl, Finset.mem_Ico] at hD
    exact hD.1
  · intro hD
    rw [hlen] at hD
    rw [show (rowData F R).D = Finset.Ico F.itheta (F.n + 1) from rfl, Finset.mem_Ico] at hD
    rw [hlast, decide_eq_true_eq]
    exact hD.1
  · rw [hsC, hp]; push_cast; rw [mul_div_assoc]; exact le_rfl
  · rw [hΔ, hp]; exact delta_le hF hR

end RowLit

/-! ### Odds and ends for the generated glue -/

/-- With every `f_i = 0` (FW off) the floor hypothesis of `row_bound` is `G_E ≥ 0`. -/
theorem hf_of_zero {F : FamLit} {R : RowLit} (hz : R.fL.all (· == 0) = true) :
    ∀ i ≤ F.n, ∀ Ecode ∈ rowClass F.d R.k F.L,
      (R.fL.getD i 0 : ℝ) / 2 ^ PP ≤ G Ecode (F.x i) := by
  intro i _ Ecode _
  have h0 : R.fL.getD i 0 = 0 := by
    rw [List.all_eq_true] at hz
    rw [List.getD_eq_getElem?_getD]
    rcases h : R.fL[i]? with _ | v
    · rfl
    · have := hz v (List.mem_of_getElem? h)
      simpa using this
  rw [h0]
  simp only [Int.cast_zero, zero_div]
  exact G_nonneg Ecode _

theorem kappa_four : kappa 4 = π ^ 2 / 2 := by
  rw [show (4 : ℕ) = 2 + 2 from rfl, kappa_add_two, kappa_two]; push_cast; ring

theorem kappa_five : kappa 5 = 8 * π ^ 2 / 15 := by
  rw [show (5 : ℕ) = 3 + 2 from rfl, kappa_add_two, kappa_three]; push_cast; ring

theorem kappa_six : kappa 6 = π ^ 3 / 6 := by
  rw [show (6 : ℕ) = 4 + 2 from rfl, kappa_add_two, kappa_four]; push_cast; ring

theorem kappa_seven : kappa 7 = 16 * π ^ 3 / 105 := by
  rw [show (7 : ℕ) = 5 + 2 from rfl, kappa_add_two, kappa_five]; push_cast; ring

theorem T_six : T 6 = 32 / (5 * π) := by
  unfold T K
  rw [show (6 - 1 : ℕ) = 5 from rfl, kappa_six, kappa_five]
  have := Real.pi_pos
  field_simp
  ring

theorem T_seven : T 7 = 35 / 16 := by
  unfold T K
  rw [show (7 - 1 : ℕ) = 6 from rfl, kappa_seven, kappa_six]
  have := Real.pi_pos
  field_simp
  ring

/-- The numeric upper bound the generator uses for `T_6` (`3.141592 < π`). -/
theorem T_six_lt : T 6 < 32 / (5 * 3.141592) := by
  rw [T_six]
  have := Real.pi_gt_d6
  apply div_lt_div_of_pos_left (by norm_num) (by norm_num) (by linarith)

end Sausage.Small.DP
