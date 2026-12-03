module

public import SausageLean.Small.DPRowData
public import SausageLean.Small.DPCertBarDefs
public import SausageLean.DPMid.Eval

@[expose] public section

/-!
# A DP row at general `d` as `DPData`, from the facts its certificate gives

Part (a) of the DP lower bounds at `8 ≤ d ≤ 41` is discharged row by row through `dp_row_sound`
(`Small/DPSound.lean`, `d`-generic), as the rows at `d ≤ 7` are (`Small/DPRowData.lean`). This
file is that file's semantic layer with three changes:

* nothing here fixes `d`: the facts a family must supply (`FamFacts`: the grid table `C̄`
  encloses `C_d`, the band coefficients, `x₀`, `s`, `i_θ`, the slope table) are hypotheses, and
  the Boolean gates that establish them for a generated family are in `DPMid/Gates.lean`;
* the start needs no relative precision: `ū₀ = j_u h` with `j_u` shipped by the row
  (`RowFacts.start`: `k C_d(x₀) ≤ C_d((m₀ + j_u) h)`), and `j_s` may be `0`
  (`C_d(x₀) ≤ k C_d(x₀)` holds for every `k ≥ 1`); so `g₀ = (j_u − j_s) h sup C_d′`;
* the certificate is a `DPCertBar` (one grid table plus per-band offsets).

The scale of every literal is `2^PM`, `PM = 48`.
-/

namespace Sausage.AllD.DPMid

open Sausage Sausage.Cert Sausage.Cert.DI Sausage.Small.DP Real Set MeasureTheory
open scoped RealInnerProductSpace

/-- The scale of every row literal. -/
def PM : ℕ := 48

/-- The literals of a family `(d, J, step)`: `L = Lnum/Lden`, the nodes `m_0 < … < m_n = J`, the
grid tables `C̄`, `cos`, `sin` (`J + 1` entries each), the band coefficients `bL`, `s` per unit
`k` (`sInt`), `i_θ`, the slope table `gTab` (`gTab[m] ≥ h C_d′(m h)` for `m ≤ J/2`), and an
enclosure `invZ` of `1/∫_0^π sin^{d−2}` at scale `2^64` (checked by the family gate). -/
structure FamG where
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
  gTab : List Int
  invZ : Int × Int

/-- The literals of a row: `k`, `j_s`, `j_u`, the Boole ceilings `ML`, the floors `aL`/`fL`, the
slope bounds `gL`, `Δ`, the target, and `cnt` (per node, the number of FW pieces the floor `f_i`
adds to `f_{i−1}`; read by `DPMid/FW.lean`). -/
structure RowG where
  k : ℕ
  js : ℕ
  ju : ℕ
  ML : List ℕ
  aL : List ℕ
  fL : List Int
  gL : List Int
  deltaHi : Int
  target : Int
  cnt : List ℕ

namespace FamG

variable (F : FamG)

/-- `n`, the number of bands. -/
def n : ℕ := F.nodes.length - 1
/-- `L` as a real. -/
noncomputable def L : ℝ := (F.Lnum : ℝ) / F.Lden
/-- `h = π/J`. -/
noncomputable def h : ℝ := π / F.J
/-- `x_i = m_i h` (junk off the range). -/
noncomputable def x (i : ℕ) : ℝ := ((F.nodes.getD i F.J : ℕ) : ℝ) * F.h
/-- `b_i` (junk `0` off the range). -/
noncomputable def b (i : ℕ) : ℝ := ((F.bL.getD i 0 : Int) : ℝ) / 2 ^ PM

/-- The shape: `n ≥ 1`, strictly increasing nodes ending at `J`, `C̄` of length `J + 1`, `bL` of
length `n`, `3 ≤ d`, `J ≥ 2` even, `L ≥ 2` (`Lnum ≥ 2 Lden`, `Lden ≥ 1`). -/
def shapeCheck : Bool :=
  decide (1 ≤ F.n) && decide (F.nodes.Pairwise (· < ·)) &&
  decide (F.nodes.getLast? = some F.J) && decide (F.Cbar.length = F.J + 1) &&
  decide (F.bL.length = F.n) && decide (3 ≤ F.d) && decide (2 ≤ F.J) &&
  decide (F.J % 2 = 0) && decide (1 ≤ F.Lden) && decide (2 * (F.Lden : Int) ≤ F.Lnum)

variable {F}

theorem shape_facts (h : F.shapeCheck = true) :
    1 ≤ F.n ∧ F.nodes.Pairwise (· < ·) ∧ F.nodes.getLast? = some F.J ∧ F.Cbar.length = F.J + 1 ∧
    F.bL.length = F.n ∧ 3 ≤ F.d ∧ 2 ≤ F.J ∧ F.J % 2 = 0 ∧ 1 ≤ F.Lden ∧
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

theorem three_le_d (h : F.shapeCheck = true) : 3 ≤ F.d := (shape_facts h).2.2.2.2.2.1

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
  unfold FamG.h; exact div_pos Real.pi_pos (by exact_mod_cast J_pos h)

theorem J_mul_h (h : F.shapeCheck = true) : (F.J : ℝ) * F.h = π := by
  unfold FamG.h
  have : (F.J : ℝ) ≠ 0 := by exact_mod_cast (J_pos h).ne'
  rw [mul_comm]; exact div_mul_cancel₀ π this

theorem x_eq (F : FamG) (i : ℕ) : F.x i = ((F.nodes.getD i F.J : ℕ) : ℝ) * π / F.J := by
  unfold x FamG.h; ring

theorem x_def (F : FamG) (i : ℕ) : F.x i = ((F.nodes.getD i F.J : ℕ) : ℝ) * F.h := rfl

theorem x_nonneg' (F : FamG) (i : ℕ) : 0 ≤ F.x i := by
  unfold x FamG.h; positivity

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
  unfold FamG.h; ring

end FamG

/-! ### The facts a certified family and a certified row supply -/

/-- **What a certified family gives.** -/
structure FamFacts (F : FamG) : Prop where
  shape : F.shapeCheck = true
  Cbar_mem : ∀ (m : ℕ) (g : Int × Int), F.Cbar[m]? = some g →
    Mem PM ⟨g.1, g.2⟩ (capMeasure F.d (m * F.h))
  x0 : 0 < F.x 0 ∧ F.x 0 ≤ gamma0 / 2 ∧ gamma0 / 2 ≤ F.x 1 ∧ F.x 0 < π / 2 ∧ F.x 1 ≤ π / 2 ∧
    F.L ≤ 2 * Real.sqrt 2 * cos (F.x 0) ∧ F.L * sin (F.x 0) ≤ 2 * cos (F.x 0) ∧
    (F.sInt : ℝ) / 2 ^ PM ≤
      (F.L / 2) ^ F.d * tan (F.x 0) ^ (F.d - 1) /
        ((F.d - 1 : ℕ) * ∫ t in (0 : ℝ)..π, sin t ^ (F.d - 2))
  itheta : 1 ≤ F.itheta ∧ F.itheta ≤ F.n ∧ ∀ i < F.itheta, F.x i < Real.arccos (tHole F.L)
  bker : ∀ i < F.n, ∀ t ∈ Icc (F.x i) (F.x (i + 1)), F.b i ≤ wKernel F.d F.L t
  gTab : ∀ m ≤ F.J / 2, ∃ v : Int, F.gTab[m]? = some v ∧
    F.h * capDensity F.d (m * F.h) ≤ (v : ℝ) / 2 ^ PM

/-- **What a certified row gives**, per node `i ≤ n`: `m_i ≤ M_i ≤ J` and Boole's ceiling; the
floor index `a_i` and `f_i ∈ [0, 1]`; the slope bound `g_i`. At the start: `j_s < j_u`,
`m₀ + j_u ≤ J`, `f₀ = 0`, `C_d((m₀ + j_s) h) ≤ k C_d(x₀) ≤ C_d((m₀ + j_u) h)`,
`k C_d(x₁) < 1`. And the total-variation sum is at most `Δ`. -/
structure RowFacts (F : FamG) (R : RowG) : Prop where
  k_pos : 1 ≤ R.k
  band : ∀ i ≤ F.n,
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
          else min (R.ML.getD i F.J) (F.J / 2) : ℕ) * F.h) ≤ (R.gL.getD i 0 : ℝ) / 2 ^ PM
  start : F.nodes.getD 0 F.J + R.ju ≤ F.J ∧ R.js < R.ju ∧ R.fL.getD 0 0 = 0 ∧
    capMeasure F.d ((F.nodes.getD 0 F.J + R.js : ℕ) * F.h) ≤ R.k * capMeasure F.d (F.x 0) ∧
    R.k * capMeasure F.d (F.x 0) ≤ capMeasure F.d ((F.nodes.getD 0 F.J + R.ju : ℕ) * F.h) ∧
    R.k * capMeasure F.d (F.x 1) < 1
  delta : (((R.ju - R.js : ℕ) : Int) * |F.bL.getD 0 0| * R.gL.getD 0 0 +
    RowLit.tvSumIdx F.bL R.gL (F.n - 1) : Int) ≤ R.deltaHi * twoPow PM

/-! ### The data -/

/-- **The `DPData` of a row.** -/
noncomputable def rowData (F : FamG) (R : RowG) : DPData where
  k := R.k
  γ := gamma0
  θ0 := Real.arccos (tHole F.L)
  φ := kernelClamp F.d F.L
  n := F.n
  x := F.x
  J := F.J
  b := F.b
  s := R.k * ((F.sInt : ℝ) / 2 ^ PM)
  Ct := capMeasure F.d
  ε := 0
  chat := fun i => (((R.ML.getD i F.J : ℕ) : ℝ) - ((F.nodes.getD i F.J : ℕ) : ℝ)) * F.h
  D := Finset.Ico F.itheta (F.n + 1)
  f := fun i => ((R.fL.getD i 0 : Int) : ℝ) / 2 ^ PM
  js := R.js
  ubar0 := (R.ju : ℝ) * F.h

theorem twoPM_pos : (0 : ℝ) < 2 ^ PM := by positivity

theorem tHole_mem' {L : ℝ} (hL : 2 ≤ L) : 0 ≤ tHole L ∧ tHole L ≤ 1 := by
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

theorem div_le_div_intM {a b : Int} (h : a ≤ b) : (a : ℝ) / 2 ^ PM ≤ (b : ℝ) / 2 ^ PM :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) twoPM_pos.le

/-- **`rowData` is `Valid`** on the row's class, given the floors. -/
theorem rowData_valid {F : FamG} {R : RowG} (hF : FamFacts F) (hR : RowFacts F R)
    (hf : ∀ i ≤ F.n, ∀ Ecode ∈ rowClass F.d R.k F.L,
      (R.fL.getD i 0 : ℝ) / 2 ^ PM ≤ G Ecode (F.x i)) :
    (rowData F R).Valid F.d (rowClass F.d R.k F.L) := by
  have hs := hF.shape
  have hd := FamG.three_le_d hs
  have hd2 : 2 ≤ F.d := by omega
  have hL := FamG.two_le_L hs
  have hπ := Real.pi_pos
  have hhpos := FamG.h_pos hs
  obtain ⟨hx0pos, hx0γ, hγx1, hx0half, hx1half, hLc, hLs, hsI⟩ := hF.x0
  obtain ⟨hiθ1, hiθn, hiθ⟩ := hF.itheta
  have hk1 := hR.k_pos
  obtain ⟨hJ, hjsju, hf0, hjs, hub, hsmall⟩ := hR.start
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
      n_pos := FamG.n_pos hs
      x0_pos := hx0pos
      x0 := hx0γ
      xn := FamG.x_n hs
      x_mono := fun i hi => FamG.x_mono' hs hi
      J_pos := FamG.J_pos hs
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
        ⟨(hR.band i hi).2.2.2.2.2.1, (hR.band i hi).2.2.2.2.2.2.1⟩
      f_le := fun i hi Ecode hE => hf i hi Ecode hE
      js_ge := ?_
      js_le := ?_
      ubar0_ge := ?_ }
  · show (R.k : ℝ) * capMeasure F.d (gamma0 / 2) < 1
    have := hCmono ⟨by linarith, by linarith⟩
      ⟨FamG.x_nonneg' F 1, FamG.x_le_pi hs (FamG.n_pos hs)⟩ hγx1
    calc (R.k : ℝ) * capMeasure F.d (gamma0 / 2) ≤ R.k * capMeasure F.d (F.x 1) :=
          mul_le_mul_of_nonneg_left this hk0
      _ < 1 := hsmall
  · intro Ecode hE
    obtain ⟨hcard, hunit, -, hζ⟩ := hE
    have ht := tHole_mem' hL
    rw [zeta_le_iff (by omega) Ecode (by linarith [ht.1])] at hζ
    obtain ⟨u, hu1, hu⟩ := hζ
    refine ⟨⟨u, by simpa using hu1⟩, ?_⟩
    have hne : Ecode.Nonempty := Finset.card_pos.1 (by rw [hcard]; exact hk1)
    exact arccos_le_alphaE hne hunit hu1 hu
  · intro i hi t ht
    show F.b i ≤ kernelClamp F.d F.L t
    rw [kernelClamp_eq ((FamG.x_nonneg' F i).trans ht.1)]
    exact hF.bker i hi t ht
  · show (R.k : ℝ) * ((F.sInt : ℝ) / 2 ^ PM) ≤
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
  · intro i hi
    obtain ⟨hmM, hMJ, hceil, -⟩ := hR.band i hi
    show π - F.x i ≤ _ ∨ (R.k * capMeasure F.d (F.x i) < 1 ∧
      capInv F.d (R.k * capMeasure F.d (F.x i)) - F.x i ≤ _) ∨ _
    rcases hceil with hMJ' | ⟨hlt, hle⟩
    · left
      show π - F.x i ≤ ((R.ML.getD i F.J : ℝ) - (F.nodes.getD i F.J : ℝ)) * F.h
      rw [hMJ', sub_mul, FamG.J_mul_h hs, FamG.x_def]
    · right; left
      refine ⟨hlt, ?_⟩
      show capInv F.d (R.k * capMeasure F.d (F.x i)) - F.x i ≤
        ((R.ML.getD i F.J : ℝ) - (F.nodes.getD i F.J : ℝ)) * F.h
      have hMπ : (R.ML.getD i F.J : ℝ) * F.h ≤ π := FamG.grid_le_pi hs hMJ
      have := capInv_le_of_le_capMeasure hd2 (mul_nonneg hk0 (capMeasure_nonneg' hd2
        (FamG.x_nonneg' F i) (FamG.x_le_pi hs hi))) (by positivity) hMπ hle
      rw [sub_mul, ← FamG.x_def]
      linarith
  · intro i hi1 hin hkC hθ
    change i ≤ F.n at hin
    show i ∈ Finset.Ico F.itheta (F.n + 1)
    rw [Finset.mem_Ico]
    refine ⟨?_, by omega⟩
    by_contra hlt
    push Not at hlt
    have := hiθ i hlt
    exact absurd hθ (not_le.2 this)
  · show ⌊(capInv F.d ((R.fL.getD 0 0 : ℝ) / 2 ^ PM) - F.x 0) / F.h⌋₊ ≤ R.js
    rw [hf0]
    simp only [Int.cast_zero, zero_div, capInv_zero' hd2, zero_sub]
    rw [Nat.floor_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hhpos.le)]
    exact Nat.zero_le _
  · show (R.js : ℝ) ≤ (capInv F.d (R.k * capMeasure F.d (F.x 0)) - F.x 0) / F.h
    rw [le_div_iff₀ hhpos]
    have hxpi : ((F.nodes.getD 0 F.J + R.js : ℕ) : ℝ) * F.h ≤ π :=
      FamG.grid_le_pi hs (by omega)
    have := le_capInv_of_capMeasure_le (d := F.d) (by positivity) hxpi hjs
    push_cast at this
    linarith [FamG.x_def F 0]
  · show capInv F.d (R.k * capMeasure F.d (F.x 0)) - F.x 0 ≤ (R.ju : ℝ) * F.h
    have hxpi : ((F.nodes.getD 0 F.J + R.ju : ℕ) : ℝ) * F.h ≤ π := FamG.grid_le_pi hs hJ
    have := capInv_le_of_le_capMeasure hd2 (mul_nonneg hk0 (capMeasure_nonneg' hd2 hx0pos.le
      (FamG.x_le_pi hs (Nat.zero_le _)))) (by positivity) hxpi hub
    push_cast at this
    linarith [FamG.x_def F 0]

/-- `(min a (J/2)) h = min (a h) (π/2)` (`J` even). -/
theorem min_half {F : FamG} (hs : F.shapeCheck = true) (a : ℕ) :
    ((min a (F.J / 2) : ℕ) : ℝ) * F.h = min ((a : ℝ) * F.h) (π / 2) := by
  have hhpos := FamG.h_pos hs
  have hhalf : ((F.J / 2 : ℕ) : ℝ) * F.h = π / 2 := by
    rw [← FamG.J_mul_h hs]
    have h2 : ((F.J / 2 : ℕ) : ℝ) = F.J / 2 := by
      rw [eq_div_iff (by norm_num), mul_comm]
      exact_mod_cast FamG.J_even hs
    rw [h2]; ring
  rw [← hhalf]
  rcases le_total a (F.J / 2) with h | h
  · rw [min_eq_left h, min_eq_left (mul_le_mul_of_nonneg_right (by exact_mod_cast h) hhpos.le)]
  · rw [min_eq_right h, min_eq_right (mul_le_mul_of_nonneg_right (by exact_mod_cast h) hhpos.le)]

/-- **`Δ ≤ Δ_lit / 2^p`.** -/
theorem delta_le {F : FamG} {R : RowG} (hF : FamFacts F) (hR : RowFacts F R) :
    (rowData F R).Delta F.d ≤ (R.deltaHi : ℝ) / 2 ^ PM := by
  have hs := hF.shape
  have hhpos := FamG.h_pos hs
  have hπ := Real.pi_pos
  have hΔ := hR.delta
  obtain ⟨hJ, hjsju, -, -, -, -⟩ := hR.start
  -- `g_0 ≤ (j_u − j_s) gL[0]/2^p`
  have hg0 : (rowData F R).g F.d 0 ≤ ((R.ju - R.js : ℕ) : ℝ) * ((R.gL.getD 0 0 : ℝ) / 2 ^ PM) := by
    obtain ⟨-, -, -, -, -, -, -, hgi⟩ := hR.band 0 (Nat.zero_le F.n)
    rw [if_pos rfl] at hgi
    have hub : F.x 0 + (R.ju : ℝ) * F.h = ((F.nodes.getD 0 F.J + R.ju : ℕ) : ℝ) * F.h := by
      rw [FamG.x_def]; push_cast; ring
    have hsup := sSup_capDensity_le (d := F.d) (a := F.x 0)
      (b := ((F.nodes.getD 0 F.J + R.ju : ℕ) : ℝ) * F.h) (FamG.x_nonneg' F 0)
      (by rw [FamG.x_def]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega :
            F.nodes.getD 0 F.J ≤ F.nodes.getD 0 F.J + R.ju)) hhpos.le)
      (FamG.grid_le_pi hs hJ)
    rw [← min_half hs] at hsup
    have hU : (rowData F R).U R.js = R.js * F.h := rfl
    have hg0e : (rowData F R).g F.d 0 = (0 + ((R.ju : ℝ) * F.h - (rowData F R).U R.js) *
        sSup (capDensity F.d '' Icc (F.x 0) (F.x 0 + (R.ju : ℝ) * F.h))) := by
      unfold DPData.g; rw [if_pos rfl]; rfl
    rw [hg0e, hU, hub]
    have hcast : (R.ju : ℝ) * F.h - R.js * F.h = ((R.ju - R.js : ℕ) : ℝ) * F.h := by
      rw [Nat.cast_sub hjsju.le]; ring
    rw [hcast, zero_add]
    have hju0 : (0 : ℝ) ≤ ((R.ju - R.js : ℕ) : ℝ) := Nat.cast_nonneg _
    calc ((R.ju - R.js : ℕ) : ℝ) * F.h * sSup (capDensity F.d ''
          Icc (F.x 0) (((F.nodes.getD 0 F.J + R.ju : ℕ) : ℝ) * F.h))
        ≤ ((R.ju - R.js : ℕ) : ℝ) * F.h *
            capDensity F.d ((min (F.nodes.getD 0 F.J + R.ju) (F.J / 2) : ℕ) * F.h) :=
          mul_le_mul_of_nonneg_left hsup (by positivity)
      _ = ((R.ju - R.js : ℕ) : ℝ) * (F.h * capDensity F.d
          ((min (F.nodes.getD 0 F.J + R.ju) (F.J / 2) : ℕ) * F.h)) := by ring
      _ ≤ ((R.ju - R.js : ℕ) : ℝ) * ((R.gL.getD 0 0 : ℝ) / 2 ^ PM) :=
          mul_le_mul_of_nonneg_left hgi hju0
  -- `g_i ≤ gL[i]/2^p` for `1 ≤ i ≤ n`
  have hg : ∀ i, 1 ≤ i → i ≤ F.n → (rowData F R).g F.d i ≤ (R.gL.getD i 0 : ℝ) / 2 ^ PM := by
    intro i hi1 hin
    obtain ⟨hmM, hMJ, -, -, -, -, -, hgi⟩ := hR.band i hin
    rw [if_neg (by omega)] at hgi
    have hchat : F.x i + (((R.ML.getD i F.J : ℕ) : ℝ) - ((F.nodes.getD i F.J : ℕ) : ℝ)) * F.h =
        (R.ML.getD i F.J : ℝ) * F.h := by rw [FamG.x_def]; ring
    have hMπ : (R.ML.getD i F.J : ℝ) * F.h ≤ π := FamG.grid_le_pi hs hMJ
    have hgie : (rowData F R).g F.d i = 0 + F.h * sSup (capDensity F.d ''
        Icc (F.x i) (min π (F.x i + (((R.ML.getD i F.J : ℕ) : ℝ) -
          ((F.nodes.getD i F.J : ℕ) : ℝ)) * F.h))) := by
      unfold DPData.g; rw [if_neg (by omega : i ≠ 0)]; rfl
    rw [hgie, zero_add, hchat, min_eq_right hMπ]
    have hsup := sSup_capDensity_le (d := F.d) (a := F.x i) (b := (R.ML.getD i F.J : ℝ) * F.h)
      (FamG.x_nonneg' F i)
      (by rw [FamG.x_def]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hmM) hhpos.le) hMπ
    rw [← min_half hs] at hsup
    calc F.h * sSup (capDensity F.d '' Icc (F.x i) ((R.ML.getD i F.J : ℝ) * F.h))
        ≤ F.h * capDensity F.d ((min (R.ML.getD i F.J) (F.J / 2) : ℕ) * F.h) :=
          mul_le_mul_of_nonneg_left hsup hhpos.le
      _ ≤ _ := hgi
  -- assemble
  unfold DPData.Delta
  simp only [rowData]
  have h1 : |F.b 0| * (rowData F R).g F.d 0 ≤
      |(F.bL.getD 0 0 : ℝ)| / 2 ^ PM * (((R.ju - R.js : ℕ) : ℝ) * ((R.gL.getD 0 0 : ℝ) / 2 ^ PM)) := by
    rw [show F.b 0 = (F.bL.getD 0 0 : ℝ) / 2 ^ PM from rfl, abs_div, abs_of_pos twoPM_pos]
    exact mul_le_mul_of_nonneg_left hg0 (by positivity)
  have h2 : ∑ i ∈ Finset.Ico 1 F.n, |F.b (i - 1) - F.b i| * (rowData F R).g F.d i ≤
      ∑ i ∈ Finset.Ico 1 F.n, |(F.bL.getD (i - 1) 0 : ℝ) - F.bL.getD i 0| / 2 ^ PM *
        ((R.gL.getD i 0 : ℝ) / 2 ^ PM) := by
    apply Finset.sum_le_sum
    intro i hi
    rw [Finset.mem_Ico] at hi
    rw [show F.b (i - 1) - F.b i = ((F.bL.getD (i - 1) 0 : ℝ) - F.bL.getD i 0) / 2 ^ PM by
      simp only [FamG.b]; ring, abs_div, abs_of_pos twoPM_pos]
    exact mul_le_mul_of_nonneg_left (hg i hi.1 hi.2.le) (by positivity)
  have hsum : ∑ i ∈ Finset.Ico 1 F.n, |(F.bL.getD (i - 1) 0 : ℝ) - F.bL.getD i 0| / 2 ^ PM *
      ((R.gL.getD i 0 : ℝ) / 2 ^ PM) =
      ((RowLit.tvSumIdx F.bL R.gL (F.n - 1) : Int) : ℝ) / 2 ^ PM / 2 ^ PM := by
    rw [RowLit.tvSumIdx_eq, Finset.sum_Ico_eq_sum_range]
    push_cast
    rw [Finset.sum_div, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi
    rw [show 1 + i - 1 = i by omega, show 1 + i = i + 1 by omega]
    ring
  have hΔ' : ((((R.ju - R.js : ℕ) : Int) * |F.bL.getD 0 0| * R.gL.getD 0 0 +
      RowLit.tvSumIdx F.bL R.gL (F.n - 1) : Int) : ℝ) ≤ ((R.deltaHi * twoPow PM : Int) : ℝ) := by
    exact_mod_cast hΔ
  push_cast at hΔ'
  rw [twoPow_cast] at hΔ'
  calc |F.b 0| * (rowData F R).g F.d 0 +
        ∑ i ∈ Finset.Ico 1 F.n, |F.b (i - 1) - F.b i| * (rowData F R).g F.d i
      ≤ |(F.bL.getD 0 0 : ℝ)| / 2 ^ PM *
          (((R.ju - R.js : ℕ) : ℝ) * ((R.gL.getD 0 0 : ℝ) / 2 ^ PM)) +
        ((RowLit.tvSumIdx F.bL R.gL (F.n - 1) : Int) : ℝ) / 2 ^ PM / 2 ^ PM := by
        rw [← hsum]; exact add_le_add h1 h2
    _ = (((R.ju - R.js : ℕ) : ℝ) * |(F.bL.getD 0 0 : ℝ)| * (R.gL.getD 0 0 : ℝ) +
        ((RowLit.tvSumIdx F.bL R.gL (F.n - 1) : Int) : ℝ)) / 2 ^ PM / 2 ^ PM := by
        field_simp
    _ ≤ (R.deltaHi : ℝ) * 2 ^ PM / 2 ^ PM / 2 ^ PM := by gcongr
    _ = (R.deltaHi : ℝ) / 2 ^ PM := by field_simp

/-! ### The certificate against the data (`DPCertBar`) -/

/-- Band `i < n` of a `DPCertBar` against the data: `b_i`, the offset `m_i`, `a_i`,
`c_i ≥ M_i − m_i`, `[i ∈ 𝒟]`. -/
def bandsMatchAt (F : FamG) (R : RowG) (C : DPCertBar) (i : ℕ) : Bool :=
  opt C.bands[i]? fun B => opt F.nodes[i]? fun m => opt F.bL[i]? fun b => opt R.aL[i]? fun a =>
  opt R.ML[i]? fun M =>
    decide (B.b = b) && decide (B.m = m) && decide (B.a = a) && decide (M - m ≤ B.c) &&
      decide (B.inD = decide (F.itheta ≤ i))

/-- Scale, `J`, `j_s`, `s = k·sInt`, `Δ`, the target, `[n ∈ 𝒟]`, `n` bands, each matching. -/
def bandsMatch (F : FamG) (R : RowG) (C : DPCertBar) : Bool :=
  decide (C.p = PM) && decide (C.J = F.J) && decide (C.js = R.js) &&
  decide (C.s = R.k * F.sInt) && decide (C.deltaHi = R.deltaHi) && decide (C.target = R.target) &&
  decide (C.lastInD = decide (F.itheta ≤ F.n)) && decide (C.bands.length = F.n) &&
  allIdx (bandsMatchAt F R C) F.n

theorem bandsMatch_facts {F : FamG} {R : RowG} {C : DPCertBar} (hB : bandsMatch F R C = true) :
    C.p = PM ∧ C.J = F.J ∧ C.js = R.js ∧ C.s = R.k * F.sInt ∧ C.deltaHi = R.deltaHi ∧
    C.target = R.target ∧ C.lastInD = decide (F.itheta ≤ F.n) ∧ C.bands.length = F.n ∧
    ∀ i < F.n, bandsMatchAt F R C i = true := by
  unfold bandsMatch at hB
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hB
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := hB
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, allIdx_sound h9⟩

/-- `R.aL[i]? = some (R.aL.getD i 0)` etc. once the lengths are right. -/
theorem getElem?_eq_getD {α : Type} {l : List α} {i : ℕ} (d : α) (hi : i < l.length) :
    l[i]? = some (l.getD i d) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl

theorem band_of_match {F : FamG} {R : RowG} (hs : F.shapeCheck = true)
    (hlen : R.ML.length = F.n + 1 ∧ R.aL.length = F.n + 1) {C : DPCertBar}
    (hB : bandsMatch F R C = true) {i : ℕ} {B : Band} (hi : C.toCert.bands[i]? = some B) :
    i < F.n ∧ B.b = F.bL.getD i 0 ∧ B.G = bandG C.Cbar (F.nodes.getD i F.J) ∧
    B.a = R.aL.getD i 0 ∧ R.ML.getD i F.J - F.nodes.getD i F.J ≤ B.c ∧
    B.inD = decide (F.itheta ≤ i) := by
  obtain ⟨-, -, -, -, -, -, -, hlen', hall⟩ := bandsMatch_facts hB
  have hi' : (C.bands.map (BandBar.toBand C.Cbar))[i]? = some B := hi
  rw [List.getElem?_map] at hi'
  obtain ⟨B', hB', rfl⟩ := Option.map_eq_some_iff.1 hi'
  have hin : i < F.n := by
    obtain ⟨h, -⟩ := List.getElem?_eq_some_iff.1 hB'
    omega
  have h := hall i hin
  unfold bandsMatchAt at h
  obtain ⟨B'', hB'', h⟩ := opt_eq_true h
  rw [hB'] at hB''
  obtain rfl := Option.some.inj hB''
  obtain ⟨m, hm, h⟩ := opt_eq_true h
  rw [FamG.nodes_some hs hin.le] at hm
  obtain rfl := Option.some.inj hm
  obtain ⟨b, hb, h⟩ := opt_eq_true h
  rw [FamG.bL_some hs hin] at hb
  obtain rfl := Option.some.inj hb
  obtain ⟨a, ha, h⟩ := opt_eq_true h
  rw [getElem?_eq_getD 0 (by omega)] at ha
  obtain rfl := Option.some.inj ha
  obtain ⟨M, hM, h⟩ := opt_eq_true h
  rw [getElem?_eq_getD F.J (by omega)] at hM
  obtain rfl := Option.some.inj hM
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hbb, hmm⟩, haa⟩, hcc⟩, hinD⟩ := h
  exact ⟨hin, hbb, by simp [BandBar.toBand, hmm], haa, hcc, hinD⟩

/-- **The row's bound**: a certified row gives `target / 2^p ≤ ∫ w_L(α_E) dω` on its class. -/
theorem row_bound {F : FamG} {R : RowG} (hF : FamFacts F) (hR : RowFacts F R)
    (hlen : R.ML.length = F.n + 1 ∧ R.aL.length = F.n + 1) {C : DPCertBar}
    (hB : bandsMatch F R C = true) (hCbar : C.Cbar = F.Cbar) (hC : dpCheckBar C = true)
    (hf : ∀ i ≤ F.n, ∀ Ecode ∈ rowClass F.d R.k F.L,
      (R.fL.getD i 0 : ℝ) / 2 ^ PM ≤ G Ecode (F.x i)) :
    ∀ Ecode ∈ rowClass F.d R.k F.L,
      (R.target : ℝ) / 2 ^ PM ≤ ∫ u, wKernel F.d F.L (alphaE Ecode (u : E F.d)) ∂(omega F.d) := by
  have hs := hF.shape
  have hd := FamG.three_le_d hs
  have hd2 : 2 ≤ F.d := by omega
  have hhpos := FamG.h_pos hs
  obtain ⟨hp, hJ, hjs, hsC, hΔ, htgt, hlast, hlenB, -⟩ := bandsMatch_facts hB
  have hV := rowData_valid hF hR hf
  have hCc : dpCheck C.toCert = true := by
    unfold dpCheckBar at hC; rw [Bool.and_eq_true] at hC; exact hC.2
  intro Ecode hE
  have hcongr : ∫ u, wKernel F.d F.L (alphaE Ecode (u : E F.d)) ∂(omega F.d) =
      ∫ u, (rowData F R).φ (alphaE Ecode (u : E F.d)) ∂(omega F.d) := by
    apply integral_congr_ae
    filter_upwards with u
    show wKernel F.d F.L (alphaE Ecode (u : E F.d)) = kernelClamp F.d F.L (alphaE Ecode (u : E F.d))
    rw [kernelClamp_eq (alphaE_nonneg _ _)]
  rw [hcongr, ← htgt, ← hp]
  have htp : C.toCert.p = C.p := rfl
  have htt : C.toCert.target = C.target := rfl
  rw [← htp, ← htt]
  refine dp_row_sound hd C.toCert hCc (rowData F R) _ hV ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ Ecode hE
  · show F.n = (C.bands.map (BandBar.toBand C.Cbar)).length
    rw [List.length_map, hlenB]
  · exact hJ.symm
  · exact hjs.symm
  · intro i B hi
    obtain ⟨-, hb, -⟩ := band_of_match hs hlen hB hi
    rw [htp, hp, hb]; rfl
  · intro i j B g hi hg
    obtain ⟨hin, -, hG, -⟩ := band_of_match hs hlen hB hi
    rw [hG, hCbar] at hg
    have hCl := FamG.Cbar_length hs
    have hjJ : j < F.Cbar.length := by
      by_contra hlt
      push Not at hlt
      rw [List.getElem?_eq_none_iff.2 (by rw [bandG_length]; exact hlt)] at hg
      exact absurd hg (by simp)
    rw [bandG_getElem? _ _ _ hjJ, hCl, Nat.add_sub_cancel] at hg
    have hm := hF.Cbar_mem _ _ hg
    have hGhat : (rowData F R).Ghat i j =
        capMeasure F.d ((min (j + F.nodes.getD i F.J) F.J : ℕ) * F.h) := by
      change capMeasure F.d (min ((j : ℝ) * F.h + F.x i) π) = _
      congr 1
      rw [FamG.x_def, ← FamG.J_mul_h hs]
      rcases le_total (j + F.nodes.getD i F.J) F.J with h | h
      · have h' : (j : ℝ) + F.nodes.getD i F.J ≤ F.J := by exact_mod_cast h
        rw [← add_mul, min_eq_left h, min_eq_left (mul_le_mul_of_nonneg_right h' hhpos.le)]
        push_cast; ring
      · have h' : (F.J : ℝ) ≤ j + F.nodes.getD i F.J := by exact_mod_cast h
        rw [← add_mul, min_eq_right h, min_eq_right (mul_le_mul_of_nonneg_right h' hhpos.le)]
    rw [hGhat, htp, hp]
    exact ⟨hm.lo_le, hm.le_hi⟩
  · intro i B hi1 hi
    obtain ⟨hin, -, -, ha, -⟩ := band_of_match hs hlen hB hi
    obtain ⟨-, -, -, haJ, hfloor, -⟩ := hR.band i hin.le
    rw [ha]
    show R.aL.getD i 0 ≤ ⌊(capInv F.d ((R.fL.getD i 0 : ℝ) / 2 ^ PM) - F.x i) / F.h⌋₊
    rcases hfloor with ha0 | hfloor
    · rw [ha0]; exact Nat.zero_le _
    · apply Nat.le_floor
      rw [le_div_iff₀ hhpos]
      have hxpi : ((R.aL.getD i 0 + F.nodes.getD i F.J : ℕ) : ℝ) * F.h ≤ π :=
        FamG.grid_le_pi hs haJ
      have := le_capInv_of_capMeasure_le (d := F.d) (by positivity) hxpi hfloor
      push_cast at this
      rw [FamG.x_def]
      linarith
  · intro i B hi1 hi
    obtain ⟨hin, -, -, -, hc, -⟩ := band_of_match hs hlen hB hi
    obtain ⟨hmM, -⟩ := hR.band i hin.le
    show min F.J ⌈(((R.ML.getD i F.J : ℕ) : ℝ) - ((F.nodes.getD i F.J : ℕ) : ℝ)) * F.h / F.h⌉₊ ≤ _
    rw [mul_div_assoc, div_self hhpos.ne', mul_one, ← Nat.cast_sub hmM, Nat.ceil_natCast]
    exact (min_le_right _ _).trans hc
  · intro i B hi1 hi hD
    obtain ⟨-, -, -, -, -, hinD⟩ := band_of_match hs hlen hB hi
    rw [hinD, decide_eq_true_eq]
    rw [show (rowData F R).D = Finset.Ico F.itheta (F.n + 1) from rfl, Finset.mem_Ico] at hD
    exact hD.1
  · intro hD
    have hl : C.toCert.bands.length = F.n := by
      show (C.bands.map (BandBar.toBand C.Cbar)).length = F.n
      rw [List.length_map, hlenB]
    rw [hl] at hD
    rw [show (rowData F R).D = Finset.Ico F.itheta (F.n + 1) from rfl, Finset.mem_Ico] at hD
    show C.lastInD = true
    rw [hlast, decide_eq_true_eq]
    exact hD.1
  · show (C.s : ℝ) / 2 ^ C.p ≤ R.k * ((F.sInt : ℝ) / 2 ^ PM)
    rw [hsC, hp]; push_cast; rw [mul_div_assoc]
  · show (rowData F R).Delta F.d ≤ (C.deltaHi : ℝ) / 2 ^ C.p
    rw [hΔ, hp]; exact delta_le hF hR

end Sausage.AllD.DPMid
