module

public import SausageLean.Small.DPRowData
public import SausageLean.FW

@[expose] public section

/-!
# The Theorem FW floors of a generated row

`fw_floor` (`FW.lean`): for a unit `k`-code at separation `γ` and `γ/2 ≤ x < π/2`,
`G_E(x) ≥ k C_d(γ/2) + ∫_{γ/2}^x w_FW`, `w_FW(t) = k C_d′(t) [1 − (k−1) C_{d−1}(arccos(tan(γ/2)/tan t))]₊`.
A row ships `f_i ≤ G_E(x_i)` through Riemann lower sums of that integral: the FW bands `j < nfw`
(all with `x_{j+1} < π/2`) are cut into `NSUB` pieces (band `0` starts at `γ₀/2`, an
`acosFastPt` enclosure), and on a piece `[t_a, t_b]` the integrand is at least
`k C_d′(t_a) [1 − (k−1) C_{d−1}(arccos(tan(γ₀/2)/tan t_b))]₊` (`C_d′` increasing on `[0, π/2]`,
the bracket decreasing: `wFW_piece_lower`). The family ships one table per band — `fwLen ≤ t_b − t_a`,
`fwA ≤ C_d′(t_a)`, `fwB ≥ C_{d−1}(…)` per piece — certified by `fwTabCheck` (`tan(γ₀/2) = √(1/7)`
exactly; `C_{d−1}(arccos z)` from `z`, `√(1 − z²)` and `arccos z`, in interval arithmetic at
scale `2^64`, then rounded outward to `2^40`). The row checks, band by band, that each floor
grows by at most the band's exact integer lower sum (`fwRowCheck`), and `floors_of_fw` turns that
into the hypothesis `hf` of `row_bound`.

Both gates are lockstep walks over the per-band lists (no index lookups, no accumulator carried
across bands: the row walk restarts each band from the shipped `f_j`), so their kernel cost is
linear in the number of pieces.
-/

namespace Sausage.Small.DP

open Sausage Sausage.Cert Sausage.Cert.DI Real Set MeasureTheory

/-- The FW piece tables of a family: `nfw` bands below `π/2`, each a list of `NSUB` pieces. -/
structure FwLit where
  nfw : ℕ
  fwLen : List (List Int)
  fwA : List (List Int)
  fwB : List (List Int)

/-! ### A. Analytic facts -/

theorem capMeasure_four (t : ℝ) : capMeasure 4 t = (t - sin t * cos t) / π := by
  unfold capMeasure
  rw [show (4 - 2 : ℕ) = 2 from rfl, integral_sin_sq, integral_sin_sq]
  simp only [sin_zero, cos_zero, sin_pi, cos_pi]
  have := Real.pi_pos
  field_simp
  ring

/-- `C_{d−1}(arccos z)` from enclosures of `arccos z`, `√(1 − z²)` and `z` (`d − 1 ∈ {4, 5, 6}`). -/
def capLowerEncl (p d : Nat) (Θ S Z : DI) : DI :=
  if d = 4 then divPos p (sub Θ (mul p S Z)) (piI p) else capEnclOf p d Θ S Z

theorem mem_capLowerEncl (p : Nat) {d : ℕ} (hd : d = 4 ∨ d = 5 ∨ d = 6) (hπ : 0 < (piI p).lo)
    (h3π : threePiPos p) {Θ S Z : DI} {z : ℝ} (hz0 : -1 ≤ z) (hz1 : z ≤ 1)
    (hΘ : Mem p Θ (Real.arccos z)) (hS : Mem p S (Real.sqrt (1 - z ^ 2))) (hZ : Mem p Z z) :
    Mem p (capLowerEncl p d Θ S Z) (capMeasure d (Real.arccos z)) := by
  have hsin : sin (Real.arccos z) = Real.sqrt (1 - z ^ 2) := Real.sin_arccos z
  have hcos : cos (Real.arccos z) = z := Real.cos_arccos hz0 hz1
  rcases hd with rfl | rfl | rfl
  · unfold capLowerEncl; simp only [if_true]
    rw [capMeasure_four, hsin, hcos]
    exact mem_divPos hπ (mem_sub hΘ (mem_mul hS hZ)) (mem_piI p)
  · unfold capLowerEncl; simp only [show (5 : ℕ) ≠ 4 by norm_num, if_false]
    have := mem_capEnclOf p (Or.inl rfl) h3π hΘ (by rw [hsin]; exact hS) (by rw [hcos]; exact hZ)
    exact this
  · unfold capLowerEncl; simp only [show (6 : ℕ) ≠ 4 by norm_num, if_false]
    have := mem_capEnclOf p (Or.inr (Or.inl rfl)) h3π hΘ (by rw [hsin]; exact hS)
      (by rw [hcos]; exact hZ)
    exact this

/-- `tan(γ₀/2) = √(1/7)`: `tan²(γ/2) = (1 − cos γ)/(1 + cos γ)` at `cos γ₀ = 3/4`. -/
theorem tan_half_gamma0 : tan (gamma0 / 2) = Real.sqrt (1 / 7) := by
  have hγ0 := gamma0_pos
  have hγπ := gamma0_le_half_pi
  have hc : cos gamma0 = 3 / 4 := Real.cos_arccos (by norm_num) (by norm_num)
  have hcos2 : cos (gamma0 / 2) ^ 2 = 7 / 8 := by
    rw [Real.cos_sq, show 2 * (gamma0 / 2) = gamma0 by ring, hc]; norm_num
  have hsin2 : sin (gamma0 / 2) ^ 2 = 1 / 8 := by
    have := sin_sq_add_cos_sq (gamma0 / 2)
    linarith
  have hcpos : 0 < cos (gamma0 / 2) :=
    cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hspos : 0 ≤ sin (gamma0 / 2) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  rw [tan_eq_sin_div_cos]
  have htan2 : (sin (gamma0 / 2) / cos (gamma0 / 2)) ^ 2 = 1 / 7 := by
    rw [div_pow, hsin2, hcos2]; norm_num
  rw [← Real.sqrt_sq (div_nonneg hspos hcpos.le), htan2]

/-- **One piece**: on `[a, b]` with `γ/2 ≤ a ≤ b < π/2`, `0 < γ`, `1 ≤ k`, `3 ≤ d`,
`w_FW ≥ k C_d′(a) [1 − (k−1) C_{d−1}(arccos(tan(γ/2)/tan b))]₊`. -/
theorem wFW_piece_lower {d k : ℕ} (hd : 3 ≤ d) (hk : 1 ≤ k) {γ a b t : ℝ} (hγ : 0 < γ)
    (ha : γ / 2 ≤ a) (hab : a ≤ b) (hb : b < π / 2) (ht : t ∈ Icc a b) :
    k * capDensity d a *
      max 0 (1 - ((k : ℝ) - 1) * capMeasure (d - 1) (Real.arccos (tan (γ / 2) / tan b))) ≤
      wFW d k γ t := by
  unfold wFW
  have hπ := Real.pi_pos
  have ha0 : 0 < a := by linarith
  have ht0 : 0 < t := by linarith [ht.1]
  have htb : t ≤ b := ht.2
  have hd2 : 2 ≤ d - 1 := by omega
  have hk0 : (0 : ℝ) ≤ k := by positivity
  have hk1 : (0 : ℝ) ≤ (k : ℝ) - 1 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  -- `C_d′(a) ≤ C_d′(t)`
  have hdens : capDensity d a ≤ capDensity d t := by
    unfold capDensity
    apply div_le_div_of_nonneg_right _ (integral_sin_pow_pos d).le
    apply pow_le_pow_left₀ (sin_nonneg_of_nonneg_of_le_pi ha0.le (by linarith))
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) ht.1
  -- the bracket at `b` is at most the bracket at `t`
  have htanpos : 0 < tan t := tan_pos_of_pos_of_lt_pi_div_two ht0 (by linarith)
  have htan : tan t ≤ tan b :=
    strictMonoOn_tan.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, hb⟩ htb
  have htg : 0 ≤ tan (γ / 2) :=
    (tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)).le
  have hz : tan (γ / 2) / tan b ≤ tan (γ / 2) / tan t :=
    div_le_div_of_nonneg_left htg htanpos htan
  have harc : Real.arccos (tan (γ / 2) / tan t) ≤ Real.arccos (tan (γ / 2) / tan b) :=
    Real.arccos_le_arccos hz
  have hcap : capMeasure (d - 1) (Real.arccos (tan (γ / 2) / tan t)) ≤
      capMeasure (d - 1) (Real.arccos (tan (γ / 2) / tan b)) :=
    capMeasure_mono hd2 ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
      ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩ harc
  have hbr : max 0 (1 - ((k : ℝ) - 1) * capMeasure (d - 1) (Real.arccos (tan (γ / 2) / tan b))) ≤
      max 0 (1 - ((k : ℝ) - 1) * capMeasure (d - 1) (Real.arccos (tan (γ / 2) / tan t))) := by
    apply max_le_max le_rfl
    linarith [mul_le_mul_of_nonneg_left hcap hk1]
  have hdens0 : 0 ≤ capDensity d a := capDensity_nonneg ha0.le (by linarith)
  calc (k : ℝ) * capDensity d a *
        max 0 (1 - ((k : ℝ) - 1) * capMeasure (d - 1) (Real.arccos (tan (γ / 2) / tan b)))
      ≤ k * capDensity d t *
        max 0 (1 - ((k : ℝ) - 1) * capMeasure (d - 1) (Real.arccos (tan (γ / 2) / tan t))) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hdens hk0) hbr (le_max_left _ _)
        exact mul_nonneg hk0 (hdens0.trans hdens)

theorem wFW_nonneg {d k : ℕ} {γ t : ℝ} (ht0 : 0 ≤ t) (htπ : t ≤ π) : 0 ≤ wFW d k γ t := by
  unfold wFW
  exact mul_nonneg (mul_nonneg (by positivity) (capDensity_nonneg ht0 htπ)) (le_max_left _ _)

/-- `w_FW` is continuous on `[a, b] ⊂ (0, π/2)`, hence interval-integrable there. -/
theorem wFW_intervalIntegrable {d k : ℕ} (hd : 3 ≤ d) {γ a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hb : b < π / 2) : IntervalIntegrable (wFW d k γ) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  have hπ := Real.pi_pos
  have hcos : ∀ t ∈ Icc a b, cos t ≠ 0 := fun t ht =>
    (cos_pos_of_mem_Ioo ⟨by linarith [ht.1], by linarith [ht.2]⟩).ne'
  have hcap : Continuous (capDensity d) := (Real.continuous_sin.pow _).div_const _
  have htan : ContinuousOn tan (Icc a b) := Real.continuousOn_tan.mono fun t ht => hcos t ht
  have hz : ContinuousOn (fun t => tan (γ / 2) / tan t) (Icc a b) :=
    continuousOn_const.div htan fun t ht =>
      (tan_pos_of_pos_of_lt_pi_div_two (by linarith [ht.1]) (by linarith [ht.2])).ne'
  have hbr : ContinuousOn (fun t => max 0 (1 - ((k : ℝ) - 1) *
      capMeasure (d - 1) (Real.arccos (tan (γ / 2) / tan t)))) (Icc a b) := by
    refine (continuous_const.max continuous_id).comp_continuousOn (g := fun y : ℝ => max 0 y) ?_
    apply continuousOn_const.sub
    apply continuousOn_const.mul
    exact (capMeasure_continuous (d := d - 1) (by omega)).comp_continuousOn
      (Real.continuous_arccos.comp_continuousOn hz)
  exact (continuousOn_const.mul hcap.continuousOn).mul hbr

/-! ### B. The pieces -/

/-- The number of pieces per band. -/
def NSUB : ℕ := 64

/-- Sub-node `l` of band `j` (`0 ≤ l ≤ NSUB`): band `0` runs from `γ₀/2` to `x_1`, band `j ≥ 1`
from `x_j` to `x_{j+1}`, each cut into `NSUB` equal pieces. -/
noncomputable def subnode (F : FamLit) (j l : ℕ) : ℝ :=
  if j = 0 then gamma0 / 2 + l * (F.x 1 - gamma0 / 2) / NSUB
  else ((NSUB * F.nodes.getD j F.J + l * (F.nodes.getD (j + 1) F.J - F.nodes.getD j F.J) : ℕ) : ℝ) *
    π / (NSUB * F.J)

/-- The enclosures at scale `2^64`: `Γ ∋ γ₀/2` is supplied (from `acosFastPt`), the rest is
`gridX`. -/
def subnodeI (F : FamLit) (Γ : DI) (j l : ℕ) : DI :=
  if j = 0 then add Γ (divNat (mul 64 (ofInt 64 l) (sub (gridX 64 F.J (F.nodes.getD 1 F.J)) Γ)) NSUB)
  else gridX 64 (NSUB * F.J)
    (NSUB * F.nodes.getD j F.J + l * (F.nodes.getD (j + 1) F.J - F.nodes.getD j F.J))

theorem mem_subnodeI {F : FamLit} (hs : F.shapeCheck = true) {Γ : DI} (hΓ : Mem 64 Γ (gamma0 / 2))
    (j l : ℕ) : Mem 64 (subnodeI F Γ j l) (subnode F j l) := by
  unfold subnodeI subnode
  have hJ := FamLit.J_pos hs
  split_ifs with h0
  · have hx1 : F.x 1 = (F.nodes.getD 1 F.J : ℝ) * π / F.J := FamLit.x_eq F 1
    rw [hx1]
    have := mem_add hΓ (mem_divNat (p := 64) (n := NSUB) (by decide)
      (mem_mul (mem_ofNat 64 l) (mem_sub (mem_gridX 64 hJ (F.nodes.getD 1 F.J)) hΓ)))
    convert this using 1 <;> (push_cast; ring)
  · have := mem_gridX 64 (J := NSUB * F.J) (Nat.mul_pos (by decide) hJ)
      (NSUB * F.nodes.getD j F.J + l * (F.nodes.getD (j + 1) F.J - F.nodes.getD j F.J))
    convert this using 1
    push_cast
    ring

theorem subnode_zero_zero (F : FamLit) : subnode F 0 0 = gamma0 / 2 := by
  simp [subnode]

theorem subnode_succ_zero {F : FamLit} (hs : F.shapeCheck = true) {j : ℕ} :
    subnode F (j + 1) 0 = F.x (j + 1) := by
  unfold subnode
  rw [if_neg (by omega), FamLit.x_eq]
  have hJ : (F.J : ℝ) ≠ 0 := by exact_mod_cast (FamLit.J_pos hs).ne'
  have hN : (NSUB : ℝ) ≠ 0 := by norm_num [NSUB]
  push_cast
  field_simp
  ring

/-- The last sub-node of band `j` is the first of band `j + 1`. -/
theorem subnode_last {F : FamLit} (hs : F.shapeCheck = true) {j : ℕ} (hj : j + 1 ≤ F.n) :
    subnode F j NSUB = subnode F (j + 1) 0 := by
  rw [subnode_succ_zero hs]
  unfold subnode
  split_ifs with h0
  · subst h0
    have hN : (NSUB : ℝ) ≠ 0 := by norm_num [NSUB]
    field_simp
    ring
  · rw [FamLit.x_eq]
    have hmono := FamLit.nodes_mono hs (Nat.le_succ j) hj
    have hJ : (F.J : ℝ) ≠ 0 := by exact_mod_cast (FamLit.J_pos hs).ne'
    have hN : (NSUB : ℝ) ≠ 0 := by norm_num [NSUB]
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hmono]
    field_simp
    ring

/-- Sub-nodes are increasing along a band. -/
theorem subnode_mono {F : FamLit} (hF : F.famCheck = true) {j l : ℕ} (hj : j + 1 ≤ F.n) :
    subnode F j l ≤ subnode F j (l + 1) := by
  have hs := FamLit.shape_of_fam hF
  unfold subnode
  have hN : (0 : ℝ) < NSUB := by norm_num [NSUB]
  split_ifs with h0
  · have := (FamLit.x0_facts hF).2.2.1
    have hx1 : 0 ≤ F.x 1 - gamma0 / 2 := by linarith
    push_cast
    have : (l : ℝ) * (F.x 1 - gamma0 / 2) ≤ (l + 1) * (F.x 1 - gamma0 / 2) :=
      mul_le_mul_of_nonneg_right (by linarith) hx1
    have := div_le_div_of_nonneg_right this hN.le
    linarith
  · apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ Real.pi_pos.le
    exact_mod_cast Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ l)) _

theorem subnode_ge {F : FamLit} (hF : F.famCheck = true) {j l : ℕ} (hj : j + 1 ≤ F.n) :
    gamma0 / 2 ≤ subnode F j l := by
  have hs := FamLit.shape_of_fam hF
  obtain ⟨-, -, hγx1, -⟩ := FamLit.x0_facts hF
  unfold subnode
  split_ifs with h0
  · have hN : (0 : ℝ) < NSUB := by norm_num [NSUB]
    have : 0 ≤ (l : ℝ) * (F.x 1 - gamma0 / 2) / NSUB := by
      apply div_nonneg (mul_nonneg (by positivity) (by linarith)) hN.le
    linarith
  · -- `≥ x_j ≥ x_1 ≥ γ₀/2`
    have hxj : F.x j ≤ ((NSUB * F.nodes.getD j F.J +
        l * (F.nodes.getD (j + 1) F.J - F.nodes.getD j F.J) : ℕ) : ℝ) * π / (NSUB * F.J) := by
      rw [FamLit.x_eq]
      have hJ : (0 : ℝ) < F.J := by exact_mod_cast FamLit.J_pos hs
      have hN : (0 : ℝ) < NSUB := by norm_num [NSUB]
      rw [div_le_div_iff₀ hJ (by positivity)]
      have : (F.nodes.getD j F.J : ℝ) * NSUB ≤ ((NSUB * F.nodes.getD j F.J +
          l * (F.nodes.getD (j + 1) F.J - F.nodes.getD j F.J) : ℕ) : ℝ) := by
        have : F.nodes.getD j F.J * NSUB ≤ NSUB * F.nodes.getD j F.J +
            l * (F.nodes.getD (j + 1) F.J - F.nodes.getD j F.J) := by
          rw [mul_comm]; exact Nat.le_add_right _ _
        exact_mod_cast this
      have h2 := mul_le_mul_of_nonneg_right this (by positivity : (0 : ℝ) ≤ π * F.J)
      linarith [h2]
    have hx1j : F.x 1 ≤ F.x j := FamLit.x_le_x hs (by omega) (by omega)
    linarith

theorem subnode_le {F : FamLit} (hF : F.famCheck = true) {j l : ℕ} (hj : j + 1 ≤ F.n)
    (hl : l ≤ NSUB) : subnode F j l ≤ F.x (j + 1) := by
  have hs := FamLit.shape_of_fam hF
  -- monotone in `l` up to `l = NSUB`, which is `x_{j+1}`
  have key : ∀ m, subnode F j l ≤ subnode F j (l + m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => exact ih.trans (subnode_mono hF hj)
  have := key (NSUB - l)
  rwa [show l + (NSUB - l) = NSUB by omega, subnode_last hs hj, subnode_succ_zero hs] at this

/-! ### C. The table and row checks -/

/-- `γ₀/2` as an enclosure at `2^64`, from `arccos(3/4)`. -/
def gammaHalfI : DI × Bool :=
  let Θ := Fast.acosFastPt 64 44 (ofRat 64 3 4)
  (halve Θ.1 1, Θ.2)

theorem mem_gammaHalfI (h : gammaHalfI.2 = true) : Mem 64 gammaHalfI.1 (gamma0 / 2) := by
  unfold gammaHalfI at h ⊢
  simp only at h ⊢
  have hΘ := Fast.mem_acosFastPt (p := 64) (sl := 44) (mem_ofRat 64 3 (den := 4) (by norm_num)) h
  have := mem_halve 1 hΘ
  simpa [gamma0] using this

/-- One piece `(j, l)`: the shipped `len ≤ t_b − t_a`, `A ≤ C_d′(t_a)`, `B ≥ C_{d−1}(arccos z)` with
`z = tan(γ₀/2)/tan t_b`, from enclosures at `2^64` rounded outward to `2^40`. -/
def fwPieceOk (F : FamLit) (Γ : DI) (j l : ℕ) (len A B : Int) : Bool :=
  let Ta := subnodeI F Γ j l
  let Tb := subnodeI F Γ j (l + 1)
  let SCa := Fast.sinCosTab 64 Ta 2
  let SCb := Fast.sinCosTab 64 Tb 2
  let Aenc := mul 64 (pow 64 SCa.1 (F.d - 2)) (invZ 64 F.d)
  let tanb := divPos 64 SCb.1 SCb.2
  let z := divPos 64 (sqrtNN 64 (ofRat 64 1 7)) tanb
  let Θ := Fast.acosFastPt 64 44 z
  let Sθ := sqrtNN 64 (sub (ofInt 64 1) (mul 64 z z))
  let Benc := capLowerEncl 64 (F.d - 1) Θ.1 Sθ z
  decide (0 ≤ len) && decide (0 ≤ A) && ile len (halve (sub Tb Ta) 24).lo &&
    ile A (halve Aenc 24).lo && decide (0 < SCb.2.lo) && decide (0 < tanb.lo) &&
    decide (0 ≤ z.lo) && ile z.hi (twoPow 64) && Θ.2 && ile (halve Benc 24).hi B

/-- Band `j`: its pieces `l, l + 1, …` in lockstep, ending exactly at `NSUB`. -/
def fwBandOk (F : FamLit) (Γ : DI) (j : ℕ) : ℕ → List Int → List Int → List Int → Bool
  | l, len :: ls, A :: as, B :: bs => fwPieceOk F Γ j l len A B && fwBandOk F Γ j (l + 1) ls as bs
  | l, [], [], [] => decide (l = NSUB)
  | _, _, _, _ => false

/-- The bands `j, j + 1, …` in lockstep (unequal lengths fail). -/
def fwTabWalk (F : FamLit) (Γ : DI) :
    ℕ → List (List Int) → List (List Int) → List (List Int) → Bool
  | j, ls :: lss, as :: ass, bs :: bss =>
      fwBandOk F Γ j 0 ls as bs && fwTabWalk F Γ (j + 1) lss ass bss
  | _, [], [], [] => true
  | _, _, _, _ => false

/-- The family FW gate without the walk: `1 ≤ nfw ≤ n`, `x_{nfw} < π/2`, `nfw` bands shipped,
`γ₀/2` enclosed, `π` and `3π` positive at `2^64`. -/
def FwLit.fwHead (W : FwLit) (F : FamLit) : Bool :=
  decide (W.nfw ≤ F.n) && decide (1 ≤ W.nfw) && decide (2 * F.nodes.getD W.nfw F.J < F.J) &&
  decide (W.fwLen.length = W.nfw) && gammaHalfI.2 && decide (0 < (piI 64).lo) &&
  decide (0 < (mul 64 (ofInt 64 3) (piI 64)).lo)

/-- **The family's FW gate.** -/
def FwLit.fwTabCheck (W : FwLit) (F : FamLit) : Bool :=
  W.fwHead F && fwTabWalk F gammaHalfI.1 0 W.fwLen W.fwA W.fwB

theorem fwTabCheck_of_walk {W : FwLit} {F : FamLit} (hh : W.fwHead F = true)
    (hw : fwTabWalk F gammaHalfI.1 0 W.fwLen W.fwA W.fwB = true) : W.fwTabCheck F = true := by
  unfold FwLit.fwTabCheck; rw [hh, hw]; rfl

theorem fwTabWalk_cons_iff {F : FamLit} {Γ : DI} {j : ℕ} {ls as bs : List Int}
    {lss ass bss : List (List Int)} :
    fwTabWalk F Γ j (ls :: lss) (as :: ass) (bs :: bss) = true ↔
      fwBandOk F Γ j 0 ls as bs = true ∧ fwTabWalk F Γ (j + 1) lss ass bss = true := by
  simp [fwTabWalk]

theorem fwTabWalk_nil {F : FamLit} {Γ : DI} {j : ℕ} : fwTabWalk F Γ j [] [] [] = true := by
  simp [fwTabWalk]

/-- The exact integer term of one piece: `⌊len·k·A·max(0, 2^p − (k−1)·B) / 2^{2p}⌋`. -/
def fwTermV (k : ℕ) (len A B : Int) : Int :=
  len * k * A * max 0 (twoPow PP - ((k : Int) - 1) * B) / (twoPow PP * twoPow PP)

/-- The band's lower sum, the three piece lists in lockstep. -/
def bandSum (k : ℕ) : List Int → List Int → List Int → Int
  | len :: ls, A :: as, B :: bs => fwTermV k len A B + bandSum k ls as bs
  | _, _, _ => 0

/-- `f_{j+1} ≤ f_j + (band j's lower sum)` for the bands in lockstep, starting from `prev`. -/
def fwRowWalk (k : ℕ) :
    Int → List Int → List (List Int) → List (List Int) → List (List Int) → Bool
  | prev, f :: fs, ls :: lss, as :: ass, bs :: bss =>
      ile f (prev + bandSum k ls as bs) && fwRowWalk k f fs lss ass bss
  | _, _, [], [], [] => true
  | _, _, _, _, _ => false

/-- **The row's FW gate**: from `base = k C̄(m_0).lo` (`≤ k C_d(γ₀/2)`), each `f_{j+1}` is at most
`f_j` (or `base`, for `j = 0`) plus band `j`'s lower sum, for `j < nfw`; and `f_i ≤ f_{nfw}`
beyond (`G_E` is monotone). -/
def RowLit.fwRowCheck (R : RowLit) (F : FamLit) (W : FwLit) : Bool :=
  fwRowWalk R.k ((R.k : Int) * (F.Cbar.getD (F.nodes.getD 0 F.J) (0, 0)).1) (R.fL.drop 1)
      W.fwLen W.fwA W.fwB &&
    opt R.fL[W.nfw]? (fun top => (R.fL.drop (W.nfw + 1)).all (fun f => ile f top))

/-! ### D. Soundness -/

theorem int_div_le (m : Int) {n : Int} (hn : 0 < n) : ((m / n : Int) : ℝ) ≤ (m : ℝ) / n := by
  have h := Int.ediv_mul_le m hn.ne'
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [le_div_iff₀ hn']
  exact_mod_cast h

namespace FwLit

variable {F : FamLit} {W : FwLit}

theorem head_facts (hF : F.famCheck = true) (hh : W.fwHead F = true) :
    W.nfw ≤ F.n ∧ 1 ≤ W.nfw ∧ F.x W.nfw < π / 2 ∧ W.fwLen.length = W.nfw ∧
    Mem 64 gammaHalfI.1 (gamma0 / 2) ∧ 0 < (piI 64).lo ∧ threePiPos 64 := by
  have hs := FamLit.shape_of_fam hF
  unfold fwHead at hh
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
  obtain ⟨⟨⟨⟨⟨⟨hnfw, hnfw1⟩, hhalf⟩, hlen⟩, hΓ⟩, hπ⟩, h3π⟩ := hh
  have hxhalf : F.x W.nfw < π / 2 := by
    unfold FamLit.x
    rw [← FamLit.J_mul_h hs]
    have := FamLit.h_pos hs
    have : (2 * F.nodes.getD W.nfw F.J : ℝ) < F.J := by exact_mod_cast hhalf
    nlinarith
  exact ⟨hnfw, hnfw1, hxhalf, hlen, mem_gammaHalfI hΓ, hπ, h3π⟩

/-- **One piece is sound**: the integer term is at most the FW integral over the piece. -/
theorem term_le_piece (hF : F.famCheck = true) (hh : W.fwHead F = true) {k : ℕ} (hk : 1 ≤ k)
    {j l : ℕ} (hj : j + 1 ≤ W.nfw) (hl : l < NSUB) {len A B : Int}
    (hp : fwPieceOk F gammaHalfI.1 j l len A B = true) :
    (fwTermV k len A B : ℝ) / 2 ^ PP ≤
      ∫ t in (subnode F j l)..(subnode F j (l + 1)), wFW F.d k gamma0 t := by
  have hs := FamLit.shape_of_fam hF
  have hd := FamLit.three_le_d hs
  obtain ⟨hnfw, -, hxhalf, -, hΓm, hπ, h3π⟩ := head_facts hF hh
  have hjn : j + 1 ≤ F.n := hj.trans hnfw
  set ta := subnode F j l with hta
  set tb := subnode F j (l + 1) with htb
  have hab : ta ≤ tb := subnode_mono hF hjn
  have hga : gamma0 / 2 ≤ ta := subnode_ge hF hjn
  have hγ0 := gamma0_pos
  have hbx : tb ≤ F.x (j + 1) := subnode_le hF hjn hl
  have hb2 : tb < π / 2 := lt_of_le_of_lt (hbx.trans (FamLit.x_le_x hs hj hnfw)) hxhalf
  -- the piece check, read
  unfold fwPieceOk at hp
  simp only [Bool.and_eq_true, decide_eq_true_eq, ile_iff] at hp
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hlen0, hA0⟩, hlen⟩, hA⟩, hcb⟩, htb'⟩, hz0⟩, hz1⟩, hΘ⟩, hB⟩ := hp
  have hTa := mem_subnodeI hs hΓm j l
  have hTb := mem_subnodeI hs hΓm j (l + 1)
  rw [← hta] at hTa
  rw [← htb] at hTb
  have hSCa := Fast.mem_sinCosTab hTa 2
  have hSCb := Fast.mem_sinCosTab hTb 2
  have h2p := twoP_pos
  -- `len/2^p ≤ t_b − t_a`
  have hlenR : (len : ℝ) / 2 ^ PP ≤ tb - ta :=
    (div_le_div_int hlen).trans (mem_halve_scale (p := 40) (k := 24) (mem_sub hTb hTa)).lo_le
  -- `A/2^p ≤ C_d′(t_a)`
  have hAR : (A : ℝ) / 2 ^ PP ≤ capDensity F.d ta := by
    have hA' := mem_mul (mem_pow hSCa.1 (F.d - 2)) (mem_invZ 64 (FamLit.d_cases hs) h3π)
    have hcd : sin ta ^ (F.d - 2) * (1 / ∫ x in (0 : ℝ)..π, sin x ^ (F.d - 2)) =
        capDensity F.d ta := by unfold capDensity; ring
    rw [hcd] at hA'
    exact (div_le_div_int hA).trans (mem_halve_scale (p := 40) (k := 24) hA').lo_le
  -- `C_{d−1}(arccos(tan(γ₀/2)/tan t_b)) ≤ B/2^p`
  have hBR : capMeasure (F.d - 1) (Real.arccos (tan (gamma0 / 2) / tan tb)) ≤ (B : ℝ) / 2 ^ PP := by
    have htanb := mem_divPos hcb hSCb.1 hSCb.2
    rw [← tan_eq_sin_div_cos] at htanb
    set Zt : DI := divPos 64 (sqrtNN 64 (ofRat 64 1 7)) (divPos 64
      (Fast.sinCosTab 64 (subnodeI F gammaHalfI.1 j (l + 1)) 2).1
      (Fast.sinCosTab 64 (subnodeI F gammaHalfI.1 j (l + 1)) 2).2) with hZt
    set z : ℝ := tan (gamma0 / 2) / tan tb with hzdef
    have h17 := mem_sqrtNN (p := 64) (mem_ofRat 64 1 (den := 7) (by norm_num))
    push_cast at h17
    have hz : Mem 64 Zt z := by
      rw [hZt, hzdef, tan_half_gamma0]
      exact mem_divPos htb' h17 htanb
    have hz0' : 0 ≤ z := by
      have := hz.lo_le
      have h' : (0 : ℝ) ≤ (Zt.lo : ℝ) / 2 ^ 64 := div_nonneg (by exact_mod_cast hz0) (by positivity)
      linarith
    have hz1' : z ≤ 1 := by
      have := hz.le_hi
      have h' : ((Zt.hi : Int) : ℝ) ≤ 2 ^ 64 := by
        have h'' : ((Zt.hi : Int) : ℝ) ≤ ((twoPow 64 : Int) : ℝ) := by exact_mod_cast hz1
        rwa [twoPow_cast] at h''
      have : (Zt.hi : ℝ) / 2 ^ 64 ≤ 1 := by rw [div_le_one (by positivity)]; exact h'
      linarith
    have hΘm := Fast.mem_acosFastPt hz hΘ
    have hS : Mem 64 (sqrtNN 64 (sub (ofInt 64 1) (mul 64 Zt Zt))) (Real.sqrt (1 - z ^ 2)) := by
      have := mem_sqrtNN (p := 64) (mem_sub (mem_ofNat 64 1) (mem_mul hz hz))
      simpa [sq] using this
    have hd' : F.d - 1 = 4 ∨ F.d - 1 = 5 ∨ F.d - 1 = 6 := by
      rcases FamLit.d_cases hs with h | h | h <;> omega
    have hB' := mem_capLowerEncl 64 hd' hπ h3π (by linarith) hz1' hΘm hS hz
    exact (mem_halve_scale (p := 40) (k := 24) hB').le_hi.trans (div_le_div_int hB)
  -- the term against the constant lower bound of the integrand
  have hk0 : (0 : ℝ) ≤ k := by positivity
  have hk1 : (0 : ℝ) ≤ (k : ℝ) - 1 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  set lowr : ℝ := k * capDensity F.d ta *
    max 0 (1 - ((k : ℝ) - 1) * capMeasure (F.d - 1) (Real.arccos (tan (gamma0 / 2) / tan tb)))
    with hlowr
  have hterm : (fwTermV k len A B : ℝ) / 2 ^ PP ≤ (tb - ta) * lowr := by
    unfold fwTermV
    have hpp : (0 : Int) < twoPow PP * twoPow PP := by have := twoPow_pos PP; positivity
    have hdiv := int_div_le (len * k * A * max 0 (twoPow PP - ((k : Int) - 1) * B)) hpp
    have hmax : max 0 (2 ^ PP - ((k : ℝ) - 1) * (B : ℝ)) / 2 ^ PP ≤
        max 0 (1 - ((k : ℝ) - 1) *
          capMeasure (F.d - 1) (Real.arccos (tan (gamma0 / 2) / tan tb))) := by
      rw [div_le_iff₀ h2p]
      have := mul_le_mul_of_nonneg_left hBR hk1
      rcases le_or_gt (2 ^ PP - ((k : ℝ) - 1) * (B : ℝ)) 0 with h0 | h0
      · rw [max_eq_left h0]; exact mul_nonneg (le_max_left _ _) h2p.le
      · rw [max_eq_right h0.le]
        calc 2 ^ PP - ((k : ℝ) - 1) * (B : ℝ)
            = (1 - ((k : ℝ) - 1) * ((B : ℝ) / 2 ^ PP)) * 2 ^ PP := by field_simp
          _ ≤ max 0 (1 - ((k : ℝ) - 1) * capMeasure (F.d - 1)
              (Real.arccos (tan (gamma0 / 2) / tan tb))) * 2 ^ PP := by
              apply mul_le_mul_of_nonneg_right _ h2p.le
              exact le_trans (by linarith) (le_max_right _ _)
    have hlen' : (0 : ℝ) ≤ (len : ℝ) / 2 ^ PP := div_nonneg (by exact_mod_cast hlen0) h2p.le
    have hA' : (0 : ℝ) ≤ (A : ℝ) / 2 ^ PP := div_nonneg (by exact_mod_cast hA0) h2p.le
    have hdens0 : 0 ≤ capDensity F.d ta := capDensity_nonneg (by linarith) (by linarith)
    calc ((len * k * A * max 0 (twoPow PP - ((k : Int) - 1) * B) /
            (twoPow PP * twoPow PP) : Int) : ℝ) / 2 ^ PP
        ≤ ((len * k * A * max 0 (twoPow PP - ((k : Int) - 1) * B) : Int) : ℝ) /
            ((twoPow PP * twoPow PP : Int) : ℝ) / 2 ^ PP := div_le_div_of_nonneg_right hdiv h2p.le
      _ = ((len : ℝ) / 2 ^ PP) * k * ((A : ℝ) / 2 ^ PP) *
            (max 0 (2 ^ PP - ((k : ℝ) - 1) * (B : ℝ)) / 2 ^ PP) := by
          push_cast
          simp only [twoPow_cast]
          field_simp
      _ ≤ (tb - ta) * k * capDensity F.d ta *
            max 0 (1 - ((k : ℝ) - 1) * capMeasure (F.d - 1)
              (Real.arccos (tan (gamma0 / 2) / tan tb))) := by
          apply mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hlenR hk0) hAR
            hA' (by nlinarith)) hmax (by positivity)
          exact mul_nonneg (mul_nonneg (by linarith) hk0) hdens0
      _ = (tb - ta) * lowr := by rw [hlowr]; ring
  -- and the constant below the integral
  have hint := wFW_intervalIntegrable (k := k) (γ := gamma0) hd (by linarith) hab hb2
  have hmono := intervalIntegral.integral_mono_on hab intervalIntegrable_const hint
    (fun t ht => wFW_piece_lower hd hk hγ0 hga hab hb2 ht)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  linarith

/-- **One band is sound**: its integer lower sum from piece `l₀` on is at most the FW integral
from `t_{l₀}` to the end of the band. -/
theorem bandSum_le (hF : F.famCheck = true) (hh : W.fwHead F = true) {k : ℕ} (hk : 1 ≤ k)
    {j : ℕ} (hj : j + 1 ≤ W.nfw) :
    ∀ (ls as bs : List Int) (l₀ : ℕ), fwBandOk F gammaHalfI.1 j l₀ ls as bs = true →
      (bandSum k ls as bs : ℝ) / 2 ^ PP ≤
        ∫ t in (subnode F j l₀)..(subnode F j NSUB), wFW F.d k gamma0 t := by
  have hs := FamLit.shape_of_fam hF
  have hd := FamLit.three_le_d hs
  obtain ⟨hnfw, -, hxhalf, -⟩ := head_facts hF hh
  have hjn : j + 1 ≤ F.n := hj.trans hnfw
  have hγ0 := gamma0_pos
  -- the band lies in `[γ₀/2, x_{j+1}] ⊂ (0, π/2)`
  have hb2 : ∀ l ≤ NSUB, subnode F j l < π / 2 := fun l hl =>
    lt_of_le_of_lt ((subnode_le hF hjn hl).trans (FamLit.x_le_x hs hj hnfw)) hxhalf
  have hle : ∀ l m, l ≤ m → subnode F j l ≤ subnode F j m := by
    intro l m hlm
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hlm
    induction c with
    | zero => simp
    | succ c ih => exact (ih (by omega)).trans (subnode_mono hF hjn)
  intro ls
  induction ls with
  | nil =>
    intro as bs l₀ h
    rcases as with _ | ⟨a, as⟩ <;> rcases bs with _ | ⟨b, bs⟩ <;> simp [fwBandOk] at h
    subst h
    simp [bandSum]
  | cons len ls ih =>
    intro as bs l₀ h
    rcases as with _ | ⟨A, as⟩ <;> rcases bs with _ | ⟨B, bs⟩ <;> simp only [fwBandOk] at h
    all_goals try exact absurd h Bool.false_ne_true
    rw [Bool.and_eq_true] at h
    obtain ⟨hp, hrest⟩ := h
    -- `l₀ < NSUB`: the rest of the band is a nonempty-or-terminal walk that ends at `NSUB`
    have hl₀ : l₀ < NSUB := by
      have key : ∀ (ls as bs : List Int) (l : ℕ), fwBandOk F gammaHalfI.1 j l ls as bs = true →
          l ≤ NSUB := by
        intro ls
        induction ls with
        | nil =>
          intro as bs l h
          rcases as with _ | ⟨a, as⟩ <;> rcases bs with _ | ⟨b, bs⟩ <;> simp [fwBandOk] at h
          omega
        | cons x xs ihx =>
          intro as bs l h
          rcases as with _ | ⟨a, as⟩ <;> rcases bs with _ | ⟨b, bs⟩ <;> simp only [fwBandOk] at h
          all_goals try exact absurd h Bool.false_ne_true
          rw [Bool.and_eq_true] at h
          have := ihx as bs (l + 1) h.2
          omega
      have := key ls as bs (l₀ + 1) hrest
      omega
    have h1 := term_le_piece hF hh hk hj hl₀ hp
    have h2 := ih as bs (l₀ + 1) hrest
    have hint : ∀ a b, a ≤ b → b ≤ NSUB →
        IntervalIntegrable (wFW F.d k gamma0) volume (subnode F j a) (subnode F j b) :=
      fun a b hab hb => wFW_intervalIntegrable hd
        (by linarith [subnode_ge hF hjn (j := j) (l := a)]) (hle a b hab) (hb2 b hb)
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint l₀ (l₀ + 1) (by omega) hl₀)
      (hint (l₀ + 1) NSUB hl₀ le_rfl)]
    simp only [bandSum]
    push_cast
    rw [add_div]
    linarith

end FwLit

namespace RowLit

variable {F : FamLit} {W : FwLit} {R : RowLit}

/-- The FW integral floor at the start of band `j` (`t_{j,0}`: `γ₀/2` for `j = 0`, `x_j` beyond). -/
noncomputable def fwI (F : FamLit) (k : ℕ) (j : ℕ) : ℝ :=
  k * capMeasure F.d (gamma0 / 2) + ∫ t in (gamma0 / 2)..(subnode F j 0), wFW F.d k gamma0 t

/-- **The row walk is sound**: every shipped floor along the walk is below `fwI` at its node. -/
theorem fwRowWalk_sound (hF : F.famCheck = true) (hh : W.fwHead F = true) {k : ℕ} (hk : 1 ≤ k) :
    ∀ (lss ass bss : List (List Int)) (j₀ : ℕ) (prev : Int) (fs : List Int),
      j₀ + lss.length ≤ W.nfw →
      fwTabWalk F gammaHalfI.1 j₀ lss ass bss = true → fwRowWalk k prev fs lss ass bss = true →
      (prev : ℝ) / 2 ^ PP ≤ fwI F k j₀ →
      ∀ i < lss.length, ∀ f, fs[i]? = some f → (f : ℝ) / 2 ^ PP ≤ fwI F k (j₀ + i + 1) := by
  have hs := FamLit.shape_of_fam hF
  have hd := FamLit.three_le_d hs
  obtain ⟨hnfw, -, hxhalf, -⟩ := FwLit.head_facts hF hh
  have hγ0 := gamma0_pos
  intro lss
  induction lss with
  | nil => intro _ _ _ _ _ _ _ _ _ i hi; simp at hi
  | cons ls lss ih =>
    intro ass bss j₀ prev fs hlen hT hR hprev i hi f hf
    rcases ass with _ | ⟨as, ass⟩ <;> rcases bss with _ | ⟨bs, bss⟩
    all_goals try simp [fwTabWalk] at hT
    rcases fs with _ | ⟨f₀, fs⟩
    · simp [fwRowWalk] at hR
    simp only [fwRowWalk, Bool.and_eq_true, ile_iff] at hR
    obtain ⟨hf₀, hR⟩ := hR
    obtain ⟨hband, hT⟩ := hT
    simp only [List.length_cons] at hlen hi
    have hj : j₀ + 1 ≤ W.nfw := by omega
    have hjn : j₀ + 1 ≤ F.n := hj.trans hnfw
    -- `fwI (j₀ + 1) = fwI j₀ + ∫ over band j₀`
    have hstep : fwI F k (j₀ + 1) = fwI F k j₀ +
        ∫ t in (subnode F j₀ 0)..(subnode F j₀ NSUB), wFW F.d k gamma0 t := by
      unfold fwI
      rw [← subnode_last hs hjn, add_assoc, intervalIntegral.integral_add_adjacent_intervals]
      · apply wFW_intervalIntegrable hd (by linarith) (subnode_ge hF hjn)
        exact lt_of_le_of_lt ((subnode_le hF hjn (Nat.zero_le _)).trans
          (FamLit.x_le_x hs hj hnfw)) hxhalf
      · apply wFW_intervalIntegrable hd (by linarith [subnode_ge hF hjn (j := j₀) (l := 0)])
        · have key : ∀ m, subnode F j₀ 0 ≤ subnode F j₀ m := by
            intro m
            induction m with
            | zero => exact le_rfl
            | succ m ihm => exact ihm.trans (subnode_mono hF hjn)
          exact key NSUB
        · exact lt_of_le_of_lt ((subnode_le hF hjn le_rfl).trans (FamLit.x_le_x hs hj hnfw)) hxhalf
    have hB := FwLit.bandSum_le hF hh hk hj ls as bs 0 hband
    have hf₀' : (f₀ : ℝ) / 2 ^ PP ≤ fwI F k (j₀ + 1) := by
      have := div_le_div_int hf₀
      push_cast at this
      rw [add_div] at this
      rw [hstep]
      linarith
    rcases i with _ | i
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at hf
      subst hf
      simpa using hf₀'
    · simp only [List.getElem?_cons_succ] at hf
      have := ih ass bss (j₀ + 1) f₀ fs (by omega) hT hR hf₀' i (by omega) f hf
      rwa [show j₀ + 1 + i + 1 = j₀ + (i + 1) + 1 by omega] at this

/-- **The floors are sound**: `f_i/2^p ≤ G_E(x_i)` on the row's class. -/
theorem floors_of_fw (hF : F.famCheck = true) (hR : R.rowCheck F = true)
    (hT : W.fwTabCheck F = true) (hW : R.fwRowCheck F W = true) :
    ∀ i ≤ F.n, ∀ Ecode ∈ rowClass F.d R.k F.L,
      (R.fL.getD i 0 : ℝ) / 2 ^ PP ≤ G Ecode (F.x i) := by
  have hs := FamLit.shape_of_fam hF
  have hd := FamLit.three_le_d hs
  have hd2 : 2 ≤ F.d := by omega
  unfold FwLit.fwTabCheck at hT
  rw [Bool.and_eq_true] at hT
  obtain ⟨hh, hTw⟩ := hT
  obtain ⟨hnfw, hnfw1, hxhalf, hlenW, -⟩ := FwLit.head_facts hF hh
  obtain ⟨hk1, -, -, hfl, -⟩ := row_facts hR
  obtain ⟨-, hf0, -⟩ := start_facts hF hR
  obtain ⟨hx0pos, hx0γ, hγx1, -⟩ := FamLit.x0_facts hF
  unfold fwRowCheck at hW
  rw [Bool.and_eq_true] at hW
  obtain ⟨hW1, hW2⟩ := hW
  have hπ := Real.pi_pos
  have hγ0 := gamma0_pos
  have hk0 : (0 : ℝ) ≤ R.k := by positivity
  -- the integer base is below `k C_d(γ₀/2) = fwI 0`
  have hbase : (((R.k : Int) * (F.Cbar.getD (F.nodes.getD 0 F.J) (0, 0)).1 : Int) : ℝ) / 2 ^ PP ≤
      fwI F R.k 0 := by
    unfold fwI
    rw [subnode_zero_zero, intervalIntegral.integral_same, add_zero]
    obtain ⟨g, hg, hm⟩ := FamLit.Cbar_some hF (FamLit.nodes_le_J hs (Nat.zero_le _))
    rw [List.getD_eq_getElem?_getD, hg, Option.getD_some]
    have hx0 : F.x 0 = F.nodes.getD 0 F.J * F.h := rfl
    rw [← hx0] at hm
    have hmono := capMeasure_mono hd2 ⟨hx0pos.le, FamLit.x_le_pi hs (Nat.zero_le F.n)⟩
      ⟨by linarith, by linarith [gamma0_le_half_pi]⟩ hx0γ
    push_cast
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hm.lo_le.trans hmono) hk0
  have hwalk := fwRowWalk_sound hF hh hk1 W.fwLen W.fwA W.fwB 0 _ (R.fL.drop 1)
    (by rw [hlenW]; omega) hTw hW1 hbase
  -- the bound at a node `1 ≤ i ≤ nfw`
  have hnode : ∀ i, 1 ≤ i → i ≤ W.nfw → ∀ Ecode ∈ rowClass F.d R.k F.L,
      (R.fL.getD i 0 : ℝ) / 2 ^ PP ≤ G Ecode (F.x i) := by
    intro i hi1 hinfw Ecode hE
    obtain ⟨hcard, hunit, hsep, -⟩ := hE
    have hin : i ≤ F.n := hinfw.trans hnfw
    have hfi : (R.fL.drop 1)[i - 1]? = some (R.fL.getD i 0) := by
      rw [List.getElem?_drop, show 1 + (i - 1) = i by omega, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega)]
      rfl
    have h1 := hwalk (i - 1) (by rw [hlenW]; omega) _ hfi
    rw [show 0 + (i - 1) + 1 = i by omega] at h1
    have hfw := (fw_floor hd Ecode hunit hγ0 (gamma0_le_half_pi.trans (by linarith)) hsep).2
    rw [hcard] at hfw
    have hxi : F.x i < π / 2 := lt_of_le_of_lt (FamLit.x_le_x hs hinfw hnfw) hxhalf
    have hxiγ : gamma0 / 2 ≤ F.x i := hγx1.trans (FamLit.x_le_x hs hi1 hin)
    have hG := hfw (F.x i) hxiγ hxi
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    unfold fwI at h1
    rw [subnode_succ_zero hs] at h1
    linarith
  intro i hi Ecode hE
  rcases Nat.eq_zero_or_pos i with rfl | hi1
  · rw [hf0]; simp only [Int.cast_zero, zero_div]; exact G_nonneg Ecode _
  rcases le_or_gt i W.nfw with hinfw | hgt
  · exact hnode i hi1 hinfw Ecode hE
  · obtain ⟨top, htop, hall⟩ := opt_eq_true hW2
    have htop' : top = R.fL.getD W.nfw 0 := by
      rw [List.getD_eq_getElem?_getD, htop]; rfl
    rw [List.all_eq_true] at hall
    have hmem : R.fL.getD i 0 ∈ R.fL.drop (W.nfw + 1) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      exact List.mem_iff_getElem.2 ⟨i - (W.nfw + 1), by simp; omega,
        by simp [List.getElem_drop]; congr 1; omega⟩
    have hle := (ile_iff _ _).1 (hall _ hmem)
    rw [htop'] at hle
    exact (div_le_div_int hle).trans ((hnode W.nfw hnfw1 le_rfl Ecode hE).trans
      (G_mono Ecode (FamLit.x_le_x hs hgt.le hi)))

end RowLit

end Sausage.Small.DP
