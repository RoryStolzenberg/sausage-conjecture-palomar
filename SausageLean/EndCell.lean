module

public import SausageLean.Kernel
public import SausageLean.Analytic
public import SausageLean.SpherePolar

@[expose] public section

/-!
# The END identity `𝔐({η}, 2) = 0` and the pieces of `∫ h^d` (the twin of the antipodal-pair identity)

Kept apart from `KeyProp.lean` so that the two-claimant closed form (`PairClosed.lean`) can use
the END identity as its anchor `J(90°) = π/K_d` without a cycle. Three lemmas are public for that
use: `wRad_two_eq_sec`,
`wRad_two_eq_csc` (`h = sec` on `[0, π/4]`, `h = csc` on `[π/4, π/2)`) and
`half_pi_le_alphaE_iff_forall`.
-/

open MeasureTheory Metric Set InnerProductGeometry
open scoped RealInnerProductSpace Real

noncomputable section

namespace Sausage

/-! ### `k = 1`: the END identity -/

/-- `K_d = ∫_0^π sin^d` for `d ≥ 1` (`K_1 = 2`, `K_2 = π/2`, and both sides satisfy
`X_{n+2} = (n+1)/(n+2) X_n`: `kappa_add_two` twice, `integral_sin_pow`). -/
theorem K_eq_integral_sin_pow {d : ℕ} (hd : 1 ≤ d) :
    K d = ∫ t in (0 : ℝ)..π, Real.sin t ^ d := by
  have hrec : ∀ m : ℕ, 1 ≤ m → K (m + 2) = ((m : ℝ) + 1) / ((m : ℝ) + 2) * K m := by
    intro m hm
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    have h1 := kappa_add_two (j + 1)
    have h2 := kappa_add_two j
    have hk0 := kappa_pos j
    have hk1 := kappa_pos (j + 1)
    simp only [K, show j + 1 + 2 - 1 = j + 2 by omega, show j + 1 - 1 = j by omega]
    rw [h1, h2]
    push_cast
    field_simp
    ring
  have hirec : ∀ m : ℕ, (∫ t in (0 : ℝ)..π, Real.sin t ^ (m + 2)) =
      ((m : ℝ) + 1) / ((m : ℝ) + 2) * ∫ t in (0 : ℝ)..π, Real.sin t ^ m := by
    intro m
    rw [integral_sin_pow]
    simp
  have key : ∀ n : ℕ, K (n + 1) = (∫ t in (0 : ℝ)..π, Real.sin t ^ (n + 1)) ∧
      K (n + 2) = ∫ t in (0 : ℝ)..π, Real.sin t ^ (n + 2) := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, ?_⟩
      · simp [K, kappa_one, kappa_zero, integral_sin]; norm_num
      · rw [K_two]; simp
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      rw [show n + 1 + 2 = (n + 1) + 2 by ring, hrec (n + 1) (by omega), hirec (n + 1), ih.1]
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  exact (key n).1

/-- The closed great hemisphere `{⟨u, v⟩ ≤ 0}`, `v ≠ 0`, has `ω`-measure `½` (antipodal symmetry
plus `omega_hyperplane_null`; a private copy of the `Claimants.lean` argument). -/
private lemma aux_kp_omega_halfspace {d : ℕ} (hd : 1 ≤ d) {v : E d} (hv : v ≠ 0) :
    (omega d).real {u | ⟪(u : E d), v⟫ ≤ 0} = 1 / 2 := by
  set A := {u : sphere (0 : E d) 1 | ⟪(u : E d), v⟫ ≤ 0} with hA
  set B := {u : sphere (0 : E d) 1 | 0 ≤ ⟪(u : E d), v⟫} with hB
  have hBm : MeasurableSet B :=
    (isClosed_le continuous_const (continuous_subtype_val.inner continuous_const)).measurableSet
  have hmap := omega_map_linearIsometryEquiv (d := d) (LinearIsometryEquiv.neg ℝ)
  set F : sphere (0 : E d) 1 → sphere (0 : E d) 1 :=
    fun u => ⟨(LinearIsometryEquiv.neg ℝ) (u : E d), by simp⟩ with hFdef
  have hF : Measurable F :=
    ((continuous_subtype_val.neg).subtype_mk _).measurable
  have hBA : ((omega d).map F) B = omega d A := by
    rw [Measure.map_apply hF hBm]
    congr 1
    ext u
    simp [hFdef, hA, hB, inner_neg_left]
  rw [hmap] at hBA
  have hAB : A ∪ B = univ := eq_univ_of_forall fun u => by
    rcases le_total ⟪(u : E d), v⟫ 0 with h | h
    · exact Or.inl h
    · exact Or.inr h
  have hnull : omega d (A ∩ B) = 0 :=
    measure_mono_null (fun u hu => le_antisymm hu.1 hu.2) (omega_hyperplane_null hv)
  have hsum := measure_union_add_inter A hBm (μ := omega d)
  rw [hAB, hnull, add_zero, omega_univ hd, hBA] at hsum
  have h := congrArg ENNReal.toReal hsum
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at h
  rw [measureReal_def]
  linarith

/-- `α_{η}(u) = ∠(u, η)`. -/
theorem alphaE_singleton {d : ℕ} (η u : E d) : alphaE {η} u = angle u η := by
  simp [alphaE]

/-- `θ({η}) = ½` for a unit `η` (`d ≥ 1`): `{π/2 ≤ ∠(u, η)} = {⟨u, η⟩ ≤ 0}` is a closed great
hemisphere. -/
theorem thetaCode_singleton_eq_half {d : ℕ} (hd : 1 ≤ d) {η : E d} (hη : ‖η‖ = 1) :
    thetaCode {η} = 1 / 2 := by
  have hη0 : η ≠ 0 := by rintro rfl; simp at hη
  unfold thetaCode
  simp_rw [alphaE_singleton, ← inner_nonpos_iff_pi_div_two_le_angle]
  exact aux_kp_omega_halfspace hd hη0

/-- On `[0, π/4]`, `h(x) = wRad 2 x = sec x`. -/
theorem wRad_two_eq_sec {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ π / 4) :
    wRad 2 x = 1 / Real.cos x := by
  have hxπ : x < π / 2 := by linarith [Real.pi_pos]
  have hc : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hxπ⟩
  have hsc : Real.sin x ≤ Real.cos x := by
    rw [← Real.sin_pi_div_two_sub]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
      (by linarith) (by linarith)
  have hc4 : Real.sqrt 2 / 2 ≤ Real.cos x := by
    rw [← Real.cos_pi_div_four]
    exact Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos]) h1
  have hs2 : (0 : ℝ) < Real.sqrt 2 := by positivity
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hsec : 1 / Real.cos x ≤ Real.sqrt 2 := by
    rw [div_le_iff₀ hc]; nlinarith
  have hcsc : 1 / Real.cos x ≤ cscCap x := by
    unfold cscCap
    split_ifs with hs
    · exact hsec
    · have hs0 : 0 < Real.sin x := lt_of_le_of_ne (Real.sin_nonneg_of_nonneg_of_le_pi h0
        (by linarith [Real.pi_pos])) (Ne.symm hs)
      exact le_min (one_div_le_one_div_of_le hs0 hsc) hsec
  unfold wRad
  simp only [hxπ, ↓reduceIte]
  rw [show (2 : ℝ) / 2 / Real.cos x = 1 / Real.cos x by ring,
    min_eq_left hsec, min_eq_left hcsc]

/-- On `[π/4, π/2)`, `h(x) = wRad 2 x = csc x`. -/
theorem wRad_two_eq_csc {x : ℝ} (h0 : π / 4 ≤ x) (h1 : x < π / 2) :
    wRad 2 x = 1 / Real.sin x := by
  have hc : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h1⟩
  have hcs : Real.cos x ≤ Real.sin x := by
    rw [← Real.sin_pi_div_two_sub]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
      (by linarith) (by linarith)
  have hs4 : Real.sqrt 2 / 2 ≤ Real.sin x := by
    rw [← Real.sin_pi_div_four]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) h1.le h0
  have hs : 0 < Real.sin x := lt_of_lt_of_le hc hcs
  have hs2 : (0 : ℝ) < Real.sqrt 2 := by positivity
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hcsc : 1 / Real.sin x ≤ Real.sqrt 2 := by
    rw [div_le_iff₀ hs]; nlinarith
  have hsec : 1 / Real.sin x ≤ 1 / Real.cos x := one_div_le_one_div_of_le hc hcs
  unfold wRad cscCap
  simp only [h1, hs.ne', ↓reduceIte]
  rw [show (2 : ℝ) / 2 / Real.cos x = 1 / Real.cos x by ring,
    min_eq_left hcsc, min_eq_right (le_min hsec hcsc)]

/-- The `[0, π/4]` piece: `∫ sec^{n+2} sin^n = ∫ tan^n sec² = 1/(n+1)`. -/
private lemma aux_kp_piece_sec (n : ℕ) :
    ∫ x in (0 : ℝ)..π / 4, wRad 2 x ^ (n + 2) * Real.sin x ^ n = 1 / ((n : ℝ) + 1) := by
  have hcos : ∀ x ∈ uIcc (0 : ℝ) (π / 4), Real.cos x ≠ 0 := by
    intro x hx
    rw [uIcc_of_le (by positivity)] at hx
    exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hx.1], by
      linarith [Real.pi_pos, hx.2]⟩).ne'
  have heq : EqOn (fun x => wRad 2 x ^ (n + 2) * Real.sin x ^ n)
      (fun x => Real.tan x ^ n * (1 / Real.cos x ^ 2)) (uIcc 0 (π / 4)) := by
    intro x hx
    have hc := hcos x hx
    rw [uIcc_of_le (by positivity)] at hx
    simp only
    rw [wRad_two_eq_sec hx.1 hx.2, Real.tan_eq_sin_div_cos]
    ring
  rw [intervalIntegral.integral_congr heq]
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) (π / 4), HasDerivAt
      (fun y => Real.tan y ^ (n + 1) / ((n : ℝ) + 1))
      (Real.tan x ^ n * (1 / Real.cos x ^ 2)) x := by
    intro x hx
    have h := ((Real.hasDerivAt_tan (hcos x hx)).pow (n + 1)).div_const ((n : ℝ) + 1)
    convert h using 1
    have : (n : ℝ) + 1 ≠ 0 := by positivity
    simp only [Nat.add_sub_cancel]
    push_cast
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv]
  · simp [Real.tan_pi_div_four]
  · refine ContinuousOn.intervalIntegrable ?_
    refine ContinuousOn.mul ?_ ?_
    · exact (Real.continuousOn_tan.mono fun x hx => hcos x hx).pow n
    · exact continuousOn_const.div (Real.continuous_cos.continuousOn.pow 2)
        fun x hx => pow_ne_zero 2 (hcos x hx)

/-- The `[π/4, π/2]` piece: `∫ csc^{n+2} sin^n = ∫ csc² = 1`. -/
private lemma aux_kp_piece_csc (n : ℕ) :
    ∫ x in π / 4..π / 2, wRad 2 x ^ (n + 2) * Real.sin x ^ n = 1 := by
  have hsin : ∀ x ∈ uIcc (π / 4) (π / 2), 0 < Real.sin x := by
    intro x hx
    rw [uIcc_of_le (by linarith [Real.pi_pos])] at hx
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos, hx.1])
      (by linarith [Real.pi_pos, hx.2])
  have heq : EqOn (fun x => wRad 2 x ^ (n + 2) * Real.sin x ^ n)
      (fun x => 1 / Real.sin x ^ 2) (uIcc (π / 4) (π / 2)) := by
    intro x hx
    have hs := (hsin x hx).ne'
    rw [uIcc_of_le (by linarith [Real.pi_pos])] at hx
    simp only
    rcases hx.2.lt_or_eq with hlt | heq
    · rw [wRad_two_eq_csc hx.1 hlt, div_pow, one_pow, pow_add]
      field_simp
    · rw [heq, wRad_of_half_pi_le le_rfl, Real.sin_pi_div_two]; simp
  rw [intervalIntegral.integral_congr heq]
  have hderiv : ∀ x ∈ uIcc (π / 4) (π / 2), HasDerivAt
      (fun y => -(Real.cos y / Real.sin y)) (1 / Real.sin x ^ 2) x := by
    intro x hx
    have hs := (hsin x hx).ne'
    have h := ((Real.hasDerivAt_cos x).div (Real.hasDerivAt_sin x) hs).neg
    convert h using 1
    field_simp
    nlinarith [Real.sin_sq_add_cos_sq x]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv]
  · have h4 : Real.sin (π / 4) ≠ 0 := by rw [Real.sin_pi_div_four]; positivity
    simp [Real.cos_pi_div_four, Real.sin_pi_div_four]
  · refine ContinuousOn.intervalIntegrable ?_
    exact continuousOn_const.div (Real.continuous_sin.continuousOn.pow 2)
      fun x hx => pow_ne_zero 2 (hsin x hx).ne'

/-- The `[π/2, π]` piece: there `h ≡ 1`, and `∫_{π/2}^π sin^n = ½ ∫_0^π sin^n`. -/
private lemma aux_kp_piece_flat (n : ℕ) :
    ∫ x in π / 2..π, wRad 2 x ^ (n + 2) * Real.sin x ^ n =
      (∫ x in (0 : ℝ)..π, Real.sin x ^ n) / 2 := by
  have heq : EqOn (fun x => wRad 2 x ^ (n + 2) * Real.sin x ^ n)
      (fun x => Real.sin x ^ n) (uIcc (π / 2) π) := by
    intro x hx
    rw [uIcc_of_le (by linarith [Real.pi_pos])] at hx
    simp [wRad_of_half_pi_le hx.1]
  rw [intervalIntegral.integral_congr heq]
  have hsym : (∫ x in (0 : ℝ)..π / 2, Real.sin x ^ n) = ∫ x in π / 2..π, Real.sin x ^ n := by
    have h := intervalIntegral.integral_comp_sub_left (fun x => Real.sin x ^ n)
      (a := π / 2) (b := π) π
    simp only [Real.sin_pi_sub, sub_self] at h
    rw [show π - π / 2 = π / 2 by ring] at h
    exact h.symm
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (μ := volume) (f := fun x => Real.sin x ^ n) (a := 0) (b := π / 2) (c := π)
    ((Real.continuous_sin.pow n).intervalIntegrable _ _)
    ((Real.continuous_sin.pow n).intervalIntegrable _ _)
  rw [← hsplit, hsym]
  ring

/-- `|h(x)^d| ≤ √2^d` on `[0, π]`. -/
private lemma aux_kp_abs_wKernel_le (d : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) π) :
    |wKernel d 2 x| ≤ Real.sqrt 2 ^ d := by
  have h1 := one_le_wRad (L := 2) le_rfl hx.1 hx.2
  have h2 := wRad_le_sqrt_two (L := 2) hx.1
  unfold wKernel
  rw [abs_pow, abs_of_nonneg (by linarith)]
  exact pow_le_pow_left₀ (by linarith) h2 d

/-- The integrand `h(x)^{n+2} sin^n x` is interval integrable on every subinterval of `[0, π]`
(bounded and measurable). -/
private lemma aux_kp_intervalIntegrable (n : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ π) :
    IntervalIntegrable (fun x => wRad 2 x ^ (n + 2) * Real.sin x ^ n) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  refine Measure.integrableOn_of_bounded (M := Real.sqrt 2 ^ (n + 2)) measure_Icc_lt_top.ne
    (((measurable_wRad 2).pow_const _).mul
      (Real.continuous_sin.measurable.pow_const n)).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall fun x hx => ?_)
  have hx' : x ∈ Icc (0 : ℝ) π := ⟨ha.trans hx.1, hx.2.trans hb⟩
  have h1 := aux_kp_abs_wKernel_le (n + 2) hx'
  have h2 : |Real.sin x| ^ n ≤ 1 := pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one x)
  unfold wKernel at h1
  rw [Real.norm_eq_abs, abs_mul, abs_pow (Real.sin x)]
  calc |wRad 2 x ^ (n + 2)| * |Real.sin x| ^ n ≤ Real.sqrt 2 ^ (n + 2) * 1 :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = Real.sqrt 2 ^ (n + 2) := mul_one _

/-- **The END integral**: `∫_0^π h(x)^{n+2} sin^n x dx = 1/(n+1) + 1 + ½ ∫_0^π sin^n`
(`h = min(sec, csc)` below `90°`, `1` above; the three pieces `[0, π/4]`, `[π/4, π/2]`,
`[π/2, π]`). -/
theorem integral_wRad_two_pow (n : ℕ) :
    ∫ x in (0 : ℝ)..π, wRad 2 x ^ (n + 2) * Real.sin x ^ n =
      1 / ((n : ℝ) + 1) + 1 + (∫ x in (0 : ℝ)..π, Real.sin x ^ n) / 2 := by
  have hp := Real.pi_pos
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := π / 2)
      (aux_kp_intervalIntegrable n le_rfl (by linarith) (by linarith))
      (aux_kp_intervalIntegrable n (by linarith) (by linarith) le_rfl),
    ← intervalIntegral.integral_add_adjacent_intervals (b := π / 4)
      (aux_kp_intervalIntegrable n le_rfl (by linarith) (by linarith))
      (aux_kp_intervalIntegrable n (by linarith) (by linarith) (by linarith)),
    aux_kp_piece_sec, aux_kp_piece_csc, aux_kp_piece_flat]

/-- `∫_0^π sin^{n+2} = (n+1)/(n+2) ∫_0^π sin^n` (Wallis; the boundary terms vanish). -/
private lemma aux_kp_integral_sin_pow_succ_succ (n : ℕ) :
    (∫ t in (0 : ℝ)..π, Real.sin t ^ (n + 2)) =
      ((n : ℝ) + 1) / ((n : ℝ) + 2) * ∫ t in (0 : ℝ)..π, Real.sin t ^ n := by
  rw [integral_sin_pow]
  simp

/-- **The END identity** (`𝔐({η}, 2) = 0`, i.e. `E_cap = T/2`):
the touching one-claimant frame has margin exactly `0` — the sausage end cell. The integral is
`∫_{x < 90°} min(sec x, csc x)^d dω = T_d/2` (equivalently `J(90°) = π/K_d`), and
`θ({η}) = ½`. Proved from polar coordinates about `η` (`integral_angle_eq`, `SpherePolar.lean`),
`integral_wRad_two_pow`, `K_eq_integral_sin_pow` and `thetaCode_singleton_eq_half`. -/
theorem Mnear_singleton_two {d : ℕ} (hd : 2 ≤ d) {η : E d} (hη : ‖η‖ = 1) :
    Mnear d {η} 2 = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := ⟨d - 2, by omega⟩
  have hI := integral_angle_eq hd hη (f := wKernel (n + 2) 2)
    ((measurable_wRad 2).pow_const _) (M := Real.sqrt 2 ^ (n + 2))
    (fun x hx => aux_kp_abs_wKernel_le (n + 2) hx)
  unfold Mnear
  simp_rw [alphaE_singleton]
  rw [thetaCode_singleton_eq_half (by omega) hη, hI]
  simp only [wKernel, Nat.add_sub_cancel]
  rw [integral_wRad_two_pow n, K_eq_integral_sin_pow (by omega),
    aux_kp_integral_sin_pow_succ_succ n]
  have hIpos := _root_.integral_sin_pow_pos (n := n)
  set I := ∫ t in (0 : ℝ)..π, Real.sin t ^ n
  have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
  field_simp
  ring

/-- **The `k = 1` rung**: `𝔐({η}, L) ≥ 0` for `L ≥ 2` (monotonicity of the margin in `L` + the END
identity). -/
theorem Mnear_singleton_nonneg {d : ℕ} (hd : 2 ≤ d) {η : E d} (hη : ‖η‖ = 1) {L : ℝ}
    (hL : 2 ≤ L) : 0 ≤ Mnear d {η} L :=
  (Mnear_singleton_two hd hη).symm.le.trans (Mnear_mono_L _ (by norm_num) hL)

/-- On a nonempty code, `π/2 ≤ α_E(u)` iff `⟨u, η⟩ ≤ 0` for every `η ∈ E`. -/
theorem half_pi_le_alphaE_iff_forall {d : ℕ} {D : Finset (E d)} (hD : D.Nonempty)
    (u : E d) : π / 2 ≤ alphaE D u ↔ ∀ η ∈ D, ⟪u, η⟫ ≤ 0 := by
  unfold alphaE
  simp only [hD, ↓reduceDIte, Finset.le_inf'_iff]
  exact forall₂_congr fun η _ => inner_nonpos_iff_pi_div_two_le_angle.symm

/-- An antipodal pair is flat: `θ({η, −η}) = 0` (the two closed hemispheres meet in a great
subsphere, `ω`-null). -/
theorem thetaCode_pair_eq_zero_of_antipodal {d : ℕ} {η η' : E d} (hη : ‖η‖ = 1)
    (hη' : ‖η'‖ = 1) (h : angle η η' = π) : thetaCode {η, η'} = 0 := by
  obtain ⟨hη0, r, hr, rfl⟩ := angle_eq_pi_iff.1 h
  have hr1 : r = -1 := by
    rw [norm_smul, hη, mul_one, Real.norm_eq_abs, abs_of_neg hr] at hη'
    linarith
  subst hr1
  have hsub : {u : sphere (0 : E d) 1 | π / 2 ≤ alphaE {η, (-1 : ℝ) • η} (u : E d)} ⊆
      {u | ⟪(u : E d), η⟫ = 0} := by
    intro u hu
    have h' := (half_pi_le_alphaE_iff_forall (Finset.insert_nonempty _ _) _).1 hu
    have h1 := h' η (by simp)
    have h2 := h' ((-1 : ℝ) • η) (by simp)
    rw [inner_smul_right] at h2
    show ⟪(u : E d), η⟫ = 0
    linarith
  unfold thetaCode
  rw [measureReal_def, measure_mono_null hsub (omega_hyperplane_null hη0), ENNReal.toReal_zero]

end Sausage
