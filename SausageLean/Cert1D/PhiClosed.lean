module

public import SausageLean.HighArity
public import SausageLean.Cert1D.Psi1GenIntegrals

@[expose] public section

/-!
# `Φ_d` in closed form, and the facts its certificate needs

The function `Φ_d` of `HighArity.lean`:
`Φ_d(R) = (√2^d − T_d) C^c_d(R − π/4) − ∫_{π/4}^{π/2} w_d(t) C^c_d(R − t) dt`, with
`C^c_d(r) = C_d(max 0 (min π r))` (`capClamp`), `w_d(t) = d csc^d t cot t` (`wpart`),
`C_d(x) = ∫_0^x sin^{d−2} / ∫_0^π sin^{d−2}` (`capMeasure`).

* `capMeasure_eq_Jsin`: `C_d(x) = Jsin (d−2) 0 x / Jsin (d−2) 0 π` (`integral_sin_pow_eq_Jsin`
  twice). `Jsin_pi_pos`: the denominator is `∫_0^π sin^{d−2} > 0` (`integral_sin_pow_pos`).
* `capClamp_nonneg`, `capClamp_mono`: `C^c_d ≥ 0` and monotone on `ℝ` (`capMeasure_mono` on
  `[0, π]`, `capMeasure_zero`, the clamp).
* `integral_J3n'`: `Cert1D/Psi1GenIntegrals.lean`'s `integral_J3n` with its range hypotheses
  weakened to what its proof uses: `sin δ ≠ 0` and `sin (x + δ) > 0` on `[a, b]`
  (`0 < a + δ`, `b + δ < π`). Same proof.
* `phi_integral_eq` — **the closed form of the integral, by parts**: `w_d(t) = −(csc^d t)′`
  (`d/dt (1/sin t)^d = −d (1/sin t)^d cos t / sin t`), and for `R − t ∈ (0, π)`,
  `d/dt C^c_d(R − t) = −sin^{d−2}(R − t) / ∫_0^π sin^{d−2}` (FTC on `capMeasure`,
  `intervalIntegral.integral_hasDerivAt_right`); the clamp is inactive on `[π/4, π/2]` when
  `R ≥ π/2` (then `R − t ∈ [R − π/2, R − π/4] ⊆ [0, π]` for `R < π`), and when `π/4 ≤ R < π/2`
  the integrand vanishes on `[R, π/2]` (`C^c_d(R − t) = C_d(0) = 0` for `t ≥ R`), so integrate by
  parts on `[π/4, R]` (boundary term `csc^d R · C_d(0) = 0` at `t = R`). Then
  `∫ w_d(t) C^c_d(R − t) dt = [−csc^d t C^c_d(R − t)]_{π/4}^{T} + ∫_{π/4}^{T} csc^d t ·
  (−sin^{d−2}(R − t)/N) dt` with `T = min R (π/2)`, `N = Jsin (d−2) 0 π`; `csc(π/4) = √2`,
  `csc(π/2) = 1`; the substitution `u = R − t` (`intervalIntegral.integral_comp_sub_left`)
  turns the last integral into `∫_{R−T}^{R−π/4} sin^{d−2} u / sin^d (R − u) du`, and
  `sin (R − u) = sin (u + (π − R))` (`Real.sin_pi_sub`), so it is `J3n d (R − T) (R − π/4) (π − R)`
  by `integral_J3n'` (`sin (π − R) = sin R > 0`, `u + (π − R) = π − t ∈ [π/2, 3π/4]`).
  `R − T = max 0 (R − π/2)`. Tools: `intervalIntegral.integral_mul_deriv_eq_deriv_mul` (parts),
  `intervalIntegral.integral_add_adjacent_intervals`, `integral_congr` on the vanishing piece.
* `phi_integral_mono`: the integral is monotone in `R` (`w_d ≥ 0` on `[π/4, π/2]`, `C^c_d`
  monotone; `intervalIntegral.integral_mono_on`; integrability from continuity: `wpart` is
  continuous where `sin > 0`, `capMeasure_continuous`).
* `Rmax_le_of_bounds`: an upper bound on `R_max(m, γ)` from one evaluation of `C_d`:
  `r′ = π + γ/2 − R_e ∈ [0, π]` lies in the set defining `capInv d (m C_d(γ/2))` when
  `C_d(r′) ≤ m C_d(γ/2)`, which follows by monotonicity from the dyadic-end evaluation
  `C_d(π + g_hi/2 − R_e) ≤ m C_d(g_lo/2)`; then `capInv ≥ r′` (`le_csSup`; the set is bounded by
  `π` — `HighArity.lean`'s private `aux_highar_le_capInv`, copy) and `R_max ≤ R_e`.
-/

open Real Sausage MeasureTheory Set

noncomputable section

namespace Sausage.Cert1D

/-! ### Private helpers (copied from `HighArity.lean`'s private `aux_highar_*` lemmas) -/

private lemma aux_phi_sin_ne {c t : ℝ} (hc : c ≤ π / 2) (ht : t ∈ Icc (π / 4) c) :
    sin t ≠ 0 :=
  (Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1, Real.pi_pos])
    (by linarith [ht.2, Real.pi_pos])).ne'

private lemma aux_phi_wpart_continuousOn (d : ℕ) {c : ℝ} (hc : c ≤ π / 2) :
    ContinuousOn (wpart d) (Icc (π / 4) c) := by
  have hs : ∀ t ∈ Icc (π / 4) c, Real.sin t ≠ 0 := fun t ht => aux_phi_sin_ne hc ht
  unfold wpart
  exact (continuousOn_const.mul ((continuousOn_const.div Real.continuous_sin.continuousOn
    hs).pow d)).mul (Real.continuous_cos.continuousOn.div Real.continuous_sin.continuousOn hs)

/-- `w = −(d/dt) csc^d`. -/
private lemma aux_phi_F_hasDerivAt {d : ℕ} (hd : 1 ≤ d) {t : ℝ} (hs : Real.sin t ≠ 0) :
    HasDerivAt (fun x => -(1 / Real.sin x) ^ d) (wpart d t) t := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  have h := (((Real.hasDerivAt_sin t).inv hs).pow (k + 1)).neg
  convert h using 1
  · funext x; simp [one_div]
  · unfold wpart
    simp only [Nat.add_sub_cancel, Pi.inv_apply, one_div, pow_succ]
    field_simp

private lemma aux_phi_wpart_nonneg (d : ℕ) {t : ℝ} (ht : t ∈ Icc (π / 4) (π / 2)) :
    0 ≤ wpart d t := by
  have hs : 0 < Real.sin t :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1, Real.pi_pos]) (by linarith [ht.2, Real.pi_pos])
  have hc : 0 ≤ Real.cos t :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
  unfold wpart
  positivity

private lemma aux_phi_capClamp_of_mem (d : ℕ) {r : ℝ} (h0 : 0 ≤ r) (hπ : r ≤ π) :
    capClamp d r = capMeasure d r := by
  unfold capClamp; rw [min_eq_right hπ, max_eq_right h0]

private lemma aux_phi_capClamp_of_nonpos (d : ℕ) {r : ℝ} (h : r ≤ 0) : capClamp d r = 0 := by
  unfold capClamp
  rw [min_eq_right (h.trans Real.pi_pos.le), max_eq_left h, capMeasure_zero]

private lemma aux_phi_capClamp_continuous {d : ℕ} (hd : 2 ≤ d) (R : ℝ) :
    Continuous fun t => capClamp d (R - t) := by
  unfold capClamp
  exact (capMeasure_continuous hd).comp (continuous_const.max (continuous_const.min
    (continuous_const.sub continuous_id)))

private lemma aux_phi_integrable {d : ℕ} (hd : 2 ≤ d) (R : ℝ) {a b : ℝ} (ha : π / 4 ≤ a)
    (hab : a ≤ b) (hb : b ≤ π / 2) :
    IntervalIntegrable (fun t => wpart d t * capClamp d (R - t)) volume a b := by
  have hw : ContinuousOn (wpart d) (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact (aux_phi_wpart_continuousOn d hb).mono (Icc_subset_Icc ha le_rfl)
  exact ((aux_phi_capClamp_continuous hd R).intervalIntegrable _ _).continuousOn_mul hw

/-- `d/dy [(sin y / sin (y+δ))^{m+1} / ((m+1) sin δ)] = sin^m y / sin^{m+2} (y+δ)` where
`sin (y + δ) ≠ 0` (the antiderivative behind `J3n`; same computation as `integral_J3n`). -/
private lemma aux_phi_Q_hasDerivAt (m : ℕ) {δ y : ℝ} (hδ : sin δ ≠ 0) (hy : sin (y + δ) ≠ 0) :
    HasDerivAt (fun y => (sin y / sin (y + δ)) ^ (m + 1) / (((m : ℝ) + 1) * sin δ))
      (sin y ^ m / sin (y + δ) ^ (m + 2)) y := by
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hsh : HasDerivAt (fun y => sin (y + δ)) (cos (y + δ)) y := by
    have := ((hasDerivAt_id' y).add_const δ).sin
    simpa using this
  have h := (((Real.hasDerivAt_sin y).div hsh hy).pow (m + 1)).div_const
    (((m : ℝ) + 1) * sin δ)
  convert h using 1
  have hid : cos y * sin (y + δ) - sin y * cos (y + δ) = sin δ := by
    have := Real.sin_sub (y + δ) y
    rw [show y + δ - y = δ by ring] at this
    rw [this]; ring
  simp only [Pi.div_apply, Nat.add_sub_cancel]
  rw [hid]
  push_cast
  field_simp
  rw [div_pow, pow_add]
  field_simp

/-- FTC for `C_d`: `C_d′(x) = sin^m x / ∫_0^π sin^m` (`d = m + 2`, every `x`). -/
private lemma aux_phi_capMeasure_hasDerivAt (m : ℕ) (x : ℝ) :
    HasDerivAt (capMeasure (m + 2)) (sin x ^ m / ∫ t in (0 : ℝ)..π, sin t ^ m) x := by
  have h := ((Real.continuous_sin.pow m).integral_hasStrictDerivAt 0 x).hasDerivAt.div_const
    (∫ t in (0 : ℝ)..π, sin t ^ m)
  have hfun : capMeasure (m + 2) =
      fun u => (∫ t in (0 : ℝ)..u, sin t ^ m) / ∫ t in (0 : ℝ)..π, sin t ^ m := by
    funext u; unfold capMeasure; simp only [Nat.add_sub_cancel]
  rw [hfun]
  exact h

/-- **The by-parts identity on `[π/4, T]`** (`π/4 ≤ T ≤ π/2`, `T ≤ R < π`, `d = m + 2`): the clamp
is inactive there, and `A(t) = −csc^d t · C_d(R − t) + Q(R − t)/N` is an antiderivative of
`w_d(t) C_d(R − t)`, `Q(y) = (sin y / sin (y + π − R))^{d−1} / ((d−1) sin (π − R))`. -/
private lemma aux_phi_byparts (m : ℕ) {R T : ℝ} (h1 : π / 4 ≤ T) (h2 : T ≤ π / 2) (hTR : T ≤ R)
    (hR : R < π) :
    ∫ t in (π / 4)..T, wpart (m + 2) t * capClamp (m + 2) (R - t) =
      √2 ^ (m + 2) * capMeasure (m + 2) (R - π / 4) -
        (1 / sin T) ^ (m + 2) * capMeasure (m + 2) (R - T) -
        J3n (m + 2) (R - T) (R - π / 4) (π - R) / ∫ t in (0 : ℝ)..π, sin t ^ m := by
  have hNpos : 0 < ∫ t in (0 : ℝ)..π, sin t ^ m := _root_.integral_sin_pow_pos m
  set N := ∫ t in (0 : ℝ)..π, sin t ^ m with hN
  have hsδ : sin (π - R) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])).ne'
  have hcongr : EqOn (fun t => wpart (m + 2) t * capClamp (m + 2) (R - t))
      (fun t => wpart (m + 2) t * capMeasure (m + 2) (R - t)) (uIcc (π / 4) T) := by
    intro t ht
    rw [uIcc_of_le h1] at ht
    simp only
    rw [aux_phi_capClamp_of_mem _ (by linarith [ht.2]) (by linarith [ht.1, Real.pi_pos])]
  rw [intervalIntegral.integral_congr hcongr]
  set Q : ℝ → ℝ := fun y =>
    (sin y / sin (y + (π - R))) ^ (m + 1) / (((m : ℝ) + 1) * sin (π - R)) with hQ
  have hderiv : ∀ t ∈ uIcc (π / 4) T, HasDerivAt
      (fun t => -(1 / sin t) ^ (m + 2) * capMeasure (m + 2) (R - t) + Q (R - t) / N)
      (wpart (m + 2) t * capMeasure (m + 2) (R - t)) t := by
    intro t ht
    rw [uIcc_of_le h1] at ht
    have hs : 0 < sin t := Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1, Real.pi_pos])
      (by linarith [ht.2, Real.pi_pos])
    have hsin : sin (R - t + (π - R)) = sin t := by
      rw [show R - t + (π - R) = π - t by ring, Real.sin_pi_sub]
    have hF := aux_phi_F_hasDerivAt (d := m + 2) (by omega) hs.ne'
    have hsub : HasDerivAt (fun t => R - t) (-1) t := (hasDerivAt_id t).const_sub R
    have hC : HasDerivAt (fun t => capMeasure (m + 2) (R - t)) (sin (R - t) ^ m / N * (-1)) t :=
      (aux_phi_capMeasure_hasDerivAt m (R - t)).comp t hsub
    have hQd : HasDerivAt (fun t => Q (R - t))
        (sin (R - t) ^ m / sin (R - t + (π - R)) ^ (m + 2) * (-1)) t :=
      (aux_phi_Q_hasDerivAt m (y := R - t) hsδ (by rw [hsin]; exact hs.ne')).comp t hsub
    have := (hF.mul hC).add (hQd.div_const N)
    convert this using 1
    rw [hsin]
    simp only [one_div, inv_pow]
    field_simp
    ring
  have hint : IntervalIntegrable (fun t => wpart (m + 2) t * capMeasure (m + 2) (R - t)) volume
      (π / 4) T := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le h1]
    exact (aux_phi_wpart_continuousOn (m + 2) h2).mul
      ((capMeasure_continuous (by omega)).comp (continuous_const.sub continuous_id)).continuousOn
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hJ : J3n (m + 2) (R - T) (R - π / 4) (π - R) = Q (R - π / 4) - Q (R - T) := by
    simp only [J3n, hQ]
    rw [show m + 2 - 1 = m + 1 by omega]
    push_cast
    ring
  have hs4 : 1 / sin (π / 4) = √2 := by
    rw [Real.sin_pi_div_four, one_div_div, Real.div_sqrt]
  rw [hJ, hs4]
  ring

/-! ### The theorems -/

/-- `C_d(x) = Jsin (d−2) 0 x / Jsin (d−2) 0 π`. -/
theorem capMeasure_eq_Jsin (d : ℕ) (x : ℝ) :
    capMeasure d x = Jsin (d - 2) 0 x / Jsin (d - 2) 0 π := by
  unfold capMeasure
  rw [integral_sin_pow_eq_Jsin, integral_sin_pow_eq_Jsin]

/-- `0 < Jsin n 0 π` (it is `∫_0^π sin^n`). -/
theorem Jsin_pi_pos (n : ℕ) : 0 < Jsin n 0 π := by
  rw [← integral_sin_pow_eq_Jsin]
  exact _root_.integral_sin_pow_pos n

/-- `0 ≤ C^c_d` (`d ≥ 2`). -/
theorem capClamp_nonneg {d : ℕ} (hd : 2 ≤ d) (r : ℝ) : 0 ≤ capClamp d r := by
  unfold capClamp
  have h := capMeasure_mono hd ⟨le_rfl, Real.pi_pos.le⟩
    ⟨le_max_left 0 (min π r), max_le Real.pi_pos.le (min_le_left π r)⟩ (le_max_left 0 (min π r))
  rw [capMeasure_zero] at h
  exact h

/-- `C^c_d` is monotone on `ℝ` (`d ≥ 2`). -/
theorem capClamp_mono {d : ℕ} (hd : 2 ≤ d) : Monotone (capClamp d) := by
  intro r r' h
  unfold capClamp
  exact capMeasure_mono hd
    ⟨le_max_left 0 (min π r), max_le Real.pi_pos.le (min_le_left π r)⟩
    ⟨le_max_left 0 (min π r'), max_le Real.pi_pos.le (min_le_left π r')⟩
    (max_le_max le_rfl (min_le_min le_rfl h))

/-- `∫_a^b sin^{n−2} x / sin^n (x+δ) dx = J3n n a b δ` whenever `sin δ ≠ 0` and `sin (x + δ) > 0`
on `[a, b]`. -/
theorem integral_J3n' {n : ℕ} (hn : 2 ≤ n) {a b δ : ℝ} (hδ : sin δ ≠ 0) (hab : a ≤ b)
    (ha : 0 < a + δ) (hb : b + δ < π) :
    ∫ x in a..b, sin x ^ (n - 2) / sin (x + δ) ^ n = J3n n a b δ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hsinpos : ∀ x ∈ uIcc a b, 0 < sin (x + δ) := by
    intro x hx
    rw [uIcc_of_le hab] at hx
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2])
  have hderiv : ∀ x ∈ uIcc a b, HasDerivAt
      (fun y => (sin y / sin (y + δ)) ^ (m + 1) / (((m : ℝ) + 1) * sin δ))
      (sin x ^ m / sin (x + δ) ^ (m + 2)) x :=
    fun x hx => aux_phi_Q_hasDerivAt m hδ (hsinpos x hx).ne'
  simp only [Nat.add_sub_cancel]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv]
  · unfold J3n
    rw [show m + 2 - 1 = m + 1 by omega]
    push_cast
    ring_nf
  · refine ContinuousOn.intervalIntegrable ?_
    refine (Real.continuous_sin.continuousOn.pow m).div
      ((Real.continuous_sin.comp (continuous_id.add continuous_const)).continuousOn.pow (m + 2)) ?_
    intro x hx
    exact pow_ne_zero (m + 2) (hsinpos x hx).ne'

/-- **The closed form of `Φ_d`'s integral** for `π/4 ≤ R < π`, `d ≥ 3`:
`∫_{π/4}^{π/2} w_d(t) C^c_d(R − t) dt = √2^d C^c_d(R − π/4) − C^c_d(R − π/2)
  − J3n d (max 0 (R − π/2)) (R − π/4) (π − R) / Jsin (d−2) 0 π`.
This is the paper's closed form of `Φ_d`. -/
theorem phi_integral_eq {d : ℕ} (hd : 3 ≤ d) {R : ℝ} (h1 : π / 4 ≤ R) (h2 : R < π) :
    ∫ t in (π / 4)..(π / 2), wpart d t * capClamp d (R - t) =
      √2 ^ d * capClamp d (R - π / 4) - capClamp d (R - π / 2) -
        J3n d (max 0 (R - π / 2)) (R - π / 4) (π - R) / Jsin (d - 2) 0 π := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
  rw [show m + 2 - 2 = m by omega, ← integral_sin_pow_eq_Jsin,
    aux_phi_capClamp_of_mem _ (by linarith) (by linarith [Real.pi_pos])]
  rcases le_or_gt (π / 2) R with hR | hR
  · rw [aux_phi_byparts m (by linarith [Real.pi_pos]) le_rfl hR h2,
      aux_phi_capClamp_of_mem _ (by linarith) (by linarith [Real.pi_pos]),
      max_eq_right (by linarith : (0 : ℝ) ≤ R - π / 2), Real.sin_pi_div_two]
    ring
  · have hint1 := aux_phi_integrable (d := m + 2) (by omega) R le_rfl h1 hR.le
    have hint2 := aux_phi_integrable (d := m + 2) (by omega) R h1 hR.le le_rfl
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    have hzero : ∫ t in R..(π / 2), wpart (m + 2) t * capClamp (m + 2) (R - t) = 0 := by
      have hc : EqOn (fun t => wpart (m + 2) t * capClamp (m + 2) (R - t)) (fun _ => (0 : ℝ))
          (uIcc R (π / 2)) := by
        intro t ht
        rw [uIcc_of_le hR.le] at ht
        simp only
        rw [aux_phi_capClamp_of_nonpos _ (by linarith [ht.1]), mul_zero]
      rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_zero]
    rw [hzero, aux_phi_byparts m h1 hR.le le_rfl h2, sub_self, capMeasure_zero,
      aux_phi_capClamp_of_nonpos _ (by linarith), max_eq_left (by linarith : R - π / 2 ≤ 0)]
    ring

/-- `Φ_d`'s integral is monotone in `R` (`d ≥ 3`). -/
theorem phi_integral_mono {d : ℕ} (hd : 3 ≤ d) {R R' : ℝ} (h : R ≤ R') :
    ∫ t in (π / 4)..(π / 2), wpart d t * capClamp d (R - t) ≤
      ∫ t in (π / 4)..(π / 2), wpart d t * capClamp d (R' - t) := by
  have hab : π / 4 ≤ π / 2 := by linarith [Real.pi_pos]
  refine intervalIntegral.integral_mono_on hab (aux_phi_integrable (by omega) R le_rfl hab le_rfl)
    (aux_phi_integrable (by omega) R' le_rfl hab le_rfl) fun t ht => ?_
  exact mul_le_mul_of_nonneg_left (capClamp_mono (by omega) (by linarith))
    (aux_phi_wpart_nonneg d ht)

private lemma aux_phi_le_capInv {d : ℕ} {s r : ℝ} (hr0 : 0 ≤ r) (hrπ : r ≤ π)
    (hrs : capMeasure d r ≤ s) : r ≤ capInv d s :=
  le_csSup ⟨π, fun _ hr => hr.2.1⟩ ⟨hr0, hrπ, hrs⟩

/-- **An upper bound on `R_max(m, γ)`** from one `C_d` comparison at dyadic ends `g_lo ≤ γ ≤ g_hi`:
if `C_d(π + g_hi/2 − R_e) ≤ m C_d(g_lo/2)` then `R_max(m, γ) ≤ R_e` (`d ≥ 2`, `0 ≤ g_lo`,
`g_hi ≤ π`, `g_hi/2 ≤ R_e ≤ π + g_lo/2`). -/
theorem Rmax_le_of_bounds {d m : ℕ} (hd : 2 ≤ d) {γ glo ghi Re : ℝ} (hlo : glo ≤ γ)
    (hhi : γ ≤ ghi) (h0 : 0 ≤ glo) (hπ : ghi ≤ π) (hRe1 : ghi / 2 ≤ Re) (hRe2 : Re ≤ π + glo / 2)
    (hC : capMeasure d (π + ghi / 2 - Re) ≤ m * capMeasure d (glo / 2)) :
    Rmax d m γ ≤ Re := by
  have hmono := capMeasure_mono hd
  have h1 : capMeasure d (π + γ / 2 - Re) ≤ capMeasure d (π + ghi / 2 - Re) :=
    hmono ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have h2 : capMeasure d (glo / 2) ≤ capMeasure d (γ / 2) :=
    hmono ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h3 : capMeasure d (π + γ / 2 - Re) ≤ m * capMeasure d (γ / 2) :=
    h1.trans (hC.trans (mul_le_mul_of_nonneg_left h2 hm))
  have h4 := aux_phi_le_capInv (by linarith) (by linarith) h3
  unfold Rmax
  linarith

end Sausage.Cert1D

#print axioms Sausage.Cert1D.capMeasure_eq_Jsin
#print axioms Sausage.Cert1D.Jsin_pi_pos
#print axioms Sausage.Cert1D.capClamp_nonneg
#print axioms Sausage.Cert1D.capClamp_mono
#print axioms Sausage.Cert1D.integral_J3n'
#print axioms Sausage.Cert1D.phi_integral_eq
#print axioms Sausage.Cert1D.phi_integral_mono
#print axioms Sausage.Cert1D.Rmax_le_of_bounds
