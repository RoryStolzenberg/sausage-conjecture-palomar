module

public import SausageLean.Floors

@[expose] public section

/-!
# The kernels and the two route functionals

one canonical definition of each piecewise kernel, against which every lemma about the kernels
is stated:

* `wRad L x = min((L/2) sec x, csc x, √2)` for `x < 90°` and `1` for `x ≥ 90°` — the radius whose
  `d`-th power is the DP kernel `w_L(x)` of the Key Proposition (`w_L(x) =
  min((L/2) sec x, csc x, √2)^d` for `x < 90°` and `w_L(x) = 1` for `x ≥ 90°`). The value at
  `x = 0` (`csc 0 = +∞`) is rendered by `cscCap`, which returns the cap `√2` where `sin x = 0`;
  this avoids Lean's `1/0 = 0`.
* `Mnear d E L = 𝔐(E, L) := K_d ∫ w_L(α_E(u)) dω(u) + (2 − K_d) θ(E) − 2`, the near-code
  functional.
* `routeRad c Q u = min(w_Q(u), csc α_Q(u), √2)` with `w_Q(u) = min_{b ∈ Q, x_b < 90°}
  (L_b/2) sec x_b` the distance to the nearest wall of the claimant list `Q` along `u`, and
  `Mcap d c Q = M_cap(Q) := ∫_{A_Q > 0} (K_d routeRad^d − 2) dω` — the capped union route
  of a claimant list.
* `mstar d`, the threshold arity `m*_d` (`d + 1` at `d ≥ 23`).
-/

open MeasureTheory Metric Set InnerProductGeometry
open scoped RealInnerProductSpace Real

noncomputable section

namespace Sausage

/-! ### The threshold arity `m*_d` -/

/-- **`m*_d`** as the paper's table states it: `36, 39, 39, 37, 35, 34, 32, 31, 29, 28,
28, 27, 26, 26, 26, 25, 25, 25` at `d = 5 … 22`, and "For `d ≥ 23`, `m* = d + 1`" (the threshold
the Key Proposition requires, since it treats lists of at most `d` vectors there). The value at
`d ≤ 4` is never used. `Rung` and `split` (`Floors.lean`) keep the threshold as a parameter. -/
def mstar (d : ℕ) : ℕ :=
  if 23 ≤ d then d + 1 else
  match d with
  | 5 => 36 | 6 => 39 | 7 => 39 | 8 => 37 | 9 => 35 | 10 => 34 | 11 => 32 | 12 => 31
  | 13 => 29 | 14 => 28 | 15 => 28 | 16 => 27 | 17 => 26 | 18 => 26 | 19 => 26 | 20 => 25
  | 21 => 25 | 22 => 25 | _ => 24

theorem five_le_mstar (d : ℕ) : 5 ≤ mstar d := by
  unfold mstar
  split_ifs with h
  · omega
  · interval_cases d <;> simp

theorem mstar_of_twentythree {d : ℕ} (hd : 23 ≤ d) : mstar d = d + 1 := by
  unfold mstar
  simp [hd]

/-! ### Piecewise kernels -/

/-- `csc x` capped at `√2`, with `csc 0 = +∞` rendered as the cap: `min(1/sin x, √2)` where
`sin x ≠ 0`, `√2` where `sin x = 0`. -/
def cscCap (x : ℝ) : ℝ :=
  if Real.sin x = 0 then Real.sqrt 2 else min (1 / Real.sin x) (Real.sqrt 2)

/-- `sec p` capped at `√2`, with `sec = +∞` from `90°` on rendered as the cap. -/
def secCap (p : ℝ) : ℝ :=
  if p < π / 2 then min (1 / Real.cos p) (Real.sqrt 2) else Real.sqrt 2

/-- **The kernel radius** `min((L/2) sec x, csc x, √2)` for `x < 90°`, `1` for `x ≥ 90°`
(the floor radius of wall floor (ii), `Floors.lean`). -/
def wRad (L x : ℝ) : ℝ :=
  if x < π / 2 then min (min (L / 2 / Real.cos x) (Real.sqrt 2)) (cscCap x) else 1

/-- The DP kernel `w_L(x) = wRad(L, x)^d` (`= 1` beyond `90°`). -/
def wKernel (d : ℕ) (L x : ℝ) : ℝ := wRad L x ^ d

/-- The norm-free kernel radius `h(p) = min(sec p, csc p)` (`= wRad 2 p`),
`1` beyond `90°`. -/
abbrev hRad (p : ℝ) : ℝ := wRad 2 p

/-- The separation hypothesis of the Key Proposition: pairwise angles `≥ γ`. -/
def Separated {d : ℕ} (Ecode : Finset (E d)) (γ : ℝ) : Prop :=
  ∀ η ∈ Ecode, ∀ η' ∈ Ecode, η ≠ η' → γ ≤ angle η η'

/-! ### The near-code functional `𝔐(E, L)` -/

/-- **`𝔐(E, L)`**, the near-code functional of the Key Proposition:
`K_d ∫ w_L(α_E(u)) dω(u) + (2 − K_d) θ(E) − 2`. On the empty code `α_∅ ≡ π`, `θ(∅) = 1`, so
`𝔐(∅, L) = 0` (`Mnear_empty`), the first equality case. -/
def Mnear (d : ℕ) (Ecode : Finset (E d)) (L : ℝ) : ℝ :=
  K d * (∫ u, wKernel d L (alphaE Ecode (u : E d)) ∂(omega d)) + (2 - K d) * thetaCode Ecode - 2

/-! ### The capped union route `M_cap(Q)` of a claimant list -/

/-- The distance to the nearest wall of the claimant list `Q` (centres, about `c`) along `u`:
`w_Q(u) = min_{b ∈ Q, x_b < 90°} (L_b/2) sec x_b`, walls beyond `90°` and the
empty list rendered as the cap `√2` (they never bind under the cap). -/
def wallRad {d : ℕ} (c : E d) (Q : Finset (E d)) (u : E d) : ℝ :=
  if h : Q.Nonempty then
    Q.inf' h (fun b => if 0 < Real.cos (angle u (b - c)) then
      dist b c / 2 / Real.cos (angle u (b - c)) else Real.sqrt 2)
  else Real.sqrt 2

/-- The direction code of a claimant list. -/
abbrev dirs {d : ℕ} (c : E d) (Q : Finset (E d)) : Finset (E d) := Q.image (dir c)

/-- **The capped route radius** `Φ_cap(u) = min(w_Q(u), csc α_Q(u), √2)`. -/
def routeRad {d : ℕ} (c : E d) (Q : Finset (E d)) (u : E d) : ℝ :=
  min (min (wallRad c Q u) (Real.sqrt 2)) (cscCap (alphaE (dirs c Q) u))

/-- **`M_cap(Q)`**: the capped union route of the claimant list `Q` about `c`,
`∫_{A_Q > 0} (K_d Φ_cap(u)^d − 2) dω(u)`, `A_Q(u) = max_{b ∈ Q} ⟨u, ŷ_b⟩`.
`M_cap(∅) = 0` (nothing is served). -/
def Mcap (d : ℕ) (c : E d) (Q : Finset (E d)) : ℝ :=
  ∫ u in {u : sphere (0 : E d) 1 | 0 < maxCos (dirs c Q) (u : E d)},
    (K d * routeRad c Q (u : E d) ^ d - 2) ∂(omega d)

/-! ### Basic facts about the kernels -/

/-- Where `sin x ≥ 0` (in particular on `[0, π]`) the capped cosecant is at least `1`. -/
private lemma aux_kernel_one_le_cscCap {x : ℝ} (hs : 0 ≤ Real.sin x) : 1 ≤ cscCap x := by
  unfold cscCap
  split_ifs with h
  · exact Real.one_lt_sqrt_two.le
  · have hpos : 0 < Real.sin x := lt_of_le_of_ne hs (Ne.symm h)
    refine le_min ?_ Real.one_lt_sqrt_two.le
    rw [le_div_iff₀ hpos, one_mul]
    exact Real.sin_le_one x

/-- REFUTATION of `one_le_cscCap` as stated (no range hypothesis on `x`): at `x = −π/2`,
`sin x = −1` and `cscCap x = min(−1, √2) = −1 < 1`. The statement holds where `sin x ≥ 0`
(`aux_kernel_one_le_cscCap`), in particular on `[0, π]`. -/
lemma aux_kernel_one_le_cscCap_counterexample : ¬ (∀ x : ℝ, 1 ≤ cscCap x) := by
  intro h
  have hx := h (-(π / 2))
  have hs : Real.sin (-(π / 2)) = -1 := by rw [Real.sin_neg, Real.sin_pi_div_two]
  have hm : min (1 / (-1 : ℝ)) (Real.sqrt 2) = -1 := by
    rw [min_eq_left (by linarith [Real.sqrt_nonneg 2])]; norm_num
  rw [cscCap, hs, ite_eq_right (by norm_num), hm] at hx
  linarith

/-- `1 ≤ cscCap x` on `[0, π]`. Without the
range hypothesis it is false at `x = −π/2` (`aux_kernel_one_le_cscCap_counterexample`); every
consumer has `x = α_E(u) ∈ [0, π]`. -/
theorem one_le_cscCap {x : ℝ} (hx0 : 0 ≤ x) (hxπ : x ≤ π) : 1 ≤ cscCap x :=
  aux_kernel_one_le_cscCap (Real.sin_nonneg_of_nonneg_of_le_pi hx0 hxπ)

theorem cscCap_le_sqrt_two (x : ℝ) : cscCap x ≤ Real.sqrt 2 := by
  unfold cscCap
  split_ifs
  · exact le_rfl
  · exact min_le_right _ _

theorem cscCap_mul_sin_le (x : ℝ) : cscCap x * Real.sin x ≤ 1 := by
  unfold cscCap
  split_ifs with h
  · rw [h, mul_zero]; exact zero_le_one
  · rcases lt_or_gt_of_ne h with hneg | hpos
    · have hm : min (1 / Real.sin x) (Real.sqrt 2) = 1 / Real.sin x :=
        min_eq_left ((one_div_neg.2 hneg).le.trans (Real.sqrt_nonneg 2))
      rw [hm, one_div_mul_cancel h]
    · calc min (1 / Real.sin x) (Real.sqrt 2) * Real.sin x ≤ 1 / Real.sin x * Real.sin x :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) hpos.le
        _ = 1 := one_div_mul_cancel h

/-- `wRad = 1` from `90°` on. -/
theorem wRad_of_half_pi_le {L x : ℝ} (hx : π / 2 ≤ x) : wRad L x = 1 := by
  simp [wRad, not_lt.2 hx]

private lemma aux_kernel_cos_pos {x : ℝ} (hx0 : 0 ≤ x) (hx : x < π / 2) : 0 < Real.cos x :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hx⟩

/-- `1 ≤ wRad L x ≤ √2` for `L ≥ 2` and `x ∈ [0, π]`. -/
theorem one_le_wRad {L x : ℝ} (hL : 2 ≤ L) (hx0 : 0 ≤ x) (hxπ : x ≤ π) : 1 ≤ wRad L x := by
  unfold wRad
  split_ifs with h
  · have hcos := aux_kernel_cos_pos hx0 h
    refine le_min (le_min ?_ Real.one_lt_sqrt_two.le)
      (aux_kernel_one_le_cscCap (Real.sin_nonneg_of_nonneg_of_le_pi hx0 hxπ))
    rw [le_div_iff₀ hcos, one_mul]
    linarith [Real.cos_le_one x]
  · exact le_rfl

theorem wRad_le_sqrt_two {L x : ℝ} (hx0 : 0 ≤ x) : wRad L x ≤ Real.sqrt 2 := by
  unfold wRad
  split_ifs
  · exact (min_le_left _ _).trans (min_le_right _ _)
  · exact Real.one_lt_sqrt_two.le

/-- The kernel radius is non-decreasing in `L` (kernel dominance: a row at `L₀`
covers every `L ≥ L₀`). -/
theorem wRad_mono_L {L L' x : ℝ} (hLL : L ≤ L') (hx0 : 0 ≤ x) : wRad L x ≤ wRad L' x := by
  unfold wRad
  split_ifs with h
  · have hcos := aux_kernel_cos_pos hx0 h
    exact min_le_min_right _ (min_le_min_right _ (div_le_div_of_nonneg_right (by linarith)
      hcos.le))
  · exact le_rfl

/-- The three membership conditions of wall floor (ii) (`Floors.lean`) at `t = wRad L x`, `x < 90°`:
`t cos x ≤ L/2`, `t ≤ √2`, `t sin x ≤ 1`. -/
theorem wRad_conditions {L x : ℝ} (hL : 0 < L) (hx0 : 0 ≤ x) (hx : x < π / 2) :
    wRad L x * Real.cos x ≤ L / 2 ∧ wRad L x ≤ Real.sqrt 2 ∧ wRad L x * Real.sin x ≤ 1 := by
  have hcos := aux_kernel_cos_pos hx0 hx
  have hsin : 0 ≤ Real.sin x :=
    Real.sin_nonneg_of_nonneg_of_le_pi hx0 (by linarith [Real.pi_pos])
  have hw : wRad L x = min (min (L / 2 / Real.cos x) (Real.sqrt 2)) (cscCap x) := by
    simp [wRad, hx]
  rw [hw]
  refine ⟨?_, (min_le_left _ _).trans (min_le_right _ _), ?_⟩
  · calc _ ≤ L / 2 / Real.cos x * Real.cos x :=
          mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) hcos.le
      _ = L / 2 := div_mul_cancel₀ _ hcos.ne'
  · calc _ ≤ cscCap x * Real.sin x := mul_le_mul_of_nonneg_right (min_le_right _ _) hsin
      _ ≤ 1 := cscCap_mul_sin_le x

private lemma aux_kernel_measurable_cscCap : Measurable cscCap :=
  Measurable.ite (measurableSet_eq_fun Real.measurable_sin measurable_const) measurable_const
    ((measurable_const.div Real.measurable_sin).min measurable_const)

theorem measurable_wRad (L : ℝ) : Measurable (wRad L) :=
  Measurable.ite measurableSet_Iio
    (((measurable_const.div Real.measurable_cos).min measurable_const).min
      aux_kernel_measurable_cscCap) measurable_const

theorem measurable_cscCap : Measurable cscCap := aux_kernel_measurable_cscCap

/-- On the unit sphere, `u ↦ ∠(u, e)` is continuous (for every `e`, including `e = 0`). -/
private lemma aux_kernel_angle_continuous {d : ℕ} (e : E d) :
    Continuous fun u : sphere (0 : E d) 1 => angle (u : E d) e := by
  have h : (fun u : sphere (0 : E d) 1 => angle (u : E d) e) =
      fun u : sphere (0 : E d) 1 => Real.arccos (⟪(u : E d), e⟫ / (1 * ‖e‖)) := by
    funext u
    rw [angle, norm_eq_of_mem_sphere u]
  rw [h]
  exact Real.continuous_arccos.comp
    ((continuous_subtype_val.inner continuous_const).div_const _)

/-- `α_E` is continuous on the unit sphere. -/
private lemma aux_kernel_alphaE_continuous {d : ℕ} (Ecode : Finset (E d)) :
    Continuous fun u : sphere (0 : E d) 1 => alphaE Ecode (u : E d) := by
  unfold alphaE
  by_cases h : Ecode.Nonempty
  · simp only [h, dite_true]
    exact Continuous.finset_inf'_apply h (fun η _ => aux_kernel_angle_continuous η)
  · simp only [h, dite_false]
    exact continuous_const

/-- `maxCos E` is continuous on the unit sphere. -/
private lemma aux_kernel_maxCos_continuous {d : ℕ} (Ecode : Finset (E d)) :
    Continuous fun u : sphere (0 : E d) 1 => maxCos Ecode (u : E d) := by
  unfold maxCos
  by_cases h : Ecode.Nonempty
  · simp only [h, dite_true]
    exact Continuous.finset_sup'_apply h
      (fun η _ => continuous_subtype_val.inner continuous_const)
  · simp only [h, dite_false]
    exact continuous_const

/-- `α_E` is measurable on the sphere (it is continuous). -/
theorem measurable_alphaE {d : ℕ} (Ecode : Finset (E d)) :
    Measurable fun u : sphere (0 : E d) 1 => alphaE Ecode (u : E d) :=
  (aux_kernel_alphaE_continuous Ecode).measurable

theorem alphaE_nonneg {d : ℕ} (Ecode : Finset (E d)) (u : E d) : 0 ≤ alphaE Ecode u := by
  unfold alphaE
  split_ifs with h
  · exact Finset.le_inf' _ _ fun η _ => angle_nonneg _ _
  · exact Real.pi_pos.le

theorem alphaE_le_pi {d : ℕ} (Ecode : Finset (E d)) (u : E d) : alphaE Ecode u ≤ π := by
  unfold alphaE
  split_ifs with h
  · obtain ⟨η, hη⟩ := h
    exact (Finset.inf'_le _ hη).trans (angle_le_pi _ _)
  · exact le_rfl

/-- For `L ≥ 0` and `x ∈ [0, π]` the kernel radius is nonnegative. -/
private lemma aux_kernel_wRad_nonneg {L x : ℝ} (hL : 0 ≤ L) (hx0 : 0 ≤ x) (hxπ : x ≤ π) :
    0 ≤ wRad L x := by
  unfold wRad
  split_ifs with h
  · have hcos := aux_kernel_cos_pos hx0 h
    exact le_min (le_min (div_nonneg (by linarith) hcos.le) (Real.sqrt_nonneg 2))
      (zero_le_one.trans
        (aux_kernel_one_le_cscCap (Real.sin_nonneg_of_nonneg_of_le_pi hx0 hxπ)))
  · exact zero_le_one

private lemma aux_kernel_measurable_wKernel {d : ℕ} (Ecode : Finset (E d)) (L : ℝ) :
    Measurable fun u : sphere (0 : E d) 1 => wKernel d L (alphaE Ecode (u : E d)) :=
  ((measurable_wRad L).comp (measurable_alphaE Ecode)).pow_const d

/-- `integrable_wKernel` under the hypothesis it needs, `0 ≤ L` (bounded by `√2^d`). -/
private lemma aux_kernel_integrable_wKernel {d : ℕ} (Ecode : Finset (E d)) {L : ℝ}
    (hL : 0 ≤ L) :
    Integrable (fun u : sphere (0 : E d) 1 => wKernel d L (alphaE Ecode (u : E d))) (omega d) := by
  refine Integrable.of_bound (aux_kernel_measurable_wKernel Ecode L).aestronglyMeasurable
    (Real.sqrt 2 ^ d) (Filter.Eventually.of_forall fun u => ?_)
  have h0 := aux_kernel_wRad_nonneg hL (alphaE_nonneg Ecode u) (alphaE_le_pi Ecode u)
  rw [wKernel, Real.norm_of_nonneg (pow_nonneg h0 d)]
  exact pow_le_pow_left₀ h0 (wRad_le_sqrt_two (alphaE_nonneg Ecode u)) d

/-- The kernel composed with `α_E` is integrable against `ω` (bounded by `√2^d`, measurable).
Needs `0 ≤ L`: for `L < 0` the wall term
`(L/2) sec α` is unbounded below `90°` (`aux_kernel_integrable_wKernel_counterexample`, `d = 2`);
every consumer has `L = L_min ≥ 0` or `L = 2`. -/
theorem integrable_wKernel {d : ℕ} (Ecode : Finset (E d)) {L : ℝ} (hL : 0 ≤ L) :
    Integrable (fun u : sphere (0 : E d) 1 => wKernel d L (alphaE Ecode (u : E d))) (omega d) :=
  aux_kernel_integrable_wKernel Ecode hL

theorem measurable_routeRad {d : ℕ} (c : E d) (Q : Finset (E d)) :
    Measurable fun u : sphere (0 : E d) 1 => routeRad c Q (u : E d) := by
  have hwall : Measurable fun u : sphere (0 : E d) 1 => wallRad c Q (u : E d) := by
    unfold wallRad
    by_cases h : Q.Nonempty
    · simp only [h, dite_true]
      set g : E d → sphere (0 : E d) 1 → ℝ := fun b u =>
        if 0 < Real.cos (angle (u : E d) (b - c)) then
          dist b c / 2 / Real.cos (angle (u : E d) (b - c)) else Real.sqrt 2 with hg
      have hfun : (fun u : sphere (0 : E d) 1 => Q.inf' h (fun b => g b u)) = Q.inf' h g :=
        funext fun u => (Finset.apply_inf'_eq_inf'_comp (f := g) h
          (fun F : sphere (0 : E d) 1 → ℝ => F u) (fun _ _ => rfl)).symm
      rw [hfun]
      refine Finset.inf'_induction h g (p := Measurable) (fun _ hf _ hg' => hf.inf hg')
        fun b _ => ?_
      have hcos := (Real.continuous_cos.comp (aux_kernel_angle_continuous (b - c))).measurable
      exact Measurable.ite (measurableSet_lt measurable_const hcos)
        (measurable_const.div hcos) measurable_const
    · simp only [h, dite_false]
      exact measurable_const
  exact (hwall.min measurable_const).min (aux_kernel_measurable_cscCap.comp (measurable_alphaE _))

theorem routeRad_nonneg {d : ℕ} (c : E d) (Q : Finset (E d)) (u : E d) : 0 ≤ routeRad c Q u := by
  unfold routeRad
  refine le_min (le_min ?_ (Real.sqrt_nonneg 2)) (zero_le_one.trans (aux_kernel_one_le_cscCap
    (Real.sin_nonneg_of_nonneg_of_le_pi (alphaE_nonneg _ u) (alphaE_le_pi _ u))))
  unfold wallRad
  split_ifs with h
  · refine Finset.le_inf' _ _ fun b _ => ?_
    split_ifs with hc
    · exact div_nonneg (div_nonneg dist_nonneg zero_le_two) hc.le
    · exact Real.sqrt_nonneg 2
  · exact Real.sqrt_nonneg 2

theorem routeRad_le_sqrt_two {d : ℕ} (c : E d) (Q : Finset (E d)) (u : E d) :
    routeRad c Q u ≤ Real.sqrt 2 :=
  (min_le_left _ _).trans (min_le_right _ _)

/-- The served set `{A_Q > 0}` is open, hence measurable. -/
theorem measurableSet_served {d : ℕ} (Ecode : Finset (E d)) :
    MeasurableSet {u : sphere (0 : E d) 1 | 0 < maxCos Ecode (u : E d)} :=
  (isOpen_lt continuous_const (aux_kernel_maxCos_continuous Ecode)).measurableSet

/-- `𝔐(∅, L) = 0`: the empty code is the first equality case of the Key Proposition
(`α_∅ ≡ π` gives `w = 1`; `θ(∅) = 1`; `d ≥ 1`). -/
theorem Mnear_empty {d : ℕ} (hd : 1 ≤ d) (L : ℝ) : Mnear d ∅ L = 0 := by
  have hα : ∀ u : E d, alphaE (∅ : Finset (E d)) u = π := fun u => by simp [alphaE]
  have hw : wRad L π = 1 := wRad_of_half_pi_le (by linarith [Real.pi_pos])
  have h1 : (omega d).real univ = 1 := by rw [Measure.real, omega_univ hd, ENNReal.toReal_one]
  have hθ : thetaCode (∅ : Finset (E d)) = 1 := by
    unfold thetaCode
    have : {u : sphere (0 : E d) 1 | π / 2 ≤ alphaE (∅ : Finset (E d)) (u : E d)} = univ :=
      eq_univ_of_forall fun u => by
        simp only [mem_ofPred_eq, hα]
        linarith [Real.pi_pos]
    rw [this, h1]
  unfold Mnear
  simp only [wKernel, hα, hw, one_pow, integral_const, h1, smul_eq_mul, mul_one, hθ]
  ring

/-- `Mnear_mono_L` under the hypothesis it needs, `0 ≤ L` (then `0 ≤ wRad L ≤ wRad L'` pointwise
and both kernels are integrable). -/
private lemma aux_kernel_Mnear_mono_L {d : ℕ} (Ecode : Finset (E d)) {L L' : ℝ} (hL : 0 ≤ L)
    (hLL : L ≤ L') : Mnear d Ecode L ≤ Mnear d Ecode L' := by
  unfold Mnear
  have hK := K_pos d
  have hI : ∫ u, wKernel d L (alphaE Ecode (u : E d)) ∂(omega d) ≤
      ∫ u, wKernel d L' (alphaE Ecode (u : E d)) ∂(omega d) := by
    refine integral_mono (aux_kernel_integrable_wKernel Ecode hL)
      (aux_kernel_integrable_wKernel Ecode (hL.trans hLL)) fun u => ?_
    have h0 := aux_kernel_wRad_nonneg hL (alphaE_nonneg Ecode u) (alphaE_le_pi Ecode u)
    exact pow_le_pow_left₀ h0 (wRad_mono_L hLL (alphaE_nonneg Ecode u)) d
  linarith [mul_le_mul_of_nonneg_left hI hK.le]

/-- **Class inclusion in `L`**, the kernel half: `𝔐(E, L)` is non-decreasing in
`L`, so a bound at `L₀ = 2` covers every `L_min ∈ [2, 2√2]`. -/
-- `0 ≤ L` is needed: for `L ≤ L' < 0` and
-- even `d` the kernel decreases in `L` (`aux_kernel_Mnear_mono_L_counterexample`, the cross code
-- at `d = 2`). The paper's `L ≥ 2` makes it free.
theorem Mnear_mono_L {d : ℕ} (Ecode : Finset (E d)) {L L' : ℝ} (hL : 0 ≤ L) (hLL : L ≤ L') :
    Mnear d Ecode L ≤ Mnear d Ecode L' :=
  aux_kernel_Mnear_mono_L Ecode hL hLL

/-- **Class inclusion in `L`, the hole half**: `t(L)` is non-increasing in `L`, so a hole clause at `L₀ = 2`
is the weakest: `t(L) ≤ t(2)` for `L ≥ 2`. -/
theorem tHole_anti {L L' : ℝ} (hL : 0 < L) (hLL : L ≤ L') : tHole L' ≤ tHole L := by
  unfold tHole
  have h : 0 < 2 / Real.sqrt 3 - 1 := by linarith [two_div_sqrt_three_sub_one_gt]
  exact div_le_div_of_nonneg_left h.le hL hLL

/-- `L_min ≥ 0` unconditionally (`sInf ∅ = 0` when there is no claimant). -/
theorem Lmin_nonneg {d : ℕ} (C : Finset (E d)) (c : E d) : 0 ≤ Lmin C c := by
  classical
  unfold Lmin
  by_cases hne : (claimants C c).Nonempty
  · apply le_csInf
    · obtain ⟨b, hb⟩ := hne
      exact ⟨_, Finset.mem_coe.2 (Finset.mem_image_of_mem (fun b => dist b c) hb)⟩
    · intro x hx
      obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
      exact dist_nonneg
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne]; simp

/-- `M_cap(∅) = 0` (nothing is served). -/
theorem Mcap_empty {d : ℕ} (c : E d) : Mcap d c ∅ = 0 := by
  unfold Mcap
  have hS : {u : sphere (0 : E d) 1 | 0 < maxCos (dirs c (∅ : Finset (E d))) (u : E d)} = ∅ := by
    ext u
    simp [maxCos, dirs]
  rw [hS, setIntegral_empty]

/-! ### Refutations of `integrable_wKernel` and `Mnear_mono_L` at `L < 0`

For `L < 0` and `x ∈ [0, 90°)` the kernel radius is `wRad L x = (L/2) sec x < 0`, so `wKernel d L`
(an even power when `d` is even) is unbounded near `90°` and its order in `L` is reversed. -/

/-- For `L < 0` and `x ∈ [0, 90°)` the kernel radius is the (negative) wall term `(L/2) sec x`. -/
private lemma aux_kernel_wRad_neg {L x : ℝ} (hL : L < 0) (hx0 : 0 ≤ x) (hx : x < π / 2) :
    wRad L x = L / 2 / Real.cos x := by
  have hcos := aux_kernel_cos_pos hx0 hx
  have hneg : L / 2 / Real.cos x < 0 := div_neg_of_neg_of_pos (by linarith) hcos
  have hcsc := aux_kernel_one_le_cscCap
    (Real.sin_nonneg_of_nonneg_of_le_pi hx0 (by linarith [Real.pi_pos]))
  simp only [wRad, hx, ↓reduceIte]
  rw [min_eq_left (show L / 2 / Real.cos x ≤ Real.sqrt 2 by linarith [Real.sqrt_nonneg 2]),
    min_eq_left (show L / 2 / Real.cos x ≤ cscCap x by linarith)]

/-- The cross code `{±e₀, ±e₁}` in `ℝ²`. -/
private def aux_kernel_cross : Finset (E 2) :=
  {EuclideanSpace.single 0 1, -EuclideanSpace.single 0 1, EuclideanSpace.single 1 1,
    -EuclideanSpace.single 1 1}

private lemma aux_kernel_cross_good {u : E 2} (hu : ‖u‖ = 1) :
    ∃ η ∈ aux_kernel_cross, ‖η‖ = 1 ∧ 1 / 2 ≤ ⟪u, η⟫ := by
  have hsum : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have h := EuclideanSpace.real_norm_sq_eq u
    rw [hu, Fin.sum_univ_two] at h
    linarith
  have h0 : ⟪u, EuclideanSpace.single 0 1⟫ = u 0 := by simp [EuclideanSpace.inner_single_right]
  have h1 : ⟪u, EuclideanSpace.single 1 1⟫ = u 1 := by simp [EuclideanSpace.inner_single_right]
  have hn : ∀ i : Fin 2, ‖(EuclideanSpace.single i (1 : ℝ) : E 2)‖ = 1 := fun i => by simp
  by_cases hq : 1 / 4 ≤ u 0 ^ 2
  · rcases le_or_gt 0 (u 0) with hp | hp
    · exact ⟨EuclideanSpace.single 0 1, by simp [aux_kernel_cross], hn 0, by rw [h0]; nlinarith⟩
    · exact ⟨-EuclideanSpace.single 0 1, by simp [aux_kernel_cross], by rw [norm_neg]; exact hn 0,
        by rw [inner_neg_right, h0]; nlinarith⟩
  · have hq1 : 1 / 4 ≤ u 1 ^ 2 := by linarith
    rcases le_or_gt 0 (u 1) with hp | hp
    · exact ⟨EuclideanSpace.single 1 1, by simp [aux_kernel_cross], hn 1, by rw [h1]; nlinarith⟩
    · exact ⟨-EuclideanSpace.single 1 1, by simp [aux_kernel_cross], by rw [norm_neg]; exact hn 1,
        by rw [inner_neg_right, h1]; nlinarith⟩

/-- The cross code covers the circle within `60°`: `cos α ≥ 1/2`, hence `α < 90°`. -/
private lemma aux_kernel_cross_alphaE {u : E 2} (hu : ‖u‖ = 1) :
    1 / 2 ≤ Real.cos (alphaE aux_kernel_cross u) ∧ alphaE aux_kernel_cross u < π / 2 := by
  obtain ⟨η, hη, hη1, hin⟩ := aux_kernel_cross_good hu
  have hle : alphaE aux_kernel_cross u ≤ angle u η := by
    simp only [alphaE, show aux_kernel_cross.Nonempty from ⟨η, hη⟩, dite_true]
    exact Finset.inf'_le _ hη
  have hc : 1 / 2 ≤ Real.cos (alphaE aux_kernel_cross u) := by
    refine le_trans ?_
      (Real.cos_le_cos_of_nonneg_of_le_pi (alphaE_nonneg _ u) (angle_le_pi _ _) hle)
    rw [cos_angle, hu, hη1, mul_one, div_one]
    exact hin
  refine ⟨hc, ?_⟩
  by_contra h
  have := Real.cos_nonpos_of_pi_div_two_le_of_le (not_lt.1 h)
    (by linarith [alphaE_le_pi aux_kernel_cross u, Real.pi_pos])
  linarith

/-- REFUTATION of `Mnear_mono_L` as stated (no sign hypothesis on `L`): at `d = 2`, the cross
code `{±e₀, ±e₁}` (`α_E ≤ 60°` everywhere), `L = −4 ≤ L' = −2`, the kernel is
`wKernel 2 L α = L²/(4 cos² α)`, so `∫ w_{−4} = 4 ∫ w_{−2} ≥ 4` and `𝔐(E, −4) > 𝔐(E, −2)`.
The statement holds for `0 ≤ L` (`aux_kernel_Mnear_mono_L`). -/
lemma aux_kernel_Mnear_mono_L_counterexample :
    ¬ (∀ (d : ℕ) (Ecode : Finset (E d)) (L L' : ℝ), L ≤ L' →
      Mnear d Ecode L ≤ Mnear d Ecode L') := by
  intro h
  have hmono := h 2 aux_kernel_cross (-4) (-2) (by norm_num)
  set f : sphere (0 : E 2) 1 → ℝ :=
    fun u => wKernel 2 (-2) (alphaE aux_kernel_cross (u : E 2)) with hf
  have hpt : ∀ u : sphere (0 : E 2) 1,
      wKernel 2 (-4) (alphaE aux_kernel_cross (u : E 2)) = 4 * f u ∧ 1 ≤ f u ∧ f u ≤ 4 := by
    intro u
    obtain ⟨hc, hlt⟩ := aux_kernel_cross_alphaE (norm_eq_of_mem_sphere u)
    have h0 := alphaE_nonneg aux_kernel_cross (u : E 2)
    have hcos1 := Real.cos_le_one (alphaE aux_kernel_cross (u : E 2))
    have hcpos : 0 < Real.cos (alphaE aux_kernel_cross (u : E 2)) := by linarith
    simp only [hf, wKernel, aux_kernel_wRad_neg (by norm_num : (-4 : ℝ) < 0) h0 hlt,
      aux_kernel_wRad_neg (by norm_num : (-2 : ℝ) < 0) h0 hlt]
    set c := Real.cos (alphaE aux_kernel_cross (u : E 2))
    have hsq : (-2 / 2 / c) ^ 2 = 1 / c ^ 2 := by field_simp
    rw [hsq]
    refine ⟨by field_simp; norm_num, ?_, ?_⟩
    · rw [le_div_iff₀ (by positivity)]; nlinarith
    · rw [div_le_iff₀ (by positivity)]; nlinarith
  have hfi : Integrable f (omega 2) :=
    Integrable.of_bound (aux_kernel_measurable_wKernel _ _).aestronglyMeasurable 4
      (Filter.Eventually.of_forall fun u => by
        rw [Real.norm_of_nonneg (by linarith [(hpt u).2.1])]; exact (hpt u).2.2)
  have h1 : (omega 2).real univ = 1 := by
    rw [Measure.real, omega_univ (by norm_num), ENNReal.toReal_one]
  have hI : 1 ≤ ∫ u, f u ∂(omega 2) := by
    calc (1 : ℝ) = ∫ _u, (1 : ℝ) ∂(omega 2) := by rw [integral_const, h1, smul_eq_mul, mul_one]
      _ ≤ _ := integral_mono (integrable_const _) hfi fun u => (hpt u).2.1
  have h4 : ∫ u, wKernel 2 (-4) (alphaE aux_kernel_cross (u : E 2)) ∂(omega 2) =
      4 * ∫ u, f u ∂(omega 2) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun u => (hpt u).1)
  unfold Mnear at hmono
  rw [h4] at hmono
  have hK := K_pos 2
  nlinarith

/-- REFUTATION of `integrable_wKernel` as stated (no sign hypothesis on `L`): at `d = 2`, the
one-point code `{e₀}`, `L = −2`, the integrand is `1/cos² ∠(u, e₀)` below `90°`. By the cap formula
`ω(Cap(e₀, x)) = x/π` the band `{90° − 1/n < ∠ ≤ 90° − 1/(2n)}` has measure `1/(2nπ)` and carries
the integrand `> n²`, so the integral would be `≥ n/(2π)` for every `n`. The statement holds for
`0 ≤ L` (`aux_kernel_integrable_wKernel`). -/
lemma aux_kernel_integrable_wKernel_counterexample :
    ¬ (∀ (d : ℕ) (Ecode : Finset (E d)) (L : ℝ),
      Integrable (fun u : sphere (0 : E d) 1 => wKernel d L (alphaE Ecode (u : E d)))
        (omega d)) := by
  intro h
  set e : E 2 := EuclideanSpace.single 0 1 with he
  have he1 : ‖e‖ = 1 := by simp [he]
  have hfi := h 2 {e} (-2)
  set f : sphere (0 : E 2) 1 → ℝ := fun u => wKernel 2 (-2) (alphaE {e} (u : E 2)) with hf
  have hα : ∀ u : E 2, alphaE {e} u = angle u e := fun u => by simp [alphaE]
  have hf0 : ∀ u, 0 ≤ f u := fun u => by simp only [hf, wKernel]; exact sq_nonneg _
  have hcm : ∀ x, capMeasure 2 x = x / π := fun x => by simp [capMeasure]
  have hI0 : 0 ≤ ∫ u, f u ∂(omega 2) := integral_nonneg hf0
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * π * ∫ u, f u ∂(omega 2) + 1)
  have hn1 : (1 : ℝ) < n := by nlinarith [Real.pi_pos]
  have hnpos : (0 : ℝ) < n := by linarith
  have hinv : 1 / (n : ℝ) < 1 := by rw [div_lt_one hnpos]; exact hn1
  have hinv0 : 0 < 1 / (n : ℝ) := by positivity
  set a := π / 2 - 1 / (n : ℝ) with ha
  set b := π / 2 - 1 / (2 * (n : ℝ)) with hb
  have hhalf : 1 / (2 * (n : ℝ)) = 1 / (n : ℝ) / 2 := by field_simp
  have ha0 : 0 ≤ a := by linarith [Real.pi_gt_three]
  have hab : a ≤ b := by rw [ha, hb, hhalf]; linarith
  have hbπ : b ≤ π := by rw [hb, hhalf]; linarith [Real.pi_pos]
  have hbh : b < π / 2 := by rw [hb, hhalf]; linarith
  set S := cap e b \ cap e a with hS
  have hSm : MeasurableSet S :=
    (isClosed_cap e b).measurableSet.diff (isClosed_cap e a).measurableSet
  have hmS : (omega 2).real S = 1 / (2 * n * π) := by
    have hsub : cap e a ⊆ cap e b := fun u hu => le_trans hu hab
    rw [hS, measureReal_sdiff (μ := omega 2) hsub (isClosed_cap e a).measurableSet
        (measure_ne_top _ _),
      omega_cap le_rfl he1 (ha0.trans hab) hbπ, omega_cap le_rfl he1 ha0 (hab.trans hbπ),
      hcm, hcm, ha, hb]
    field_simp
    ring
  have hbound : ∀ u ∈ S, (n : ℝ) ^ 2 ≤ f u := by
    rintro u ⟨hub, hua⟩
    have hθb : angle (u : E 2) e ≤ b := hub
    have hθa : a < angle (u : E 2) e := not_le.1 hua
    have hθ0 : 0 ≤ angle (u : E 2) e := angle_nonneg _ _
    have hθ : angle (u : E 2) e < π / 2 := lt_of_le_of_lt hθb hbh
    have hcos := aux_kernel_cos_pos hθ0 hθ
    have hcle : Real.cos (angle (u : E 2) e) < 1 / n := by
      rw [← Real.sin_pi_div_two_sub]
      calc Real.sin (π / 2 - angle (u : E 2) e) ≤ π / 2 - angle (u : E 2) e :=
            Real.sin_le (by linarith)
        _ < 1 / n := by linarith
    simp only [hf, wKernel, hα, aux_kernel_wRad_neg (by norm_num : (-2 : ℝ) < 0) hθ0 hθ]
    have hsq : (-2 / 2 / Real.cos (angle (u : E 2) e)) ^ 2 =
        1 / Real.cos (angle (u : E 2) e) ^ 2 := by field_simp
    rw [hsq, le_div_iff₀ (by positivity)]
    have h1 : Real.cos (angle (u : E 2) e) * n < 1 := (lt_div_iff₀ hnpos).1 hcle
    have h2 : 0 < Real.cos (angle (u : E 2) e) * n := mul_pos hcos hnpos
    nlinarith
  have hlow : (n : ℝ) ^ 2 * (omega 2).real S ≤ ∫ u, f u ∂(omega 2) :=
    (setIntegral_ge_of_const_le_real hSm (measure_ne_top _ _) hbound hfi.integrableOn).trans
      (setIntegral_le_integral hfi (Filter.Eventually.of_forall hf0))
  have h' : (n : ℝ) ^ 2 * (1 / (2 * n * π)) = n / (2 * π) := by field_simp
  rw [hmS, h', div_le_iff₀ (by positivity)] at hlow
  nlinarith [Real.pi_pos]

end Sausage
