module

public import SausageLean.Small.List

@[expose] public section

/-!
# The list kernel `w_Q`, the layer integral `I(Q)`, the lens, `W_E`

Objects of the paper's appendix conventions and of the layer-cake lemma, on a list of centres
`Q` about `c` (`y = b − c`):

* `wList c Q u` — the paper's `w_Q(u)`: `routeRad^d` on
  `{A_{E_Q} > 0} = {α_{E_Q} < π/2}`, `1` elsewhere;
* `Mcap_eq_integral_wList` — **the identification `𝔐(Q) = Mcap d c Q`** that the list form of
  the argument rests on, as a Lean identity:
  `Mcap d c Q = K_d ∫ w_Q dω + (2 − K_d) θ(E_Q) − 2` (the shape of the paper's formula for `𝔐`);
* `bRad`, `aRad`, `Ubig`, `Usmall`, `Ilist` — `b(v) = arcsin(1/v)`,
  `a_y(v) = arccos min{1, ‖y‖/2v}`, `U^b(v)`, `U^s(v)`, `I(Q)` of the layer-cake lemma;
* `lens d x γ` — `ℓ_d(x, γ)`, the measure of two caps of radius `x` at centre angle `γ`, on a
  canonical pair (its rotation invariance is `lens_eq_of_angle`);
* `Wcode E x = |E| C_d(x) − G_E(x)`.

Layer-cake lemma (i) is `wList_ge_wKernel` (the pointwise half of the comparison
`𝔐(Q) ≥ 𝔐(E_Q, L)`); (ii) and (iii) are `layer_identity` and `Mcap_eq_layer`: the layer-cake
formula in `v = K^{1/d}`.
-/

open MeasureTheory Metric Set InnerProductGeometry
open scoped RealInnerProductSpace Real

noncomputable section

namespace Sausage

/-! ### `w_Q` and the identification `𝔐(Q) = Mcap` -/

/-- **`w_Q(u)`**: `min{W_Q(u), csc α_{E_Q}(u), √2}^d`
where `α_{E_Q}(u) < π/2`, and `1` where `α_{E_Q}(u) ≥ π/2`. The served set `{A_{E_Q} > 0}` is
exactly `{α_{E_Q} < π/2}` (`aux_list_maxCos_nonpos_iff` in `Small/List.lean`), and `routeRad` is
`min(W_Q, csc α, √2)` with the non-binding walls rendered `√2` (`Kernel.lean`). -/
def wList {d : ℕ} (c : E d) (Q : Finset (E d)) (u : E d) : ℝ :=
  if 0 < maxCos (dirs c Q) u then routeRad c Q u ^ d else 1

private lemma aux_layer_integrable_route_pow {d : ℕ} (c : E d) (Q : Finset (E d)) :
    Integrable (fun u : sphere (0 : E d) 1 => routeRad c Q (u : E d) ^ d) (omega d) :=
  Integrable.of_bound ((measurable_routeRad c Q).pow_const d).aestronglyMeasurable
    (Real.sqrt 2 ^ d) (Filter.Eventually.of_forall fun u => by
      rw [Real.norm_of_nonneg (pow_nonneg (routeRad_nonneg c Q u) d)]
      exact pow_le_pow_left₀ (routeRad_nonneg c Q u) (routeRad_le_sqrt_two c Q u) d)

private lemma aux_layer_maxCos_nonpos_iff {d : ℕ} (D : Finset (E d)) (u : E d) :
    maxCos D u ≤ 0 ↔ π / 2 ≤ alphaE D u := by
  unfold maxCos alphaE
  split_ifs with hne
  · rw [Finset.sup'_le_iff, Finset.le_inf'_iff]
    exact forall₂_congr fun η _ => inner_nonpos_iff_pi_div_two_le_angle
  · constructor
    · intro _; linarith [Real.pi_pos]
    · intro _; norm_num

/-- `w_Q` is bounded (`≤ max(√2^d, 1)`) and measurable (the served set is open). -/
theorem integrable_wList {d : ℕ} (c : E d) (Q : Finset (E d)) :
    Integrable (fun u : sphere (0 : E d) 1 => wList c Q (u : E d)) (omega d) := by
  have hmeas : Measurable fun u : sphere (0 : E d) 1 => wList c Q (u : E d) := by
    unfold wList
    exact Measurable.ite (measurableSet_served (dirs c Q))
      ((measurable_routeRad c Q).pow_const d) measurable_const
  refine Integrable.of_bound hmeas.aestronglyMeasurable (max (Real.sqrt 2 ^ d) 1)
    (Filter.Eventually.of_forall fun u => ?_)
  unfold wList
  split_ifs
  · rw [Real.norm_of_nonneg (pow_nonneg (routeRad_nonneg c Q u) d)]
    exact (pow_le_pow_left₀ (routeRad_nonneg c Q u) (routeRad_le_sqrt_two c Q u) d).trans
      (le_max_left _ _)
  · rw [norm_one]; exact le_max_right _ _

/-- **`𝔐(Q) = Mcap d c Q`**: `Mcap d c Q = K_d ∫ w_Q dω + (2 − K_d) θ(E_Q) − 2`. Off the served set
`w_Q = 1` and the set is `{α ≥ π/2}` of measure `θ(E_Q)`; on it `Mcap`'s integrand is
`K w_Q − 2`; `ω{A > 0} = 1 − θ`. -/
theorem Mcap_eq_integral_wList {d : ℕ} (hd : 1 ≤ d) (c : E d) (Q : Finset (E d)) :
    Mcap d c Q = K d * (∫ u, wList c Q (u : E d) ∂(omega d)) + (2 - K d) * thetaCode (dirs c Q)
      - 2 := by
  classical
  set S := {u : sphere (0 : E d) 1 | 0 < maxCos (dirs c Q) (u : E d)} with hSdef
  have hS : MeasurableSet S := measurableSet_served (dirs c Q)
  have hfi : Integrable (fun u : sphere (0 : E d) 1 => wList c Q (u : E d)) (omega d) :=
    integrable_wList c Q
  have hScompl : Sᶜ = {u : sphere (0 : E d) 1 | π / 2 ≤ alphaE (dirs c Q) (u : E d)} := by
    ext u
    simp only [S, mem_compl_iff, mem_ofPred_eq, not_lt]
    exact aux_layer_maxCos_nonpos_iff _ _
  have hθ : (omega d).real Sᶜ = thetaCode (dirs c Q) := by rw [hScompl]; rfl
  have hoff : ∫ u in Sᶜ, wList c Q (u : E d) ∂(omega d) = thetaCode (dirs c Q) := by
    rw [setIntegral_congr_fun hS.compl (g := fun _ => (1 : ℝ)) fun u hu => ?_]
    · rw [setIntegral_const, smul_eq_mul, mul_one, hθ]
    · have hA : ¬ 0 < maxCos (dirs c Q) (u : E d) := hu
      simp only [wList, hA, ite_false]
  have hu1 : (omega d).real univ = 1 := by rw [Measure.real, omega_univ hd, ENNReal.toReal_one]
  have hcompl := measureReal_compl (μ := omega d) hS
  have hon : ∫ u in S, wList c Q (u : E d) ∂(omega d) =
      ∫ u in S, routeRad c Q (u : E d) ^ d ∂(omega d) := by
    refine setIntegral_congr_fun hS fun u hu => ?_
    have hA : 0 < maxCos (dirs c Q) (u : E d) := hu
    simp only [wList, hA, ite_true]
  have hMcap : Mcap d c Q =
      ∫ u in S, (K d * routeRad c Q (u : E d) ^ d - 2) ∂(omega d) := rfl
  rw [hMcap, integral_sub ((aux_layer_integrable_route_pow c Q).integrableOn.const_mul (K d))
    (integrable_const _), integral_const_mul, setIntegral_const, smul_eq_mul,
    ← integral_add_compl hS hfi, hoff, hon]
  have : (omega d).real S = 1 - thetaCode (dirs c Q) := by linarith
  rw [this]
  ring

/-! ### The layer-cake objects -/

/-- `b(v) = arcsin(1/v)`. -/
def bRad (v : ℝ) : ℝ := Real.arcsin (1 / v)

/-- `a_y(v) = arccos min{1, ‖y‖/(2v)}`, for `y = b − c`; also used with a
bare norm `r` (`aRadOf r v`). -/
def aRadOf (r v : ℝ) : ℝ := Real.arccos (min 1 (r / (2 * v)))

def aRad {d : ℕ} (c b : E d) (v : ℝ) : ℝ := aRadOf (dist b c) v

/-- `C_d` is continuous: the primitive of a continuous function, divided by a constant. -/
theorem continuous_capMeasure (d : ℕ) : Continuous (capMeasure d) := by
  unfold capMeasure
  exact (intervalIntegral.continuous_primitive
    (fun a b => (Real.continuous_sin.pow (d - 2)).intervalIntegrable a b) 0).div_const _

/-- `a_r(t) = arccos min{1, r/(2t)}` is continuous away from `t = 0`. -/
theorem continuousOn_aRadOf (r : ℝ) : ContinuousOn (aRadOf r) {t | t ≠ 0} := by
  unfold aRadOf
  refine Real.continuous_arccos.comp_continuousOn (continuousOn_const.inf ?_)
  exact continuousOn_const.div (continuous_const.mul continuous_id).continuousOn
    fun t ht => mul_ne_zero two_ne_zero ht

/-- `U^b(v) = ⋃_{y ∈ Q} cap(ŷ, b(v))`. -/
def Ubig {d : ℕ} (c : E d) (Q : Finset (E d)) (v : ℝ) : Set (sphere (0 : E d) 1) :=
  ⋃ b ∈ Q, cap (dir c b) (bRad v)

/-- `U^s(v) = ⋃_{y ∈ Q} cap(ŷ, a_y(v))`. -/
def Usmall {d : ℕ} (c : E d) (Q : Finset (E d)) (v : ℝ) : Set (sphere (0 : E d) 1) :=
  ⋃ b ∈ Q, cap (dir c b) (aRad c b v)

/-- **`I(Q)`** (layer-cake lemma (ii)):
`∫_1^{√2} d v^{d−1} (ω(U^b(v)) − ω(U^s(v))) dv`. -/
def Ilist (d : ℕ) {d' : ℕ} (c : E d') (Q : Finset (E d')) : ℝ :=
  ∫ v in (1 : ℝ)..Real.sqrt 2,
    (d : ℝ) * v ^ (d - 1) * ((omega d').real (Ubig c Q v) - (omega d').real (Usmall c Q v))

/-- **Layer-cake lemma (i)**: `w_Q(u) ≥ w_L(α_{E_Q}(u))` for every `u` and
every `L ∈ [2, L_Q]` — stated for `0 ≤ L ≤ L_Q` on a list of centres `≠ c`. Proved: the
pointwise content of `Mnear_le_Mcap_of_le`. -/
theorem wList_ge_wKernel {d : ℕ} (c : E d) (Q : Finset (E d)) (hQc : ∀ b ∈ Q, b ≠ c) {L : ℝ}
    (hL0 : 0 ≤ L) (hLQ : ∀ b ∈ Q, L ≤ dist b c) (u : E d) :
    wKernel d L (alphaE (dirs c Q) u) ≤ wList c Q u := by
  classical
  unfold wList
  split_ifs with hA
  · have hx0 := alphaE_nonneg (dirs c Q) u
    have hlt : alphaE (dirs c Q) u < π / 2 :=
      lt_of_not_ge fun h' => absurd ((aux_layer_maxCos_nonpos_iff _ _).2 h') (not_le.2 hA)
    have hcos : 0 < Real.cos (alphaE (dirs c Q) u) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hlt⟩
    have hw0 : 0 ≤ wRad L (alphaE (dirs c Q) u) := by
      have h1 : (1 : ℝ) ≤ cscCap (alphaE (dirs c Q) u) :=
        one_le_cscCap hx0 (by linarith [Real.pi_pos])
      simp only [wRad, hlt, ite_true]
      exact le_min (le_min (by positivity) (Real.sqrt_nonneg _)) (by linarith)
    have hne : Q.Nonempty := by
      by_contra hne
      have : (dirs c Q) = ∅ := by
        rw [Finset.not_nonempty_iff_eq_empty] at hne; simp [hne]
      simp only [maxCos, this, Finset.not_nonempty_empty, dite_false] at hA
      norm_num at hA
    have hwall : min (L / 2 / Real.cos (alphaE (dirs c Q) u)) (Real.sqrt 2) ≤
        wallRad c Q u := by
      simp only [wallRad, hne, dite_true]
      rw [Finset.le_inf'_iff]
      intro b hb
      split_ifs with hcb
      · apply min_le_of_left_le
        have hbc : b ≠ c := hQc b hb
        have hang : alphaE (dirs c Q) u ≤ angle u (b - c) := by
          have hmem : dir c b ∈ dirs c Q := Finset.mem_image_of_mem (dir c) hb
          have hne' : (dirs c Q).Nonempty := ⟨_, hmem⟩
          have : alphaE (dirs c Q) u ≤ angle u (dir c b) := by
            simp only [alphaE, hne', dite_true]
            exact Finset.inf'_le _ hmem
          rwa [dir, angle_smul_right_of_pos u (b - c)
            (inv_pos.2 (norm_pos_iff.2 (sub_ne_zero.2 hbc)))] at this
        have hcc : Real.cos (angle u (b - c)) ≤ Real.cos (alphaE (dirs c Q) u) :=
          Real.cos_le_cos_of_nonneg_of_le_pi hx0 (angle_le_pi _ _) hang
        calc L / 2 / Real.cos (alphaE (dirs c Q) u)
            ≤ L / 2 / Real.cos (angle u (b - c)) :=
              div_le_div_of_nonneg_left (by linarith) hcb hcc
          _ ≤ dist b c / 2 / Real.cos (angle u (b - c)) := by gcongr; exact hLQ b hb
      · exact min_le_right _ _
    have hle : wRad L (alphaE (dirs c Q) u) ≤ routeRad c Q u := by
      simp only [wRad, hlt, ite_true, routeRad]
      exact min_le_min (le_min hwall (min_le_right _ _)) le_rfl
    exact pow_le_pow_left₀ hw0 hle d
  · have hx : π / 2 ≤ alphaE (dirs c Q) u := (aux_layer_maxCos_nonpos_iff _ _).1 (not_lt.1 hA)
    simp only [wKernel, wRad_of_half_pi_le hx, one_pow, le_refl]

/-! ### The layer-cake identity: cap boundaries are null, `a_y(v) ≤ b(v)`, the superlevel sets -/

/-- **Cap boundaries are `ω`-null**: `ω{u : ∠(u, e) = x} = 0` for unit `e` and `x ∈ [0, π]`. For
`x > 0`, `{∠ = x} ⊆ cap(e, x) ∖ cap(e, x′)` for every `0 ≤ x′ < x`, of measure `C_d(x) − C_d(x′)`,
which is small by continuity of `C_d`; at `x = 0` the set is the point `e`, of measure
`C_d(0) = 0`. -/
theorem omega_angle_eq_null {d : ℕ} (hd : 2 ≤ d) {e : E d} (he : ‖e‖ = 1) {x : ℝ} (hx0 : 0 ≤ x)
    (hxπ : x ≤ π) : omega d {u : sphere (0 : E d) 1 | angle (u : E d) e = x} = 0 := by
  set S := {u : sphere (0 : E d) 1 | angle (u : E d) e = x} with hS
  have hreal : (omega d).real S = 0 := by
    rcases hx0.lt_or_eq with hpos | rfl
    · refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) measureReal_nonneg
      obtain ⟨δ, hδ, hδε⟩ := Metric.continuous_iff.1 (continuous_capMeasure d) x ε hε
      set x' := max 0 (x - δ / 2) with hx'
      have hx'0 : 0 ≤ x' := le_max_left _ _
      have hx'lt : x' < x := max_lt hpos (by linarith)
      have hx'ge : x - δ / 2 ≤ x' := le_max_right _ _
      have hsub : S ⊆ cap e x \ cap e x' := by
        intro u hu
        have hu' : angle (u : E d) e = x := hu
        refine ⟨le_of_eq hu', fun h => ?_⟩
        have : angle (u : E d) e ≤ x' := h
        linarith
      calc (omega d).real S ≤ (omega d).real (cap e x \ cap e x') := measureReal_mono hsub
        _ = (omega d).real (cap e x) - (omega d).real (cap e x') :=
            measureReal_sdiff (fun u hu => le_trans hu hx'lt.le) (isClosed_cap _ _).measurableSet
        _ = capMeasure d x - capMeasure d x' := by
            rw [omega_cap hd he hx0 hxπ, omega_cap hd he hx'0 (hx'lt.le.trans hxπ)]
        _ ≤ 0 + ε := by
            have := hδε x' (by rw [Real.dist_eq, abs_sub_lt_iff]; constructor <;> linarith)
            rw [Real.dist_eq, abs_sub_lt_iff] at this
            linarith
    · refine le_antisymm ?_ measureReal_nonneg
      calc (omega d).real S ≤ (omega d).real (cap e 0) := measureReal_mono fun u hu => le_of_eq hu
        _ = 0 := by rw [omega_cap hd he le_rfl Real.pi_pos.le, capMeasure_zero]
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 hreal

/-- `a_r(v) ≤ b(v)` for `r ≥ 2` and `v ∈ [1, √2]`: `arccos min{1, r/2v} ≤ arccos(1/v)
= π/2 − arcsin(1/v) ≤ arcsin(1/v)`, the last because `arcsin(1/v) ≥ π/4` iff `v ≤ √2`. -/
theorem aRadOf_le_bRad {r v : ℝ} (hr : 2 ≤ r) (hv1 : 1 ≤ v) (hv2 : v ≤ Real.sqrt 2) :
    aRadOf r v ≤ bRad v := by
  have hv0 : 0 < v := by linarith
  have hinv0 : 0 ≤ 1 / v := by positivity
  have hinv1 : 1 / v ≤ 1 := (div_le_one hv0).2 hv1
  unfold aRadOf bRad
  have h1 : 1 / v ≤ min 1 (r / (2 * v)) :=
    le_min hinv1 (by rw [div_le_div_iff₀ hv0 (by positivity)]; nlinarith)
  calc Real.arccos (min 1 (r / (2 * v))) ≤ Real.arccos (1 / v) := Real.arccos_le_arccos h1
    _ = π / 2 - Real.arcsin (1 / v) := Real.arccos_eq_pi_div_two_sub_arcsin _
    _ ≤ Real.arcsin (1 / v) := by
        have : π / 4 ≤ Real.arcsin (1 / v) := by
          rw [Real.le_arcsin_iff_sin_le ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
            ⟨by linarith, hinv1⟩, Real.sin_pi_div_four, div_le_div_iff₀ (by norm_num) hv0]
          have hs : Real.sqrt 2 * v ≤ Real.sqrt 2 * Real.sqrt 2 :=
            mul_le_mul_of_nonneg_left hv2 (Real.sqrt_nonneg _)
          rw [Real.mul_self_sqrt (by norm_num)] at hs
          linarith
        linarith

/-- `U^s(v) ⊆ U^b(v)` for a list of norms `≥ 2` and `v ∈ [1, √2]`. -/
theorem Usmall_subset_Ubig {d : ℕ} (c : E d) (Q : Finset (E d)) (hQ : ∀ b ∈ Q, 2 ≤ dist b c)
    {v : ℝ} (hv1 : 1 ≤ v) (hv2 : v ≤ Real.sqrt 2) : Usmall c Q v ⊆ Ubig c Q v :=
  Set.iUnion₂_mono fun b hb u hu => le_trans hu (aRadOf_le_bRad (hQ b hb) hv1 hv2)

theorem measurableSet_Usmall {d : ℕ} (c : E d) (Q : Finset (E d)) (v : ℝ) :
    MeasurableSet (Usmall c Q v) :=
  Finset.measurableSet_biUnion _ fun b _ => (isClosed_cap _ _).measurableSet

private lemma aux_layer_angle_dir {d : ℕ} {c b : E d} (hbc : b ≠ c) (u : E d) :
    angle u (dir c b) = angle u (b - c) := by
  rw [dir, angle_smul_right_of_pos _ _ (inv_pos.2 (norm_pos_iff.2 (sub_ne_zero.2 hbc)))]

/-- `1 ≤ w_Q` for a list of norms `≥ 2` (every wall is at least `1`, `csc ≥ 1`, `√2 ≥ 1`). -/
theorem one_le_wList {d : ℕ} (c : E d) (Q : Finset (E d)) (hQ : ∀ b ∈ Q, 2 ≤ dist b c) (u : E d) :
    1 ≤ wList c Q u := by
  unfold wList
  split_ifs with hA
  · refine one_le_pow₀ (le_min (le_min ?_ (by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num))
      (one_le_cscCap (alphaE_nonneg _ _) (alphaE_le_pi _ _)))
    unfold wallRad
    split_ifs with hne
    · rw [Finset.le_inf'_iff]
      intro b hb
      split_ifs with hcos
      · rw [le_div_iff₀ hcos, one_mul]
        linarith [hQ b hb, Real.cos_le_one (angle u (b - c))]
      · rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    · rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  · exact le_rfl

/-- `w_Q ≤ √2^d`. -/
theorem wList_le_sqrt_two_pow {d : ℕ} (c : E d) (Q : Finset (E d)) (u : E d) :
    wList c Q u ≤ Real.sqrt 2 ^ d := by
  unfold wList
  split_ifs with hA
  · exact pow_le_pow_left₀ (routeRad_nonneg c Q u) (routeRad_le_sqrt_two c Q u) d
  · exact one_le_pow₀ (by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num)

/-- **The superlevel set of `w_Q` at `v^d`**, `1 < v ≤ √2`, on a list of norms `≥ 2`:
`{u : v^d ≤ w_Q(u)} = U^b(v) ∩ {u : the wall of every `y` along `u` is at least `v`}`. The served
set is implied by `U^b(v)` (as `b(v) < π/2`), `csc α ≥ v` is `α ≤ b(v)`, and the cap `√2` never
binds. -/
private lemma aux_layer_superlevel {d : ℕ} (hd : 1 ≤ d) (c : E d) (Q : Finset (E d))
    (hne : Q.Nonempty) (hQ : ∀ b ∈ Q, 2 ≤ dist b c) {v : ℝ} (hv1 : 1 < v) (hv2 : v ≤ Real.sqrt 2) :
    {u : sphere (0 : E d) 1 | v ^ d ≤ wList c Q (u : E d)} =
      Ubig c Q v ∩ {u : sphere (0 : E d) 1 | ∀ b ∈ Q, 0 < Real.cos (angle (u : E d) (b - c)) →
        v ≤ dist b c / 2 / Real.cos (angle (u : E d) (b - c))} := by
  ext u
  have hv0 : 0 < v := by linarith
  have hvd : 1 < v ^ d := one_lt_pow₀ hv1 (by omega)
  have hinv0 : 0 ≤ 1 / v := by positivity
  have hinv1 : 1 / v ≤ 1 := (div_le_one hv0).2 hv1.le
  have hinvlt : 1 / v < 1 := (div_lt_one hv0).2 hv1
  have hdne : (dirs c Q).Nonempty := hne.image _
  set α := alphaE (dirs c Q) (u : E d) with hα
  have hα0 : 0 ≤ α := alphaE_nonneg _ _
  have hαπ : α ≤ π := alphaE_le_pi _ _
  have hαle : α ≤ bRad v ↔ u ∈ Ubig c Q v := by
    constructor
    · intro h
      simp only [hα, alphaE, hdne, dite_true, Finset.inf'_le_iff] at h
      obtain ⟨η, hη, hηle⟩ := h
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hη
      exact Set.mem_iUnion₂.2 ⟨b, hb, hηle⟩
    · intro h
      obtain ⟨b, hb, hble⟩ := Set.mem_iUnion₂.1 h
      simp only [hα, alphaE, hdne, dite_true, Finset.inf'_le_iff]
      exact ⟨dir c b, Finset.mem_image_of_mem _ hb, hble⟩
  have hbRad : bRad v < π / 2 := Real.arcsin_lt_pi_div_two.2 hinvlt
  have hbRad0 : 0 ≤ bRad v := Real.arcsin_nonneg.2 hinv0
  have hserved : 0 < maxCos (dirs c Q) (u : E d) ↔ α < π / 2 := by
    rw [← not_le, ← not_le, aux_layer_maxCos_nonpos_iff]
  simp only [Set.mem_setOf_eq, Set.mem_inter_iff]
  constructor
  · intro h
    unfold wList at h
    split_ifs at h with hA
    · have hroute : v ≤ routeRad c Q u :=
        (pow_le_pow_iff_left₀ hv0.le (routeRad_nonneg c Q u) (by omega)).1 h
      unfold routeRad at hroute
      rw [le_min_iff, le_min_iff] at hroute
      obtain ⟨⟨hwall, -⟩, hcsc⟩ := hroute
      have hαlt : α < π / 2 := hserved.1 hA
      refine ⟨hαle.1 ?_, ?_⟩
      · -- `csc α ≥ v` gives `α ≤ arcsin(1/v)`
        rw [← hα] at hcsc
        unfold cscCap at hcsc
        split_ifs at hcsc with hs
        · have : α = 0 :=
            (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [Real.pi_pos]) (by linarith)).1 hs
          rw [this]; exact hbRad0
        · have hsin : 0 < Real.sin α :=
            lt_of_le_of_ne (Real.sin_nonneg_of_nonneg_of_le_pi hα0 hαπ) (Ne.symm hs)
          have h1 : Real.sin α ≤ 1 / v := (le_one_div hv0 hsin).1 (le_min_iff.1 hcsc).1
          unfold bRad
          exact (Real.le_arcsin_iff_sin_le ⟨by linarith [Real.pi_pos], hαlt.le⟩
            ⟨by linarith, hinv1⟩).2 h1
      · intro b hb hcos
        unfold wallRad at hwall
        rw [dif_pos hne, Finset.le_inf'_iff] at hwall
        have := hwall b hb
        rwa [if_pos hcos] at this
    · exact absurd h (not_le.2 hvd)
  · rintro ⟨hU, hW⟩
    have hαb : α ≤ bRad v := hαle.2 hU
    have hαlt : α < π / 2 := lt_of_le_of_lt hαb hbRad
    have hA : 0 < maxCos (dirs c Q) (u : E d) := hserved.2 hαlt
    unfold wList
    rw [if_pos hA]
    refine pow_le_pow_left₀ hv0.le ?_ d
    unfold routeRad
    refine le_min (le_min ?_ hv2) ?_
    · unfold wallRad
      rw [dif_pos hne, Finset.le_inf'_iff]
      intro b hb
      split_ifs with hcos
      · exact hW b hb hcos
      · exact hv2
    · rw [← hα]
      unfold cscCap
      split_ifs with hs
      · exact hv2
      · refine le_min ?_ hv2
        have hsin : 0 < Real.sin α :=
          lt_of_le_of_ne (Real.sin_nonneg_of_nonneg_of_le_pi hα0 hαπ) (Ne.symm hs)
        rw [le_one_div hv0 hsin]
        have h1 : Real.sin α ≤ Real.sin (bRad v) :=
          Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
            (Real.arcsin_le_pi_div_two _) hαb
        rwa [bRad, Real.sin_arcsin (by linarith) hinv1] at h1

/-- **The measure of the superlevel set**: `ω{v^d ≤ w_Q} = ω(U^b(v)) − ω(U^s(v))` for
`1 < v ≤ √2`. The set `U^b(v) ∩ {wall ≥ v}` contains `U^b(v) ∖ U^s(v)` (a point outside the small
cap of `y` has `cos ∠ < min{1, ‖y‖/2v}`, so its wall exceeds `v`) and differs from it inside
`⋃_y {∠(u, ŷ) = a_y(v)}`, which is null (`omega_angle_eq_null`). -/
private lemma aux_layer_superlevel_measure {d : ℕ} (hd : 2 ≤ d) (c : E d) (Q : Finset (E d))
    (hne : Q.Nonempty) (hQ : ∀ b ∈ Q, 2 ≤ dist b c) {v : ℝ} (hv1 : 1 < v) (hv2 : v ≤ Real.sqrt 2) :
    (omega d).real {u : sphere (0 : E d) 1 | v ^ d ≤ wList c Q (u : E d)} =
      (omega d).real (Ubig c Q v) - (omega d).real (Usmall c Q v) := by
  classical
  have hv0 : 0 < v := by linarith
  rw [aux_layer_superlevel (by omega) c Q hne hQ hv1 hv2,
    ← measureReal_sdiff (Usmall_subset_Ubig c Q hQ hv1.le hv2) (measurableSet_Usmall c Q v),
    measureReal_def, measureReal_def]
  congr 1
  set W := {u : sphere (0 : E d) 1 | ∀ b ∈ Q, 0 < Real.cos (angle (u : E d) (b - c)) →
    v ≤ dist b c / 2 / Real.cos (angle (u : E d) (b - c))} with hW
  set N : Set (sphere (0 : E d) 1) :=
    ⋃ b ∈ Q, {u : sphere (0 : E d) 1 | angle (u : E d) (dir c b) = aRad c b v} with hN
  have hbc : ∀ b ∈ Q, b ≠ c := fun b hb h => by
    have := hQ b hb; rw [h, dist_self] at this; linarith
  have hNnull : omega d N = 0 := by
    exact (measure_biUnion_null_iff Q.countable_toSet).2 fun b hb =>
      omega_angle_eq_null hd (norm_dir (hbc b hb)) (Real.arccos_nonneg _) (Real.arccos_le_pi _)
  apply measure_congr
  rw [ae_eq_set]
  refine ⟨measure_mono_null ?_ hNnull, measure_mono_null ?_ (measure_empty (μ := omega d))⟩
  · rintro u ⟨⟨hU, hWu⟩, hnot⟩
    have hUs : u ∈ Usmall c Q v := by
      by_contra h
      exact hnot ⟨hU, h⟩
    obtain ⟨b, hb, hle⟩ := Set.mem_iUnion₂.1 hUs
    have hle' : angle (u : E d) (dir c b) ≤ Real.arccos (min 1 (dist b c / (2 * v))) := hle
    have hm0 : 0 < min 1 (dist b c / (2 * v)) := lt_min one_pos (by have := hQ b hb; positivity)
    have hm1 : min 1 (dist b c / (2 * v)) ≤ 1 := min_le_left _ _
    have hm1' : -1 ≤ min 1 (dist b c / (2 * v)) := by linarith
    have hm2 : min 1 (dist b c / (2 * v)) ≤ dist b c / (2 * v) := min_le_right _ _
    have hcosge : min 1 (dist b c / (2 * v)) ≤ Real.cos (angle (u : E d) (dir c b)) := by
      have := Real.cos_le_cos_of_nonneg_of_le_pi (angle_nonneg _ _) (Real.arccos_le_pi _) hle'
      rwa [Real.cos_arccos hm1' hm1] at this
    have hcos : 0 < Real.cos (angle (u : E d) (b - c)) := by
      rw [← aux_layer_angle_dir (hbc b hb)]; exact lt_of_lt_of_le hm0 hcosge
    have hwall := hWu b hb hcos
    rw [le_div_iff₀ hcos] at hwall
    have hcosle : Real.cos (angle (u : E d) (dir c b)) ≤ min 1 (dist b c / (2 * v)) := by
      refine le_min (Real.cos_le_one _) ?_
      rw [aux_layer_angle_dir (hbc b hb), le_div_iff₀ (by positivity)]
      linarith
    have heq : Real.cos (angle (u : E d) (dir c b)) = min 1 (dist b c / (2 * v)) :=
      le_antisymm hcosle hcosge
    refine Set.mem_iUnion₂.2 ⟨b, hb, ?_⟩
    change angle (u : E d) (dir c b) = Real.arccos (min 1 (dist b c / (2 * v)))
    rw [← heq, Real.arccos_cos (angle_nonneg _ _) (angle_le_pi _ _)]
  · rintro u ⟨⟨hU, hnotUs⟩, hnot⟩
    exfalso
    apply hnot
    refine ⟨hU, fun b hb hcos => ?_⟩
    have hlt : Real.arccos (min 1 (dist b c / (2 * v))) < angle (u : E d) (dir c b) :=
      not_le.1 fun hle => hnotUs (Set.mem_iUnion₂.2 ⟨b, hb, hle⟩)
    have hm0 : 0 < min 1 (dist b c / (2 * v)) := lt_min one_pos (by have := hQ b hb; positivity)
    have hm1 : min 1 (dist b c / (2 * v)) ≤ 1 := min_le_left _ _
    have hm1' : -1 ≤ min 1 (dist b c / (2 * v)) := by linarith
    have hm2 : min 1 (dist b c / (2 * v)) ≤ dist b c / (2 * v) := min_le_right _ _
    have hcoslt : Real.cos (angle (u : E d) (dir c b)) < min 1 (dist b c / (2 * v)) := by
      have := Real.cos_lt_cos_of_nonneg_of_le_pi (Real.arccos_nonneg _) (angle_le_pi _ _) hlt
      rwa [Real.cos_arccos hm1' hm1] at this
    rw [aux_layer_angle_dir (hbc b hb)] at hcoslt
    rw [le_div_iff₀ hcos]
    have h2 : Real.cos (angle (u : E d) (b - c)) * (2 * v) < dist b c := by
      rw [← lt_div_iff₀ (by positivity)]; exact lt_of_lt_of_le hcoslt hm2
    linarith

/-- **Layer-cake lemma (ii)**: `∫ w_Q dω = 1 + I(Q)` for a list of `k ≥ 1`
vectors of norm `≥ 2`. Proved: the layer-cake formula `∫ w_Q = ∫_0^{√2^d} ω{t ≤ w_Q} dt`
(`Integrable.integral_eq_integral_Ioc_meas_le`), `ω{t ≤ w_Q} = 1` on `(0, 1]`, the substitution
`t = v^d` on `[1, √2]` (`integral_image_eq_integral_abs_deriv_smul`), and
`ω{v^d ≤ w_Q} = ω(U^b(v)) − ω(U^s(v))` for `1 < v < √2` (`aux_layer_superlevel_measure`). -/
theorem layer_identity {d : ℕ} (hd : 3 ≤ d) (c : E d) (Q : Finset (E d)) (hne : Q.Nonempty)
    (hQ : ∀ b ∈ Q, 2 ≤ dist b c) :
    ∫ u, wList c Q (u : E d) ∂(omega d) = 1 + Ilist d c Q := by
  classical
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  have hs2 : (1 : ℝ) ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  set M : ℝ := Real.sqrt 2 ^ d with hM
  have hM1 : 1 ≤ M := one_le_pow₀ hs2
  have hf1 : ∀ u : sphere (0 : E d) 1, 1 ≤ wList c Q (u : E d) := fun u => one_le_wList c Q hQ u
  have hlc := (integrable_wList c Q).integral_eq_integral_Ioc_meas_le
    (Filter.Eventually.of_forall fun u => zero_le_one.trans (hf1 u))
    (Filter.Eventually.of_forall fun u => wList_le_sqrt_two_pow c Q (u : E d))
  set g : ℝ → ℝ := fun t => (omega d).real {u : sphere (0 : E d) 1 | t ≤ wList c Q (u : E d)}
    with hg
  have hganti : Antitone g := fun t t' htt' => measureReal_mono fun u hu => htt'.trans hu
  have hgint : ∀ a b : ℝ, IntegrableOn g (Icc a b) := fun a b =>
    (hganti.antitoneOn _).integrableOn_isCompact isCompact_Icc
  have h01 : ∫ t in Ioc (0 : ℝ) 1, g t = 1 := by
    rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ => (1 : ℝ)) fun t ht => ?_]
    · rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def, Real.volume_Ioc]
      norm_num
    · simp only [hg]
      have : {u : sphere (0 : E d) 1 | t ≤ wList c Q (u : E d)} = univ :=
        eq_univ_of_forall fun u => ht.2.trans (hf1 u)
      rw [this, measureReal_def, omega_univ hd1, ENNReal.toReal_one]
  have h1M : ∫ t in Ioc (1 : ℝ) M, g t = Ilist d c Q := by
    have himg : (fun v : ℝ => v ^ d) '' Icc 1 (Real.sqrt 2) = Icc 1 M := by
      apply Set.Subset.antisymm
      · rintro _ ⟨v, hv, rfl⟩
        exact ⟨one_le_pow₀ hv.1, pow_le_pow_left₀ (by linarith [hv.1]) hv.2 d⟩
      · have := intermediate_value_Icc hs2 (continuous_pow d).continuousOn
        simpa [one_pow] using this
    have hinj : Set.InjOn (fun v : ℝ => v ^ d) (Icc 1 (Real.sqrt 2)) := by
      intro v hv w hw hvw
      exact (pow_left_inj₀ (by linarith [hv.1]) (by linarith [hw.1]) (by omega)).1 hvw
    have hcv := integral_image_eq_integral_abs_deriv_smul (s := Icc 1 (Real.sqrt 2))
      (f := fun v : ℝ => v ^ d) (f' := fun v => (d : ℝ) * v ^ (d - 1)) measurableSet_Icc
      (fun v _ => (hasDerivAt_pow d v).hasDerivWithinAt) hinj g
    rw [himg] at hcv
    rw [← integral_Icc_eq_integral_Ioc, hcv, integral_Icc_eq_integral_Ioo]
    unfold Ilist
    rw [intervalIntegral.integral_of_le hs2, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun v hv => ?_
    simp only [smul_eq_mul, hg]
    rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith [hv.1]) _)),
      aux_layer_superlevel_measure hd2 c Q hne hQ hv.1 hv.2.le]
  rw [hlc, ← Set.Ioc_union_Ioc_eq_Ioc zero_le_one hM1,
    setIntegral_union (Set.Ioc_disjoint_Ioc.2 (by rw [min_eq_left hM1, max_eq_right zero_le_one]))
      measurableSet_Ioc ((hgint 0 1).mono_set Ioc_subset_Icc_self)
      ((hgint 1 M).mono_set Ioc_subset_Icc_self)]
  exact congrArg₂ (· + ·) h01 h1M

/-- **Layer-cake lemma (iii)**: `𝔐(Q) = K_d (I(Q) − (T_d − 1)(1 − θ))`.
From (ii) and `Mcap_eq_integral_wList` with `(2 − K_d)/K_d = T_d − 1`. -/
theorem Mcap_eq_layer {d : ℕ} (hd : 3 ≤ d) (c : E d) (Q : Finset (E d)) (hne : Q.Nonempty)
    (hQ : ∀ b ∈ Q, 2 ≤ dist b c) :
    Mcap d c Q = K d * (Ilist d c Q - (T d - 1) * (1 - thetaCode (dirs c Q))) := by
  rw [Mcap_eq_integral_wList (by omega) c Q, layer_identity hd c Q hne hQ]
  have hK := K_pos d
  have hT : K d * T d = 2 := by unfold T; field_simp
  linear_combination (1 - thetaCode (dirs c Q)) * hT

/-! ### The lens and `W_E` -/

/-- A canonical pair of unit vectors at angle `γ`: `e₀` and `cos γ e₀ + sin γ e₁` (junk `(0, 0)`
for `d < 2`). -/
def lensPair (d : ℕ) (γ : ℝ) : E d × E d :=
  if h : 2 ≤ d then
    (EuclideanSpace.single (⟨0, by omega⟩ : Fin d) (1 : ℝ),
      Real.cos γ • EuclideanSpace.single (⟨0, by omega⟩ : Fin d) (1 : ℝ) +
        Real.sin γ • EuclideanSpace.single (⟨1, by omega⟩ : Fin d) (1 : ℝ))
  else (0, 0)

/-- **`ℓ_d(x, γ)`**: the `ω`-measure of two caps of radius `x` whose
centres are at angle `γ`, computed on the canonical pair. -/
def lens (d : ℕ) (x γ : ℝ) : ℝ :=
  (omega d).real (cap (lensPair d γ).1 x ∩ cap (lensPair d γ).2 x)

/-! ### The lens: rotation invariance, the symmetric pair, monotonicity -/

section Lens

/-- The standard orthonormal basis of `E d`. -/
private abbrev stdB (d : ℕ) : OrthonormalBasis (Fin d) ℝ (E d) := EuclideanSpace.basisFun (Fin d) ℝ

private def e0 {d : ℕ} (hd : 2 ≤ d) : E d := stdB d ⟨0, by omega⟩
private def e1 {d : ℕ} (hd : 2 ≤ d) : E d := stdB d ⟨1, by omega⟩

private lemma inner_std {d : ℕ} (i j : Fin d) : ⟪stdB d i, stdB d j⟫ = if i = j then 1 else 0 :=
  orthonormal_iff_ite.1 (stdB d).orthonormal i j

private lemma norm_std {d : ℕ} (i : Fin d) : ‖stdB d i‖ = 1 := (stdB d).orthonormal.1 i

private lemma e0_norm {d : ℕ} (hd : 2 ≤ d) : ‖e0 hd‖ = 1 := norm_std _
private lemma e1_norm {d : ℕ} (hd : 2 ≤ d) : ‖e1 hd‖ = 1 := norm_std _
private lemma inner_e0_e1 {d : ℕ} (hd : 2 ≤ d) : ⟪e0 hd, e1 hd⟫ = 0 := by
  rw [e0, e1, inner_std]; simp [Fin.ext_iff]
private lemma inner_e1_e0 {d : ℕ} (hd : 2 ≤ d) : ⟪e1 hd, e0 hd⟫ = 0 := by
  rw [real_inner_comm]; exact inner_e0_e1 hd
private lemma inner_e0_e0 {d : ℕ} (hd : 2 ≤ d) : ⟪e0 hd, e0 hd⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, e0_norm]; norm_num
private lemma inner_e1_e1 {d : ℕ} (hd : 2 ≤ d) : ⟪e1 hd, e1 hd⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, e1_norm]; norm_num

private lemma lensPair_fst {d : ℕ} (hd : 2 ≤ d) (γ : ℝ) : (lensPair d γ).1 = e0 hd := by
  simp only [lensPair, dif_pos hd, e0, stdB, EuclideanSpace.basisFun_apply]

private lemma lensPair_snd {d : ℕ} (hd : 2 ≤ d) (γ : ℝ) :
    (lensPair d γ).2 = Real.cos γ • e0 hd + Real.sin γ • e1 hd := by
  simp only [lensPair, dif_pos hd, e0, e1, stdB, EuclideanSpace.basisFun_apply]

private lemma measurableSet_cap' {d : ℕ} (e : E d) (x : ℝ) : MeasurableSet (cap e x) :=
  (isClosed_cap e x).measurableSet

/-- `angle u e ≤ x ⟺ cos x ≤ ⟪u, e⟫` for unit `u, e` and `x ∈ [0, π]`. -/
private lemma angle_le_iff_inner {d : ℕ} {u e : E d} (hu : ‖u‖ = 1) (he : ‖e‖ = 1) {x : ℝ}
    (hx0 : 0 ≤ x) (hx : x ≤ π) : angle u e ≤ x ↔ Real.cos x ≤ ⟪u, e⟫ := by
  have hc : ⟪u, e⟫ = Real.cos (angle u e) := by rw [cos_angle, hu, he, one_mul, div_one]
  constructor
  · intro h
    rw [hc]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (angle_nonneg _ _) hx h
  · intro h
    have := Real.arccos_le_arccos h
    rwa [Real.arccos_cos hx0 hx, hc, Real.arccos_cos (angle_nonneg _ _) (angle_le_pi _ _)] at this

/-- Transport along a linear isometry: `ω(cap(fη, x) ∩ cap(fη′, x)) = ω(cap(η, x) ∩ cap(η′, x))`. -/
private lemma omega_lens_map {d : ℕ} (f : E d ≃ₗᵢ[ℝ] E d) (η η' : E d) (x : ℝ) :
    (omega d).real (cap (f η) x ∩ cap (f η') x) = (omega d).real (cap η x ∩ cap η' x) := by
  set F : sphere (0 : E d) 1 → sphere (0 : E d) 1 := fun u => ⟨f u, by simp⟩ with hF
  have hFm : Measurable F :=
    ((f.continuous.comp continuous_subtype_val).subtype_mk _).measurable
  have hS : MeasurableSet (cap (f η) x ∩ cap (f η') x) :=
    (measurableSet_cap' _ _).inter (measurableSet_cap' _ _)
  have hpre : F ⁻¹' (cap (f η) x ∩ cap (f η') x) = cap η x ∩ cap η' x := by
    ext u
    simp only [Set.mem_preimage, Set.mem_inter_iff, cap, mem_ofPred_eq, F]
    rw [show f (u : E d) = f.toLinearIsometry (u : E d) from rfl,
      show f η = f.toLinearIsometry η from rfl, show f η' = f.toLinearIsometry η' from rfl,
      f.toLinearIsometry.angle_map, f.toLinearIsometry.angle_map]
  have h := Measure.map_apply (μ := omega d) hFm hS
  rw [omega_map_linearIsometryEquiv f, hpre] at h
  rw [measureReal_def, measureReal_def, h]

/-- An isometry carrying `e₀, e₁` to a given orthonormal pair (`a, b`): extend the pair to an
orthonormal basis and compose the two coordinate maps. -/
private lemma exists_isometry_of_orthonormal_pair {d : ℕ} (hd : 2 ≤ d) {a b : E d} (ha : ‖a‖ = 1)
    (hb : ‖b‖ = 1) (hab : ⟪a, b⟫ = 0) :
    ∃ f : E d ≃ₗᵢ[ℝ] E d, f (e0 hd) = a ∧ f (e1 hd) = b := by
  classical
  set i0 : Fin d := ⟨0, by omega⟩ with hi0
  set i1 : Fin d := ⟨1, by omega⟩ with hi1
  have hi : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  set v : Fin d → E d := fun i => if i = i0 then a else if i = i1 then b else 0 with hv
  have hon : Orthonormal ℝ (({i0, i1} : Set (Fin d)).domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi'⟩ ⟨j, hj'⟩
    simp only [Set.domRestrict_apply, Subtype.mk.injEq]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi' hj'
    rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl <;>
      simp [v, hi, hi.symm, real_inner_self_eq_norm_sq, ha, hb, hab, real_inner_comm]
  obtain ⟨B, hB⟩ := hon.exists_orthonormalBasis_extension_of_card_eq
    (by rw [finrank_euclideanSpace_fin, Fintype.card_fin])
  refine ⟨(stdB d).repr.trans B.repr.symm, ?_, ?_⟩
  · rw [e0, LinearIsometryEquiv.trans_apply, OrthonormalBasis.repr_self,
      OrthonormalBasis.repr_symm_single, hB i0 (by simp)]
    simp [v]
  · rw [e1, LinearIsometryEquiv.trans_apply, OrthonormalBasis.repr_self,
      OrthonormalBasis.repr_symm_single, hB i1 (by simp)]
    simp [v, hi.symm]

/-- A unit vector orthogonal to a given unit vector (`d ≥ 2`). -/
private lemma exists_unit_orthogonal {d : ℕ} (hd : 2 ≤ d) {η : E d} (hη : ‖η‖ = 1) :
    ∃ w : E d, ‖w‖ = 1 ∧ ⟪η, w⟫ = 0 := by
  classical
  set i0 : Fin d := ⟨0, by omega⟩ with hi0
  set i1 : Fin d := ⟨1, by omega⟩ with hi1
  have hi : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  set v : Fin d → E d := fun i => if i = i0 then η else 0 with hv
  have hon : Orthonormal ℝ (({i0} : Set (Fin d)).domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi'⟩ ⟨j, hj'⟩
    simp only [Set.domRestrict_apply, Subtype.mk.injEq]
    simp only [Set.mem_singleton_iff] at hi' hj'
    subst hi' hj'
    simp [v, real_inner_self_eq_norm_sq, hη]
  obtain ⟨B, hB⟩ := hon.exists_orthonormalBasis_extension_of_card_eq
    (by rw [finrank_euclideanSpace_fin, Fintype.card_fin])
  refine ⟨B i1, B.orthonormal.1 i1, ?_⟩
  rw [← show B i0 = η by rw [hB i0 (by simp)]; simp [v]]
  have := orthonormal_iff_ite.1 B.orthonormal i0 i1
  rwa [if_neg hi] at this

/-- Any unit pair at angle `γ` is the image of the canonical pair `lensPair d γ` under a linear
isometry: `e₀ ↦ η`, `e₁ ↦ w` with `w = (η′ − cos γ η)/sin γ` when `sin γ ≠ 0`, and any unit
`w ⊥ η` when `η′ = ±η`. -/
private lemma exists_isometry_lensPair {d : ℕ} (hd : 2 ≤ d) {η η' : E d} (hη : ‖η‖ = 1)
    (hη' : ‖η'‖ = 1) :
    ∃ f : E d ≃ₗᵢ[ℝ] E d,
      f (lensPair d (angle η η')).1 = η ∧ f (lensPair d (angle η η')).2 = η' := by
  set γ := angle η η' with hγ
  have hcos : ⟪η, η'⟫ = Real.cos γ := by rw [hγ, cos_angle, hη, hη', one_mul, div_one]
  have hγ0 : 0 ≤ γ := angle_nonneg η η'
  have hγπ : γ ≤ π := angle_le_pi η η'
  by_cases hs : Real.sin γ = 0
  · have hη'eq : η' = Real.cos γ • η := by
      rcases hγπ.lt_or_eq with hlt | hpi
      · have h0 : γ = 0 :=
          (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [Real.pi_pos]) hlt).1 hs
        obtain ⟨-, r, hr, hr'⟩ := angle_eq_zero_iff.1 h0
        have h1 : r = 1 := by
          have h := congrArg norm hr'
          rw [norm_smul, hη, hη', Real.norm_eq_abs, abs_of_pos hr, mul_one] at h
          linarith
        rw [h0, Real.cos_zero, one_smul, hr', h1, one_smul]
      · obtain ⟨-, r, hr, hr'⟩ := angle_eq_pi_iff.1 hpi
        have h1 : r = -1 := by
          have h := congrArg norm hr'
          rw [norm_smul, hη, hη', Real.norm_eq_abs, abs_of_neg hr, mul_one] at h
          linarith
        rw [hpi, Real.cos_pi, hr', h1]
    obtain ⟨w, hw, hηw⟩ := exists_unit_orthogonal hd hη
    obtain ⟨f, hf0, hf1⟩ := exists_isometry_of_orthonormal_pair hd hη hw hηw
    refine ⟨f, ?_, ?_⟩
    · rw [lensPair_fst hd, hf0]
    · rw [lensPair_snd hd, map_add, map_smul, map_smul, hf0, hf1, hs, zero_smul, add_zero,
        hη'eq]
  · set w : E d := (Real.sin γ)⁻¹ • (η' - Real.cos γ • η) with hw
    have hn : ‖η' - Real.cos γ • η‖ ^ 2 = Real.sin γ ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, inner_smul_right, real_inner_comm, hcos, hη',
        Real.norm_eq_abs, mul_pow, sq_abs, hη]
      nlinarith [Real.sin_sq_add_cos_sq γ]
    have hn' : ‖η' - Real.cos γ • η‖ = |Real.sin γ| := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), sq_abs, hn]
    have hw1 : ‖w‖ = 1 := by
      rw [hw, norm_smul, hn', Real.norm_eq_abs, abs_inv, inv_mul_cancel₀ (abs_ne_zero.2 hs)]
    have hηw : ⟪η, w⟫ = 0 := by
      rw [hw, inner_smul_right, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
        hη, hcos]
      ring
    obtain ⟨f, hf0, hf1⟩ := exists_isometry_of_orthonormal_pair hd hη hw1 hηw
    refine ⟨f, ?_, ?_⟩
    · rw [lensPair_fst hd, hf0]
    · rw [lensPair_snd hd, map_add, map_smul, map_smul, hf0, hf1, hw, smul_smul,
        mul_inv_cancel₀ hs, one_smul]
      abel

/-- The lens depends only on the angle: for any unit `η, η′`,
`ω(cap(η, x) ∩ cap(η′, x)) = ℓ_d(x, ∠(η, η′))`. Proved by transporting the canonical pair along
a linear isometry (`omega_map_linearIsometryEquiv`). -/
theorem lens_eq_of_angle {d : ℕ} (hd : 2 ≤ d) {η η' : E d} (hη : ‖η‖ = 1) (hη' : ‖η'‖ = 1)
    (x : ℝ) : (omega d).real (cap η x ∩ cap η' x) = lens d x (angle η η') := by
  obtain ⟨f, hf0, hf1⟩ := exists_isometry_lensPair hd hη hη'
  have h := omega_lens_map f (lensPair d (angle η η')).1 (lensPair d (angle η η')).2 x
  rw [hf0, hf1] at h
  rw [lens, h]

/-- The symmetric pair at half-angle `s`: `p_s = cos s e₀ + sin s e₁`, `p′_s = cos s e₀ − sin s e₁`. -/
private def symP {d : ℕ} (hd : 2 ≤ d) (s : ℝ) : E d := Real.cos s • e0 hd + Real.sin s • e1 hd
private def symP' {d : ℕ} (hd : 2 ≤ d) (s : ℝ) : E d := Real.cos s • e0 hd - Real.sin s • e1 hd

private lemma symP_norm {d : ℕ} (hd : 2 ≤ d) (s : ℝ) : ‖symP hd s‖ = 1 := by
  have h : ‖symP hd s‖ ^ 2 = 1 := by
    rw [symP, ← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, inner_e0_e0 hd,
      inner_e1_e1 hd, inner_e0_e1 hd, inner_e1_e0 hd, RCLike.conj_to_real]
    nlinarith [Real.sin_sq_add_cos_sq s]
  nlinarith [norm_nonneg (symP hd s)]

private lemma symP'_norm {d : ℕ} (hd : 2 ≤ d) (s : ℝ) : ‖symP' hd s‖ = 1 := by
  have h : ‖symP' hd s‖ ^ 2 = 1 := by
    rw [symP', ← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, inner_e0_e0 hd,
      inner_e1_e1 hd, inner_e0_e1 hd, inner_e1_e0 hd, RCLike.conj_to_real]
    nlinarith [Real.sin_sq_add_cos_sq s]
  nlinarith [norm_nonneg (symP' hd s)]

private lemma inner_symP {d : ℕ} (hd : 2 ≤ d) (s : ℝ) :
    ⟪symP hd s, symP' hd s⟫ = Real.cos (2 * s) := by
  rw [symP, symP', Real.cos_two_mul]
  simp only [inner_add_left, inner_sub_right, inner_smul_left, inner_smul_right, inner_e0_e0 hd,
    inner_e1_e1 hd, inner_e0_e1 hd, inner_e1_e0 hd, RCLike.conj_to_real]
  nlinarith [Real.sin_sq_add_cos_sq s]

/-- The lens at angle `2s` is the measure of the symmetric pair's cap intersection. -/
private lemma lens_symP {d : ℕ} (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ π / 2) (x : ℝ) :
    (omega d).real (cap (symP hd s) x ∩ cap (symP' hd s) x) = lens d x (2 * s) := by
  rw [lens_eq_of_angle hd (symP_norm hd s) (symP'_norm hd s) x]
  congr 1
  unfold angle
  rw [inner_symP, symP_norm, symP'_norm, mul_one, div_one,
    Real.arccos_cos (by linarith) (by linarith)]

/-- The coordinates of `⟪u, p_s⟫`, `⟪u, p′_s⟫`. -/
private lemma inner_symP_eq {d : ℕ} (hd : 2 ≤ d) (s : ℝ) (u : E d) :
    ⟪u, symP hd s⟫ = Real.cos s * ⟪u, e0 hd⟫ + Real.sin s * ⟪u, e1 hd⟫ ∧
      ⟪u, symP' hd s⟫ = Real.cos s * ⟪u, e0 hd⟫ - Real.sin s * ⟪u, e1 hd⟫ := by
  constructor
  · rw [symP, inner_add_right, inner_smul_right, inner_smul_right]
  · rw [symP', inner_sub_right, inner_smul_right, inner_smul_right]

/-- Membership in the symmetric lens, in coordinates: `cos s a − sin s |c| ≥ cos x`. -/
private lemma mem_symLens_iff {d : ℕ} (hd : 2 ≤ d) {s x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ π)
    (u : sphere (0 : E d) 1) :
    u ∈ cap (symP hd s) x ∩ cap (symP' hd s) x ↔
      Real.cos x ≤ Real.cos s * ⟪(u : E d), e0 hd⟫ + Real.sin s * ⟪(u : E d), e1 hd⟫ ∧
      Real.cos x ≤ Real.cos s * ⟪(u : E d), e0 hd⟫ - Real.sin s * ⟪(u : E d), e1 hd⟫ := by
  have hu : ‖(u : E d)‖ = 1 := norm_eq_of_mem_sphere u
  obtain ⟨h1, h2⟩ := inner_symP_eq hd s (u : E d)
  simp only [Set.mem_inter_iff, cap, mem_ofPred_eq]
  rw [angle_le_iff_inner hu (symP_norm hd s) hx0 hx, angle_le_iff_inner hu (symP'_norm hd s) hx0 hx,
    h1, h2]

/-- **The lens, monotonicity**: for `0 ≤ x ≤ π/2`,
`γ ↦ ℓ_d(x, γ)` is non-increasing on `[0, π]`. Proved: with the symmetric pair at half-angle
`s = γ/2`, the lens is `{cos s a − sin s |c| ≥ cos x}` in the coordinates `a = ⟪u, e₀⟫`,
`c = ⟪u, e₁⟫`; off the null great subsphere `{c = 0}` the lens at `s′ ≥ s` is contained in the
lens at `s` (`a ≥ 0` is forced there, and `cos` decreases, `sin` increases on `[0, π/2]`). -/
theorem lens_antitone {d : ℕ} (hd : 2 ≤ d) {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ π / 2) :
    AntitoneOn (lens d x) (Icc 0 π) := by
  intro γ hγ γ' hγ' hle
  have hxπ : x ≤ π := by linarith [Real.pi_pos]
  have e := lens_symP hd (s := γ / 2) (by linarith [hγ.1]) (by linarith [hγ.2]) x
  have e' := lens_symP hd (s := γ' / 2) (by linarith [hγ'.1]) (by linarith [hγ'.2]) x
  rw [show 2 * (γ / 2) = γ by ring] at e
  rw [show 2 * (γ' / 2) = γ' by ring] at e'
  rw [← e, ← e']
  set s := γ / 2 with hs
  set s' := γ' / 2 with hs'
  have hs0 : 0 ≤ s := by linarith [hγ.1]
  have hss' : s ≤ s' := by linarith
  have hs'π : s' ≤ π / 2 := by linarith [hγ'.2]
  set N : Set (sphere (0 : E d) 1) := {u | ⟪(u : E d), e1 hd⟫ = 0} with hN
  have hNnull : (omega d) N = 0 :=
    omega_hyperplane_null (norm_ne_zero_iff.1 (by rw [e1_norm hd]; norm_num))
  have hsub : (cap (symP hd s') x ∩ cap (symP' hd s') x) \ N ⊆
      cap (symP hd s) x ∩ cap (symP' hd s) x := by
    intro u ⟨hu, huN⟩
    have hc : ⟪(u : E d), e1 hd⟫ ≠ 0 := huN
    rw [mem_symLens_iff hd hx0 hxπ] at hu ⊢
    set a := ⟪(u : E d), e0 hd⟫
    set c := ⟪(u : E d), e1 hd⟫
    have hcx : 0 ≤ Real.cos x := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hx⟩
    have hcs' : 0 ≤ Real.cos s' := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hs'π⟩
    have hsins' : 0 ≤ Real.sin s' := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have hsins : 0 ≤ Real.sin s := Real.sin_nonneg_of_nonneg_of_le_pi hs0 (by linarith)
    have hcos_le : Real.cos s' ≤ Real.cos s :=
      Real.cos_le_cos_of_nonneg_of_le_pi hs0 (by linarith) hss'
    have hsin_le : Real.sin s ≤ Real.sin s' :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hs'π hss'
    -- `a ≥ 0`: otherwise both inequalities at `s′` force `sin s′ |c| ≤ 0`, so `c = 0`
    have ha : 0 ≤ a := by
      by_contra hneg
      push Not at hneg
      have h1 : Real.sin s' * c ≤ 0 := by nlinarith [hu.2]
      have h2 : 0 ≤ Real.sin s' * c := by nlinarith [hu.1]
      have h3 : Real.sin s' * c = 0 := le_antisymm h1 h2
      rcases mul_eq_zero.1 h3 with h | h
      · have : s' = 0 := by
          rcases (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [Real.pi_pos])
            (by linarith [Real.pi_pos]) : Real.sin s' = 0 ↔ s' = 0) with ⟨h', -⟩
          exact h' h
        have hs0' : s = 0 := by linarith
        rw [this, Real.cos_zero, Real.sin_zero] at hu
        nlinarith [hu.1]
      · exact hc h
    have hmin : Real.cos x ≤ Real.cos s' * a - Real.sin s' * |c| := by
      rcases abs_cases c with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith [hu.1, hu.2]
    have h1 : Real.cos s' * a ≤ Real.cos s * a := mul_le_mul_of_nonneg_right hcos_le ha
    have h2 : Real.sin s * |c| ≤ Real.sin s' * |c| :=
      mul_le_mul_of_nonneg_right hsin_le (abs_nonneg c)
    have h3 : Real.sin s * (-|c|) ≤ Real.sin s * c := mul_le_mul_of_nonneg_left (neg_abs_le c) hsins
    have h4 : Real.sin s * c ≤ Real.sin s * |c| := mul_le_mul_of_nonneg_left (le_abs_self c) hsins
    constructor <;> linarith
  calc (omega d).real (cap (symP hd s') x ∩ cap (symP' hd s') x)
      ≤ (omega d).real ((cap (symP hd s') x ∩ cap (symP' hd s') x) \ N ∪ N) :=
        measureReal_mono (Set.subset_diff_union _ _)
    _ ≤ (omega d).real ((cap (symP hd s') x ∩ cap (symP' hd s') x) \ N) + (omega d).real N :=
        measureReal_union_le _ _
    _ ≤ (omega d).real (cap (symP hd s) x ∩ cap (symP' hd s) x) + 0 :=
        add_le_add (measureReal_mono hsub)
          (le_of_eq (by rw [measureReal_def, hNnull, ENNReal.toReal_zero]))
    _ = _ := add_zero _

/-- **The lens, vanishing**: `ℓ_d(x, γ) = 0` for `γ ≥ 2x`.
proved: at `s = γ/2 ≥ x`, `cos s a − sin s |c| ≥ cos x ≥ cos s` forces `a = 1` (so `u = e₀`,
`ω`-null) or `sin s · c = 0` (the null great subsphere `{c = 0}`, or `s = x = 0` and `u = e₀`). -/
theorem lens_eq_zero_of_two_mul_le {d : ℕ} (hd : 2 ≤ d) {x γ : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ π / 2)
    (hγ : 2 * x ≤ γ) (hγπ : γ ≤ π) : lens d x γ = 0 := by
  have hxπ : x ≤ π := by linarith [Real.pi_pos]
  have e := lens_symP hd (s := γ / 2) (by linarith) (by linarith) x
  rw [show 2 * (γ / 2) = γ by ring] at e
  rw [← e]
  set s := γ / 2 with hs
  have hxs : x ≤ s := by linarith
  have hsπ : s ≤ π / 2 := by linarith
  set N : Set (sphere (0 : E d) 1) := {u | ⟪(u : E d), e1 hd⟫ = 0} with hN
  have hNnull : (omega d) N = 0 :=
    omega_hyperplane_null (norm_ne_zero_iff.1 (by rw [e1_norm hd]; norm_num))
  have hpt : (omega d) (cap (e0 hd) 0) = 0 := by
    have := omega_cap hd (e0_norm hd) (le_refl (0 : ℝ)) Real.pi_pos.le
    rw [measureReal_def] at this
    rw [capMeasure, intervalIntegral.integral_same, zero_div] at this
    exact (ENNReal.toReal_eq_zero_iff _).1 this |>.resolve_right (measure_ne_top _ _)
  have hsub : cap (symP hd s) x ∩ cap (symP' hd s) x ⊆ cap (e0 hd) 0 ∪ N := by
    intro u hu
    have hu1 : ‖(u : E d)‖ = 1 := norm_eq_of_mem_sphere u
    rw [mem_symLens_iff hd hx0 hxπ] at hu
    set a := ⟪(u : E d), e0 hd⟫ with ha
    set c := ⟪(u : E d), e1 hd⟫ with hc
    have ha1 : a ≤ 1 := by
      have := abs_real_inner_le_norm (u : E d) (e0 hd)
      rw [hu1, e0_norm hd, one_mul] at this
      exact (le_abs_self a).trans this
    have hcs : 0 ≤ Real.cos s := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hsπ⟩
    have hsins : 0 ≤ Real.sin s := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have hcos_le : Real.cos s ≤ Real.cos x :=
      Real.cos_le_cos_of_nonneg_of_le_pi hx0 (by linarith) hxs
    -- `cos s · a ≥ cos x ≥ cos s` and `cos s · a ≤ cos s`: equality, and `sin s · c = 0`
    have h1 : Real.sin s * c ≤ 0 := by nlinarith [hu.2, mul_le_mul_of_nonneg_left ha1 hcs]
    have h2 : 0 ≤ Real.sin s * c := by nlinarith [hu.1, mul_le_mul_of_nonneg_left ha1 hcs]
    have h3 : Real.sin s * c = 0 := le_antisymm h1 h2
    rcases mul_eq_zero.1 h3 with h | h
    · -- `sin s = 0`, so `s = 0 = x`, and `a ≥ cos x = 1`: `u = e₀`
      have hs0 : s = 0 :=
        (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [Real.pi_pos])
          (by linarith [Real.pi_pos])).1 h
      have hx0' : x = 0 := by linarith
      rw [hs0, hx0', Real.cos_zero, Real.sin_zero] at hu
      have hae : a = 1 := by linarith [hu.1]
      left
      show angle (u : E d) (e0 hd) ≤ 0
      have hsq : ‖(u : E d) - e0 hd‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, hu1, e0_norm hd, ← ha, hae]; norm_num
      have hue : (u : E d) = e0 hd :=
        sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hsq))
      rw [hue, angle_self (norm_ne_zero_iff.1 (by rw [e0_norm hd]; norm_num))]
    · right
      exact h
  rw [measureReal_def]
  rw [measure_mono_null hsub (measure_union_null hpt hNnull), ENNReal.toReal_zero]

end Lens

/-- The lens is monotone in the cap radius (cap inclusion). -/
theorem lens_mono_rad (d : ℕ) {x x' : ℝ} (hx : x ≤ x') (γ : ℝ) : lens d x γ ≤ lens d x' γ :=
  measureReal_mono (Set.inter_subset_inter (fun _ hu => le_trans hu hx) (fun _ hu => le_trans hu hx))

/-- **`W_E(x) = |E| C_d(x) − G_E(x)`**: the overlap of the caps. -/
def Wcode {d : ℕ} (Ecode : Finset (E d)) (x : ℝ) : ℝ :=
  Ecode.card * capMeasure d x - G Ecode x

end Sausage
