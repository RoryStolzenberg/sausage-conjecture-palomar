module

public import SausageLean.Csikos.GramFlux

@[expose] public section

/-!
# The first-variation corollary in flux form: moving all the centres at once

Let `X(t) = (x_1(t), …, x_k(t))` be a motion of unit vectors, differentiable near `t₀` with
derivative `V(t)` continuous at `t₀`, and let `S_X = {u : Λ(1[u ∈ cap(x_m, x)])_m}` be a Boolean
combination of the caps of a common radius `x ∈ (0, π)`. If at `t₀` the centres are pairwise
distinct and, when `x = π/2`, no two are antipodal, then `t ↦ ω(S_{X(t)})` is differentiable at
`t₀` with derivative
`Σ_i (sin^{d−2}x / Z_d) · Q_i(X(t₀), V(t₀)_i)`, `Q_i(Y, w) = labelFlux (entryJump Λ i) Y x y_i w`,
the signed section flux of the label `Λ|_{i = in} − Λ|_{i = out}` about the pole `y_i`. This is
the derivative form of the paper's first-variation corollary, in the flux form of its proof
(behind Csikós 2001, Theorem 5.1; the one-cap input is the one-cap first-variation lemma
in flux form, with its null boundary). No `k ≤ d` is
needed, and no hypothesis on coincident facets.

## The fixed statements

1. `hasDerivAt_of_continuousWithinAt_partials` (any normed space `E`, any `k`): if `F` has, at
   every configuration `Y` of a set `G = {Y : ∀ j, y_j ∈ S} ∩ O` (`O` open), a partial
   derivative `P_n(Y, w)` along every differentiable motion of the single entry `n` with
   velocity `w` that stays in `S`, and `P_n` is continuous within `G × E` at `(X(t₀), V(t₀)_n)`,
   then `d/dt F(X(t))|_{t₀} = Σ_n P_n(X(t₀), V(t₀)_n)`. The proof telescopes over the entries,
   moving one at a time, and bounds each one-entry increment by the mean value inequality
   (`Convex.norm_image_sub_le_of_norm_hasDerivWithin_le`) applied to the increment minus its
   linear part: continuity of `P_n` at the one point `(X(t₀), V(t₀)_n)` is all that is used.
2. `measureReal_capCombo_update` (the one-entry decomposition): moving entry `i` to `z`,
   `ω(S) = ω(S⁰_i) + ω(A_i ∩ cap(z, x)) − ω(B_i ∩ cap(z, x))`, where `S⁰_i, A_i, B_i` are the
   Boolean combinations `{Λ_{i←0}}`, `{Λ_{i←1} ∧ ¬Λ_{i←0}}`, `{¬Λ_{i←1} ∧ Λ_{i←0}}` of the other
   caps (entry `i` is given radius `0`, which they do not read).
3. `sectionFlux_sub_eq_labelFlux`: `sectionFlux a A_i − sectionFlux a B_i = labelFlux (entryJump
   Λ i) Y x a`, for unit centres.
4. `hasDerivAt_measureReal_capCombo_update`: the partial derivative of statement 1 for
   `F(Y) = ω(S_Y)`, at every configuration of unit, pairwise distinct centres with no antipodal
   pair when `x = π/2`; the motion of the entry need only be unit near the time considered.
5. `hasDerivAt_measureReal_capCombo_flux`: **The first-variation corollary in flux form**, as above.
-/

open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace Real

noncomputable section

namespace Sausage.Csikos

/-! ### Statement 1: continuous partials at a point give the derivative -/

section Partials

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}

/-- The configuration whose entries `j < n` are at time `t` and the others at time `t₀`. -/
def hybridConfig (X : ℝ → Fin k → E) (t₀ : ℝ) (n : ℕ) (t : ℝ) : Fin k → E :=
  fun j => if (j : ℕ) < n then X t j else X t₀ j

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem hybridConfig_zero (X : ℝ → Fin k → E) (t₀ t : ℝ) : hybridConfig X t₀ 0 t = X t₀ := by
  funext j; simp [hybridConfig]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem hybridConfig_card (X : ℝ → Fin k → E) (t₀ t : ℝ) : hybridConfig X t₀ k t = X t := by
  funext j; simp [hybridConfig, j.isLt]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem update_hybridConfig_self (X : ℝ → Fin k → E) (t₀ t : ℝ) (n : Fin k) :
    Function.update (hybridConfig X t₀ n t) n (X t₀ n) = hybridConfig X t₀ n t := by
  funext j
  by_cases hj : j = n
  · subst hj; simp [hybridConfig]
  · simp [Function.update_of_ne hj]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem update_hybridConfig_succ (X : ℝ → Fin k → E) (t₀ t : ℝ) (n : Fin k) :
    Function.update (hybridConfig X t₀ n t) n (X t n) = hybridConfig X t₀ (n + 1) t := by
  funext j
  by_cases hj : j = n
  · subst hj; simp [hybridConfig]
  · have hj' : (j : ℕ) ≠ n := fun h => hj (Fin.ext h)
    simp only [Function.update_of_ne hj, hybridConfig]
    by_cases hlt : (j : ℕ) < n
    · simp [hlt, Nat.lt_succ_of_lt hlt]
    · have : ¬ (j : ℕ) < n + 1 := by omega
      simp [hlt, this]

/-- **Statement 1: continuous partials at a point give the derivative.** -/
theorem hasDerivAt_of_continuousWithinAt_partials (F : (Fin k → E) → ℝ)
    (P : Fin k → (Fin k → E) → E → ℝ) (S : Set E) (O : Set (Fin k → E))
    {X V : ℝ → Fin k → E} {t₀ : ℝ} (hO : IsOpen O) (hXO : X t₀ ∈ O)
    (hS : ∀ᶠ t in 𝓝 t₀, ∀ j, X t j ∈ S)
    (hX : ∀ᶠ t in 𝓝 t₀, ∀ j, HasDerivAt (fun s => X s j) (V t j) t)
    (hV : ContinuousAt V t₀)
    (hpart : ∀ n : Fin k, ∀ Y : Fin k → E, (∀ j, Y j ∈ S) → Y ∈ O →
      ∀ (c : ℝ → E) (w : E) (σ : ℝ), HasDerivAt c w σ → c σ = Y n →
        (∀ᶠ s in 𝓝 σ, c s ∈ S) →
          HasDerivAt (fun s => F (Function.update Y n (c s))) (P n Y w) σ)
    (hcont : ∀ n, ContinuousWithinAt (fun q : (Fin k → E) × E => P n q.1 q.2)
      ({Y | ∀ j, Y j ∈ S} ×ˢ univ) (X t₀, V t₀ n)) :
    HasDerivAt (fun t => F (X t)) (∑ n, P n (X t₀) (V t₀ n)) t₀ := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  set L : Fin k → ℝ := fun n => P n (X t₀) (V t₀ n) with hL
  set ε' : ℝ := ε / (k + 1) with hε'
  have hε'0 : 0 < ε' := div_pos hε (by positivity)
  have hXc : ∀ j, ContinuousAt (fun s => X s j) t₀ := fun j => (hX.self_of_nhds j).continuousAt
  have hS₀ : ∀ j, X t₀ j ∈ S := hS.self_of_nhds
  -- the moving configuration of the `n`-th one-entry increment
  set Hy : Fin k → ℝ × ℝ → Fin k → E := fun n q =>
    Function.update (hybridConfig X t₀ n q.1) n (X q.2 n) with hHy
  have hHyT : ∀ n, Tendsto (Hy n) (𝓝 (t₀, t₀)) (𝓝 (X t₀)) := by
    intro n
    rw [tendsto_pi_nhds]
    intro j
    by_cases hj : j = n
    · subst hj
      simp only [hHy, Function.update_self]
      exact (hXc j).tendsto.comp (continuous_snd.tendsto (t₀, t₀))
    · simp only [hHy, Function.update_of_ne hj, hybridConfig]
      by_cases hlt : (j : ℕ) < n
      · simp only [hlt, ite_true]
        exact (hXc j).tendsto.comp (continuous_fst.tendsto (t₀, t₀))
      · simp only [hlt, ite_false]
        exact tendsto_const_nhds
  -- eventually every entry of every moving configuration lies in `S`
  have hSq : ∀ᶠ q : ℝ × ℝ in 𝓝 (t₀, t₀), (∀ j, X q.1 j ∈ S) ∧ ∀ j, X q.2 j ∈ S :=
    ((continuous_fst.tendsto (t₀, t₀)).eventually hS).and
      ((continuous_snd.tendsto (t₀, t₀)).eventually hS)
  have hHyS : ∀ n, ∀ᶠ q : ℝ × ℝ in 𝓝 (t₀, t₀), ∀ j, Hy n q j ∈ S := by
    intro n
    filter_upwards [hSq] with q hq j
    by_cases hj : j = n
    · subst hj; simp only [hHy, Function.update_self]; exact hq.2 j
    · simp only [hHy, Function.update_of_ne hj, hybridConfig]
      split_ifs
      · exact hq.1 j
      · exact hS₀ j
  -- the partials along the moving configurations are `ε'`-close to their values at `t₀`
  have hclose : ∀ n, ∀ᶠ q : ℝ × ℝ in 𝓝 (t₀, t₀),
      Hy n q ∈ O ∧ ‖P n (Hy n q) (V q.2 n) - L n‖ ≤ ε' := by
    intro n
    have hT : Tendsto (fun q : ℝ × ℝ => (Hy n q, V q.2 n)) (𝓝 (t₀, t₀))
        (𝓝[{Y | ∀ j, Y j ∈ S} ×ˢ univ] (X t₀, V t₀ n)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨(hHyT n).prodMk_nhds ?_, ?_⟩
      · exact ((continuous_apply n).continuousAt.tendsto.comp hV.tendsto).comp
          (continuous_snd.tendsto (t₀, t₀))
      · filter_upwards [hHyS n] with q hq
        exact ⟨hq, mem_univ _⟩
    have h1 := hT.eventually ((hcont n).eventually (Metric.closedBall_mem_nhds _ hε'0))
    have h2 := (hHyT n).eventually (hO.mem_nhds hXO)
    filter_upwards [h1, h2] with q hq1 hq2
    exact ⟨hq2, by rw [← dist_eq_norm]; exact hq1⟩
  -- a common radius `δ`
  have hall : ∀ᶠ q : ℝ × ℝ in 𝓝 (t₀, t₀), (∀ n, Hy n q ∈ O ∧ ‖P n (Hy n q) (V q.2 n) - L n‖ ≤ ε')
      ∧ (∀ j, HasDerivAt (fun s => X s j) (V q.2 j) q.2) ∧ ∀ j, X q.2 j ∈ S :=
    (eventually_all.2 hclose).and (((continuous_snd.tendsto (t₀, t₀)).eventually hX).and
      ((continuous_snd.tendsto (t₀, t₀)).eventually hS))
  obtain ⟨δ, hδ, hδall⟩ := Metric.eventually_nhds_iff.1 hall
  have hball : ∀ t σ, dist t t₀ < δ → dist σ t₀ < δ → dist (t, σ) (t₀, t₀) < δ := by
    intro t σ ht hσ
    rw [Prod.dist_eq]; exact max_lt ht hσ
  filter_upwards [Metric.ball_mem_nhds t₀ hδ] with t ht
  rw [mem_ball] at ht
  -- each one-entry increment differs from its linear part by at most `ε' |t − t₀|`
  have hinc : ∀ n : Fin k, ‖F (hybridConfig X t₀ (n + 1) t) - F (hybridConfig X t₀ n t) -
      (t - t₀) * L n‖ ≤ ε' * ‖t - t₀‖ := by
    intro n
    set φ : ℝ → ℝ := fun σ => F (Function.update (hybridConfig X t₀ n t) n (X σ n)) -
      (σ - t₀) * L n with hφ
    have hderiv : ∀ σ ∈ ball t₀ δ, HasDerivWithinAt φ (P n (Hy n (t, σ)) (V σ n) - L n)
        (ball t₀ δ) σ := by
      intro σ hσ
      rw [mem_ball] at hσ
      obtain ⟨hgood, hXd, hXS⟩ := hδall (hball t σ ht hσ)
      have hYS : ∀ j, Hy n (t, σ) j ∈ S := by
        intro j
        by_cases hj : j = n
        · subst hj; simp only [hHy, Function.update_self]; exact hXS j
        · simp only [hHy, Function.update_of_ne hj, hybridConfig]
          split_ifs
          · exact (hδall (hball t t ht ht)).2.2 j
          · exact hS₀ j
      have hcS : ∀ᶠ s in 𝓝 σ, X s n ∈ S := by
        filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball.2 hσ)] with s hs
        exact (hδall (hball t s ht (mem_ball.1 hs))).2.2 n
      have h := hpart n (Hy n (t, σ)) hYS (hgood n).1 (fun s => X s n) (V σ n) σ (hXd n)
        (by simp [hHy]) hcS
      have hfun : (fun s => F (Function.update (Hy n (t, σ)) n (X s n))) =
          fun s => F (Function.update (hybridConfig X t₀ n t) n (X s n)) := by
        funext s; simp [hHy, Function.update_idem]
      rw [hfun] at h
      have hlin : HasDerivAt (fun s : ℝ => (s - t₀) * L n) (L n) σ := by
        simpa using ((hasDerivAt_id σ).sub_const t₀).mul_const (L n)
      exact (h.sub hlin).hasDerivWithinAt
    have hbound : ∀ σ ∈ ball t₀ δ, ‖P n (Hy n (t, σ)) (V σ n) - L n‖ ≤ ε' := by
      intro σ hσ
      exact ((hδall (hball t σ ht (mem_ball.1 hσ))).1 n).2
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
      (convex_ball t₀ δ) (mem_ball_self hδ) (mem_ball.2 ht)
    have hφt : φ t - φ t₀ = F (hybridConfig X t₀ (n + 1) t) - F (hybridConfig X t₀ n t) -
        (t - t₀) * L n := by
      simp only [hφ, update_hybridConfig_succ, update_hybridConfig_self, sub_self, zero_mul]
      ring
    rw [← hφt]
    exact hmv
  -- telescoping
  have htel : F (X t) - F (X t₀) =
      ∑ n : Fin k, (F (hybridConfig X t₀ (n + 1) t) - F (hybridConfig X t₀ n t)) := by
    rw [Fin.sum_univ_eq_sum_range (fun n => F (hybridConfig X t₀ (n + 1) t) -
      F (hybridConfig X t₀ n t)) k, Finset.sum_range_sub (fun n => F (hybridConfig X t₀ n t)) k,
      hybridConfig_card, hybridConfig_zero]
  have hsum : F (X t) - F (X t₀) - (t - t₀) • ∑ n, L n =
      ∑ n : Fin k, (F (hybridConfig X t₀ (n + 1) t) - F (hybridConfig X t₀ n t) -
        (t - t₀) * L n) := by
    rw [htel, smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [hsum]
  calc ‖∑ n : Fin k, (F (hybridConfig X t₀ (n + 1) t) - F (hybridConfig X t₀ n t) -
          (t - t₀) * L n)‖
      ≤ ∑ n : Fin k, ‖F (hybridConfig X t₀ (n + 1) t) - F (hybridConfig X t₀ n t) -
          (t - t₀) * L n‖ := norm_sum_le _ _
    _ ≤ ∑ _n : Fin k, ε' * ‖t - t₀‖ := Finset.sum_le_sum fun n _ => hinc n
    _ = k * ε' * ‖t - t₀‖ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_assoc]
    _ ≤ ε * ‖t - t₀‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        rw [hε', mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith

end Partials

/-! ### Statements 2–4: the one-entry partial derivative of `ω(S_Y)` -/

variable {d : ℕ}

/-- `Λ` with entry `i` set to `0` (out): the combination `S⁰_i` of the other caps. -/
def entryOff {k : ℕ} (Λ : (Fin k → Bool) → Bool) (i : Fin k) : (Fin k → Bool) → Bool :=
  fun v => Λ (Function.update v i false)

/-- `Λ_{i←1} ∧ ¬Λ_{i←0}`: the combination `A_i` of the other caps where entering cap `i` gains. -/
def entryGain {k : ℕ} (Λ : (Fin k → Bool) → Bool) (i : Fin k) : (Fin k → Bool) → Bool :=
  fun v => Λ (Function.update v i true) && !Λ (Function.update v i false)

/-- `¬Λ_{i←1} ∧ Λ_{i←0}`: the combination `B_i` of the other caps where entering cap `i` loses. -/
def entryLoss {k : ℕ} (Λ : (Fin k → Bool) → Bool) (i : Fin k) : (Fin k → Bool) → Bool :=
  fun v => !Λ (Function.update v i true) && Λ (Function.update v i false)

/-- The radii `x` except radius `0` at entry `i` (which `entryOff`, `entryGain`, `entryLoss` do
not read; the radius `0` keeps the cap about the pole away from the boundary circle). -/
def radiiOff {k : ℕ} (x : ℝ) (i : Fin k) : Fin k → ℝ := Function.update (fun _ => x) i 0

/-- The one-entry decomposition of a Boolean value. -/
theorem ite_entry_decomp {k : ℕ} (Λ : (Fin k → Bool) → Bool) (i : Fin k) (v : Fin k → Bool)
    (b : Bool) :
    (if Λ (Function.update v i b) then (1 : ℝ) else 0) =
      (if entryOff Λ i v then 1 else 0) + (if b && entryGain Λ i v then 1 else 0) -
        (if b && entryLoss Λ i v then 1 else 0) := by
  cases b <;> cases h1 : Λ (Function.update v i true) <;>
    cases h2 : Λ (Function.update v i false) <;> simp [entryOff, entryGain, entryLoss, h1, h2]

/-- The signed jump is the gain minus the loss. -/
theorem ite_gain_sub_loss {k : ℕ} (Λ : (Fin k → Bool) → Bool) (i : Fin k) (v : Fin k → Bool) :
    (if entryGain Λ i v then (1 : ℝ) else 0) - (if entryLoss Λ i v then 1 else 0) =
      entryJump Λ i v := by
  cases h1 : Λ (Function.update v i true) <;> cases h2 : Λ (Function.update v i false) <;>
    simp [entryGain, entryLoss, entryJump, h1, h2]

theorem entryOff_congr {k : ℕ} (Λ : (Fin k → Bool) → Bool) (i : Fin k) {v v' : Fin k → Bool}
    (h : ∀ m, m ≠ i → v m = v' m) : entryOff Λ i v = entryOff Λ i v' := by
  simp only [entryOff, update_eq_update_of_eqOn h]

theorem entryGain_congr {k : ℕ} (Λ : (Fin k → Bool) → Bool) (i : Fin k) {v v' : Fin k → Bool}
    (h : ∀ m, m ≠ i → v m = v' m) : entryGain Λ i v = entryGain Λ i v' := by
  simp only [entryGain, update_eq_update_of_eqOn h]

theorem entryLoss_congr {k : ℕ} (Λ : (Fin k → Bool) → Bool) (i : Fin k) {v v' : Fin k → Bool}
    (h : ∀ m, m ≠ i → v m = v' m) : entryLoss Λ i v = entryLoss Λ i v' := by
  simp only [entryLoss, update_eq_update_of_eqOn h]

/-- For unit `u, y` and `r ∈ [0, π]`: `u ∈ cap(y, r) ↔ cos r ≤ ⟨u, y⟩`. -/
theorem mem_cap_iff_cos_le_inner {y : E d} (hy : ‖y‖ = 1) {r : ℝ} (hr0 : 0 ≤ r) (hrπ : r ≤ π)
    (u : sphere (0 : E d) 1) : u ∈ cap y r ↔ Real.cos r ≤ ⟪(u : E d), y⟫ := by
  have hu : ‖(u : E d)‖ = 1 := norm_eq_of_mem_sphere u
  have hc : Real.cos (InnerProductGeometry.angle (u : E d) y) = ⟪(u : E d), y⟫ := by
    rw [InnerProductGeometry.cos_angle, hu, hy]; simp
  change InnerProductGeometry.angle (u : E d) y ≤ r ↔ _
  rw [← hc]
  exact (Real.strictAntiOn_cos.le_iff_ge ⟨hr0, hrπ⟩
    ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩).symm

open Classical in
theorem mem_capCombo_iff {k : ℕ} (y : Fin k → E d) (r : Fin k → ℝ) (Λ : (Fin k → Bool) → Bool)
    (u : sphere (0 : E d) 1) :
    u ∈ capCombo y r Λ ↔ Λ (fun m => decide (u ∈ cap (y m) (r m))) = true := Iff.rfl

open Classical in
/-- **Statement 2: the one-entry decomposition.** Moving entry `i` of the configuration to `z`,
`ω(S) = ω(S⁰_i) + ω(A_i ∩ cap(z, x)) − ω(B_i ∩ cap(z, x))`. -/
theorem measureReal_capCombo_update {k : ℕ} (Λ : (Fin k → Bool) → Bool) (Y : Fin k → E d)
    (x : ℝ) (i : Fin k) (z : E d) :
    (omega d).real (capCombo (Function.update Y i z) (fun _ => x) Λ) =
      (omega d).real (capCombo Y (radiiOff x i) (entryOff Λ i)) +
        (omega d).real (capCombo Y (radiiOff x i) (entryGain Λ i) ∩ cap z x) -
          (omega d).real (capCombo Y (radiiOff x i) (entryLoss Λ i) ∩ cap z x) := by
  have hm : ∀ Λ' : (Fin k → Bool) → Bool, MeasurableSet (capCombo Y (radiiOff x i) Λ') :=
    fun Λ' => measurableSet_capCombo Y (radiiOff x i) Λ'
  have hc : MeasurableSet (cap z x) := (isClosed_cap z x).measurableSet
  have hint : ∀ {T : Set (sphere (0 : E d) 1)}, MeasurableSet T →
      Integrable (T.indicator (1 : sphere (0 : E d) 1 → ℝ)) (omega d) :=
    fun hT => (integrable_const (1 : ℝ)).indicator hT
  rw [← integral_indicator_one (measurableSet_capCombo _ _ _), ← integral_indicator_one (hm _),
    ← integral_indicator_one ((hm _).inter hc), ← integral_indicator_one ((hm _).inter hc),
    ← integral_add' (hint (hm _)) (hint ((hm _).inter hc)),
    ← integral_sub' ((hint (hm _)).add (hint ((hm _).inter hc))) (hint ((hm _).inter hc))]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  set v : Fin k → Bool := fun m => decide (u ∈ cap (Function.update Y i z m) x) with hv
  set v' : Fin k → Bool := fun m => decide (u ∈ cap (Y m) (radiiOff x i m)) with hv'
  have hoff : ∀ m, m ≠ i → v' m = v m := by
    intro m hm
    simp only [hv, hv', radiiOff, Function.update_of_ne hm]
  have hvi : v = Function.update v i (decide (u ∈ cap z x)) := by
    rw [eq_comm, Function.update_eq_self_iff]
    simp [hv]
  have hS : (capCombo (Function.update Y i z) (fun _ => x) Λ).indicator
      (1 : sphere (0 : E d) 1 → ℝ) u = if Λ v then 1 else 0 := by
    by_cases h : Λ v = true
    · rw [indicator_of_mem ((mem_capCombo_iff _ _ _ u).2 h)]; simp [h]
    · rw [indicator_of_notMem (fun h' => h ((mem_capCombo_iff _ _ _ u).1 h'))]; simp [h]
  have hT : ∀ (Λ' : (Fin k → Bool) → Bool),
      (capCombo Y (radiiOff x i) Λ').indicator (1 : sphere (0 : E d) 1 → ℝ) u =
        if Λ' v' then 1 else 0 := by
    intro Λ'
    by_cases h : Λ' v' = true
    · rw [indicator_of_mem ((mem_capCombo_iff _ _ _ u).2 h)]; simp [h]
    · rw [indicator_of_notMem (fun h' => h ((mem_capCombo_iff _ _ _ u).1 h'))]; simp [h]
  have hTc : ∀ (Λ' : (Fin k → Bool) → Bool),
      (capCombo Y (radiiOff x i) Λ' ∩ cap z x).indicator (1 : sphere (0 : E d) 1 → ℝ) u =
        if decide (u ∈ cap z x) && Λ' v' then 1 else 0 := by
    intro Λ'
    have hmem : u ∈ capCombo Y (radiiOff x i) Λ' ↔ Λ' v' = true := mem_capCombo_iff _ _ _ u
    rw [indicator_apply]
    by_cases hz : u ∈ cap z x <;> by_cases h : Λ' v' = true <;>
      simp [mem_inter_iff, hmem, hz, h]
  simp only [Pi.add_apply, Pi.sub_apply]
  rw [hS, hT, hTc, hTc, entryOff_congr Λ i hoff, entryGain_congr Λ i hoff,
    entryLoss_congr Λ i hoff]
  conv_lhs => rw [hvi]
  exact ite_entry_decomp Λ i v _

/-- The integrand of `sectionFlux` is integrable. -/
theorem integrable_sectionFlux_integrand {a : E d} (ha : ‖a‖ = 1) {S : Set (sphere (0 : E d) 1)}
    (hS : MeasurableSet S) (x : ℝ) (w : E d) :
    Integrable (fun ξ : sphere (0 : (ℝ ∙ a)ᗮ) 1 =>
      S.indicator (1 : sphere (0 : E d) 1 → ℝ) (geodPolar a ha (ξ, x)) *
        ⟪((ξ : (ℝ ∙ a)ᗮ) : E d), w⟫) (omegaOf (ℝ ∙ a)ᗮ) := by
  have hinner : Continuous fun ξ : sphere (0 : (ℝ ∙ a)ᗮ) 1 => ⟪((ξ : (ℝ ∙ a)ᗮ) : E d), w⟫ :=
    (continuous_subtype_val.comp continuous_subtype_val).inner continuous_const
  refine Integrable.of_bound (((measurable_one.indicator hS).comp
    ((measurable_geodPolar ha).comp (measurable_id.prodMk measurable_const))).mul
      hinner.measurable).aestronglyMeasurable ‖w‖ (Eventually.of_forall fun ξ => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have hl : |⟪((ξ : (ℝ ∙ a)ᗮ) : E d), w⟫| ≤ ‖w‖ := by
    have := abs_real_inner_le_norm ((ξ : (ℝ ∙ a)ᗮ) : E d) w
    rwa [Submodule.norm_coe, norm_eq_of_mem_sphere ξ, one_mul] at this
  have hi : |S.indicator (1 : sphere (0 : E d) 1 → ℝ) (geodPolar a ha (ξ, x))| ≤ 1 := by
    by_cases h : geodPolar a ha (ξ, x) ∈ S <;> simp [h]
  calc _ ≤ 1 * ‖w‖ := mul_le_mul hi hl (abs_nonneg _) zero_le_one
    _ = ‖w‖ := one_mul _

open Classical in
/-- **Statement 3.** For unit centres and `x ∈ [0, π]`, the section fluxes of `A_i` and `B_i`
differ by the signed flux of `entryJump Λ i`. -/
theorem sectionFlux_sub_eq_labelFlux {k : ℕ} (Λ : (Fin k → Bool) → Bool) {Y : Fin k → E d}
    (hY : ∀ m, ‖Y m‖ = 1) {x : ℝ} (hx0 : 0 ≤ x) (hxπ : x ≤ π) (i : Fin k) {a : E d}
    (ha : ‖a‖ = 1) (w : E d) :
    sectionFlux a ha (capCombo Y (radiiOff x i) (entryGain Λ i)) x w -
        sectionFlux a ha (capCombo Y (radiiOff x i) (entryLoss Λ i)) x w =
      labelFlux (entryJump Λ i) Y x a w := by
  unfold sectionFlux labelFlux
  rw [← integral_sub (integrable_sectionFlux_integrand ha (measurableSet_capCombo _ _ _) x w)
    (integrable_sectionFlux_integrand ha (measurableSet_capCombo _ _ _) x w)]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  dsimp only
  rw [← sub_mul]
  congr 1
  set u := geodPolar a ha (ξ, x) with hu
  set v' : Fin k → Bool := fun m => decide (u ∈ cap (Y m) (radiiOff x i m)) with hv'
  have hoff : ∀ m, m ≠ i → v' m = capHalfVec Y (fun _ => x) (u : E d) m := by
    intro m hm
    simp only [hv', radiiOff, Function.update_of_ne hm, capHalfVec]
    exact decide_eq_decide.2 (mem_cap_iff_cos_le_inner (hY m) hx0 hxπ u)
  have hT : ∀ (Λ' : (Fin k → Bool) → Bool),
      (capCombo Y (radiiOff x i) Λ').indicator (1 : sphere (0 : E d) 1 → ℝ) u =
        if Λ' v' then 1 else 0 := by
    intro Λ'
    by_cases h : Λ' v' = true
    · rw [indicator_of_mem ((mem_capCombo_iff _ _ _ u).2 h)]; simp [h]
    · rw [indicator_of_notMem (fun h' => h ((mem_capCombo_iff _ _ _ u).1 h'))]; simp [h]
  rw [hT, hT, entryGain_congr Λ i hoff, entryLoss_congr Λ i hoff, ite_gain_sub_loss]
  rfl

/-- `cos x ≠ 0` for `x ∈ (0, π) \ {π/2}`. -/
theorem cos_ne_zero_of_ne_pi_div_two {x : ℝ} (hx0 : 0 < x) (hxπ : x < π) (hx : x ≠ π / 2) :
    Real.cos x ≠ 0 := by
  intro h
  refine hx (Real.injOn_cos ⟨hx0.le, hxπ.le⟩ ⟨by positivity, by linarith [Real.pi_pos]⟩ ?_)
  rw [h, Real.cos_pi_div_two]

/-- **Statement 4: the one-entry partial derivative.** At a configuration `Y` of unit, pairwise
distinct centres, with no antipodal pair if `x = π/2`, moving entry `i` along `c` (unit near `σ`,
`c σ = y_i`, `c′(σ) = w`) differentiates `ω(S)` to `(sin^{d−2}x / Z_d) · Q_i(Y, w)`. -/
theorem hasDerivAt_measureReal_capCombo_update (hd : 3 ≤ d) {k : ℕ}
    (Λ : (Fin k → Bool) → Bool) {x : ℝ} (hx0 : 0 < x) (hxπ : x < π) {Y : Fin k → E d}
    (hY : ∀ m, ‖Y m‖ = 1) (hinj : ∀ m m', m ≠ m' → Y m ≠ Y m')
    (hanti : x = π / 2 → ∀ m m', m ≠ m' → Y m ≠ -Y m') (i : Fin k) {c : ℝ → E d} {w : E d}
    {σ : ℝ} (hc : HasDerivAt c w σ) (hcσ : c σ = Y i) (hcS : ∀ᶠ s in 𝓝 σ, ‖c s‖ = 1) :
    HasDerivAt (fun s => (omega d).real (capCombo (Function.update Y i (c s)) (fun _ => x) Λ))
      (Real.sin x ^ (d - 2) / (∫ t in (0 : ℝ)..π, Real.sin t ^ (d - 2)) *
        labelFlux (entryJump Λ i) Y x (Y i) w) σ := by
  classical
  -- patch the motion off a neighbourhood of `σ`, so that it is unit everywhere
  set c' : ℝ → E d := fun s => if ‖c s‖ = 1 then c s else Y i with hc'def
  have hc'u : ∀ s, ‖c' s‖ = 1 := by
    intro s; simp only [hc'def]; split_ifs with h
    · exact h
    · exact hY i
  have hc'eq : c' =ᶠ[𝓝 σ] c := hcS.mono fun s hs => by simp [hc'def, hs]
  have hc' : HasDerivAt c' w σ := hc.congr_of_eventuallyEq hc'eq
  have hc'σ : c' σ = Y i := by rw [hc'eq.eq_of_nhds, hcσ]
  have hfun :
      (fun s => (omega d).real (capCombo (Function.update Y i (c s)) (fun _ => x) Λ)) =ᶠ[𝓝 σ]
      fun s => (omega d).real (capCombo (Function.update Y i (c' s)) (fun _ => x) Λ) :=
    hc'eq.mono fun s hs => by simp only [hs]
  refine HasDerivAt.congr_of_eventuallyEq ?_ hfun
  simp_rw [measureReal_capCombo_update Λ Y x i]
  -- the frontier hypothesis at the pole `y_i`
  have hcos1 : Real.cos x < 1 := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hxπ.le hx0
    rwa [Real.cos_zero] at this
  have hcos2 : -1 < Real.cos x := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi hx0.le le_rfl hxπ
    rwa [Real.cos_pi] at this
  have h1 : ∀ m, Y m = c' σ → Real.cos (radiiOff x i m) ≠ Real.cos x := by
    intro m hm
    rw [hc'σ] at hm
    by_cases hmi : m = i
    · subst hmi
      simp only [radiiOff, Function.update_self, Real.cos_zero]
      exact hcos1.ne'
    · exact absurd hm (hinj m i hmi)
  have h2 : ∀ m, Y m = -c' σ → Real.cos (radiiOff x i m) ≠ -Real.cos x := by
    intro m hm
    rw [hc'σ] at hm
    by_cases hmi : m = i
    · subst hmi
      simp only [radiiOff, Function.update_self, Real.cos_zero]
      intro h; linarith
    · simp only [radiiOff, Function.update_of_ne hmi]
      intro h
      by_cases hx2 : x = π / 2
      · exact hanti hx2 m i hmi hm
      · exact cos_ne_zero_of_ne_pi_div_two hx0 hxπ hx2 (by linarith)
  have hG := hasDerivAt_measureReal_inter_cap (by omega) hc'u hc' hx0 hxπ
    (measurableSet_capCombo Y (radiiOff x i) (entryGain Λ i))
    (ae_geodPolar_notMem_frontier_capCombo_of_ne hd (hc'u σ) hx0 hxπ hY (radiiOff x i) h1 h2
      (entryGain Λ i))
  have hL := hasDerivAt_measureReal_inter_cap (by omega) hc'u hc' hx0 hxπ
    (measurableSet_capCombo Y (radiiOff x i) (entryLoss Λ i))
    (ae_geodPolar_notMem_frontier_capCombo_of_ne hd (hc'u σ) hx0 hxπ hY (radiiOff x i) h1 h2
      (entryLoss Λ i))
  have hsum := ((hasDerivAt_const σ
    ((omega d).real (capCombo Y (radiiOff x i) (entryOff Λ i)))).add hG).sub hL
  convert hsum using 1
  rw [zero_add, ← mul_sub, sectionFlux_sub_eq_labelFlux Λ hY hx0.le hxπ.le i (hc'u σ) w, hc'σ]

/-! ### Statement 5: the first-variation corollary in flux form -/

/-- The configurations of pairwise distinct centres, with no antipodal pair when `x = π/2`. -/
def distinctConfigs (d k : ℕ) (x : ℝ) : Set (Fin k → E d) :=
  {Y | ∀ m m', m ≠ m' → Y m ≠ Y m' ∧ (x = π / 2 → Y m ≠ -Y m')}

theorem isOpen_distinctConfigs (d k : ℕ) (x : ℝ) : IsOpen (distinctConfigs d k x) := by
  have : distinctConfigs d k x = ⋂ m : Fin k, ⋂ m' : Fin k,
      {Y : Fin k → E d | m ≠ m' → Y m ≠ Y m' ∧ (x = π / 2 → Y m ≠ -Y m')} := by
    ext Y; simp [distinctConfigs]
  rw [this]
  refine isOpen_iInter_of_finite fun m => isOpen_iInter_of_finite fun m' => ?_
  by_cases hmm : m = m'
  · simp [hmm]
  · have h1 : IsOpen {Y : Fin k → E d | Y m ≠ Y m'} :=
      isOpen_ne_fun (continuous_apply m) (continuous_apply m')
    by_cases hx : x = π / 2
    · have h2 : IsOpen {Y : Fin k → E d | Y m ≠ -Y m'} :=
        isOpen_ne_fun (continuous_apply m) (continuous_apply m').neg
      simpa [hmm, hx, ofPred_and] using h1.inter h2
    · simpa [hmm, hx] using h1

/-- **Statement 5: the first-variation corollary in flux form** (its derivative form).
`d ≥ 3`, `0 < x < π`, any Boolean `Λ` of any
number `k` of caps of radius `x`. Let the centres `X(t)_i` be unit and differentiable near `t₀`,
with derivative `V(t)_i` continuous at `t₀`, pairwise distinct at `t₀`, and (if `x = π/2`) not
antipodal at `t₀`. Then
`d/dt ω(S_{X(t)})|_{t₀}
  = Σ_i (sin^{d−2}x / Z_d) · labelFlux (entryJump Λ i) X(t₀) x X(t₀)_i V(t₀)_i`.
-/
theorem hasDerivAt_measureReal_capCombo_flux (hd : 3 ≤ d) {k : ℕ} (Λ : (Fin k → Bool) → Bool)
    {x : ℝ} (hx0 : 0 < x) (hxπ : x < π) {X V : ℝ → Fin k → E d} {t₀ : ℝ}
    (hunit : ∀ᶠ t in 𝓝 t₀, ∀ i, ‖X t i‖ = 1)
    (hderiv : ∀ᶠ t in 𝓝 t₀, ∀ i, HasDerivAt (fun s => X s i) (V t i) t)
    (hV : ContinuousAt V t₀) (hinj : ∀ i j, i ≠ j → X t₀ i ≠ X t₀ j)
    (hanti : x = π / 2 → ∀ i j, i ≠ j → X t₀ i ≠ -X t₀ j) :
    HasDerivAt (fun t => (omega d).real (capCombo (X t) (fun _ => x) Λ))
      (∑ i, Real.sin x ^ (d - 2) / (∫ t in (0 : ℝ)..π, Real.sin t ^ (d - 2)) *
        labelFlux (entryJump Λ i) (X t₀) x (X t₀ i) (V t₀ i)) t₀ := by
  set K := Real.sin x ^ (d - 2) / (∫ t in (0 : ℝ)..π, Real.sin t ^ (d - 2)) with hK
  have hX₀ : ∀ i, ‖X t₀ i‖ = 1 := hunit.self_of_nhds
  refine hasDerivAt_of_continuousWithinAt_partials
    (fun Y => (omega d).real (capCombo Y (fun _ => x) Λ))
    (fun n Y w => K * labelFlux (entryJump Λ n) Y x (Y n) w) {v : E d | ‖v‖ = 1}
    (distinctConfigs d k x) (isOpen_distinctConfigs d k x)
    (fun m m' hmm => ⟨hinj m m' hmm, fun hx => hanti hx m m' hmm⟩) hunit hderiv hV ?_ ?_
  · intro n Y hY hYO c w σ hc hcσ hcS
    exact hasDerivAt_measureReal_capCombo_update hd Λ hx0 hxπ hY (fun m m' h => (hYO m m' h).1)
      (fun hx m m' h => (hYO m m' h).2 hx) n hc hcσ hcS
  · intro n
    refine continuousWithinAt_const.mul ?_
    refine (continuousWithinAt_labelFlux (entryJump Λ n) n (hX₀ n) ?_ (V t₀ n)).mono ?_
    · intro m hm
      refine omegaOf_inner_geod_eq_null hd (hX₀ n) (hX₀ m) hx0 hxπ
        (fun h => absurd h (hinj m n hm)) (fun h hc => ?_)
      by_cases hx2 : x = π / 2
      · exact hanti hx2 m n hm h
      · exact cos_ne_zero_of_ne_pi_div_two hx0 hxπ hx2 (by linarith)
    · intro q hq
      exact hq.1 n

end Sausage.Csikos
