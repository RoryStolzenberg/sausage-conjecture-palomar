module

public import SausageLean.FW
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality

@[expose] public section

/-!
# The moving-cap derivative (first half of the master lemma for Csikós's wall formula)

Let `S ⊆ S^{d−1}` be a Boolean combination of caps, and move the centre of one further cap of
radius `x ∈ (0, π)`. This file proves that `ω(S ∩ cap(a_t, x))` is differentiable in `t`, and that
its derivative is a section term: an integral over the latitude sphere `S_a = a^⊥ ∩ S^{d−1}` of
the indicator of `S` at the cap boundary, weighted by the normal speed of the boundary.

This is the first half of the variational formula behind Csikós 2001, Theorem 5.1 (the
derivative of the volume of a flower as a sum of wall volumes), which the paper uses through
the code-contraction lemma, the profile-rate lemma and the layer-variation lemma. The second half
(turning the section term into flat walls by integrating along lines in `a^⊥`) is not here. The
route is elementary: geodesic polar coordinates about the moving centre (`omega_eq_map_geodPolar`),
the explicit exit angle of a ray from the rotated cap, the fundamental theorem of calculus on each
ray, and differentiation under the integral sign in its Lipschitz-at-a-point form
(`hasFDerivAt_integral_of_dominated_loc_of_lip'`). No divergence theorem, coarea formula,
Dirichlet–Voronoi cell or general-position hypothesis is used.

Notation: `Z_d = ∫_0^π sin^{d−2}`, `s = omegaOf (ℝ ∙ a)ᗮ` the normalised measure on `S_a`,
`geodPolar a ha (ξ, x) = cos x · a + sin x · ξ`.

## The fixed statements

1. `abs_measureReal_inter_cap_sub_le` (any measurable `S`, any `x`, `d ≥ 2`):
   `|ω(S ∩ cap(q, x)) − ω(S ∩ cap(p, x))| ≤ 2∠(p, q) / Z_d`.
   Consumed by `hasDerivAt_measureReal_inter_cap` below (a general motion differs from a
   rotation by `o(t)`) and by the telescoping over the points of a configuration, which needs
   the single-point increments to be Lipschitz uniformly in the other caps. The bound does not
   depend on `S`, so it is uniform in every other cap by construction.
2. `hasDerivAt_measureReal_inter_cap_geod` (the rotation `a_t = cos t · a + sin t · b`,
   `b ⊥ a` unit, `0 < x < π`, measurable `S` whose frontier meets the boundary circle
   `{geodPolar a ha (ξ, x)}` in an `s`-null set):
   `d/dt ω(S ∩ cap(a_t, x))|_{t=0} = (sin^{d−2}x / Z_d) · sectionFlux a ha S x b`, where
   `sectionFlux a ha S x v = ∫_{S_a} 1_S(cos x · a + sin x · ξ) ⟨ξ, v⟩ ds(ξ)`.
   The section term is kept as an integral over `S_a`, in `a`'s own geodesic chart: that is the
   form the line-jump flux identity consumes, since inside `a^⊥` each cap `cap(y_m, r_m)` becomes
   a half-space (`mem_cap_geodPolar_iff`).
3. `hasDerivAt_measureReal_inter_cap` (any differentiable motion `c` of the centre on the unit
   sphere, at any time `t₀`, with velocity `v`): the same formula with `b` replaced by `v` and
   the pole at `c t₀`. This is the form the telescoping over the moving points consumes: it takes
   an arbitrary differentiable path, not only a rotation, and `sectionFlux` is linear in `v`
   (`sectionFlux_smul`, `sectionFlux_add`).
4. `ae_geodPolar_notMem_frontier_capCombo` (`d ≥ 3`, `0 < x < π`, any number `k` of caps, any
   radii, any Boolean `Λ`, centres unit and different from `±a`): the frontier hypothesis of 2–3
   holds for `capCombo y r Λ = {u : Λ(1[u ∈ cap(y_m, r_m)])_m = true}`.
5. `hasDerivAt_measureReal_capCombo_inter_cap`: 3 and 4 combined, the statement for a Boolean
   combination of caps. It holds for every number of caps `k`, so in particular uniformly in
   `k ≤ d`.

`d ≥ 3` in 4–5 is needed: for `d = 2` the boundary "circle" is two points, and a cap boundary
can contain one of them.
-/

open MeasureTheory Metric Set InnerProductGeometry Filter Topology
open scoped RealInnerProductSpace Real

noncomputable section

namespace Sausage

namespace Csikos

variable {d : ℕ}

/-! ### Definitions -/

open Classical in
/-- A Boolean combination of the caps `cap(y_m, r_m)`, `m < k`: the points `u` whose membership
vector `(1[u ∈ cap(y_m, r_m)])_m` satisfies `Λ`. Union, intersection and the layers
`{#caps containing u ≥ j}` are the cases `Λ = any`, `Λ = all`, `Λ = (count ≥ j)`. -/
def capCombo {k : ℕ} (y : Fin k → E d) (r : Fin k → ℝ) (Λ : (Fin k → Bool) → Bool) :
    Set (sphere (0 : E d) 1) :=
  {u | Λ (fun m => decide (u ∈ cap (y m) (r m))) = true}

/-- The section term of the moving-cap derivative:
`∫_{S_a} 1_S(cos x · a + sin x · ξ) ⟨ξ, v⟩ ds(ξ)`, with `s` the normalised measure on the unit
sphere `S_a` of `a^⊥`. -/
def sectionFlux (a : E d) (ha : ‖a‖ = 1) (S : Set (sphere (0 : E d) 1)) (x : ℝ) (v : E d) : ℝ :=
  ∫ ξ, S.indicator (1 : sphere (0 : E d) 1 → ℝ) (geodPolar a ha (ξ, x)) *
    ⟪((ξ : (ℝ ∙ a)ᗮ) : E d), v⟫ ∂(omegaOf (ℝ ∙ a)ᗮ)

/-- The exit angle of the ray `ψ ↦ cos ψ · a + sin ψ · ξ` from the rotated cap
`cap(cos t · a + sin t · b, x)`, where `λ = ⟨ξ, b⟩`: `arctan(λ tan t) + arccos(cos x / R_t)`,
`R_t = (cos²t + λ² sin²t)^{1/2}`. It is `x` at `t = 0`, with derivative `λ` there. -/
def exitAngle (lam x t : ℝ) : ℝ :=
  Real.arctan (lam * Real.tan t) +
    Real.arccos (Real.cos x / √(Real.cos t ^ 2 + lam ^ 2 * Real.sin t ^ 2))

/-! ### Elementary facts -/

private lemma aux_mc_nontrivial (hd : 2 ≤ d) {a : E d} (ha : ‖a‖ = 1) :
    Nontrivial (ℝ ∙ a)ᗮ := by
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha
  have hfr : Module.finrank ℝ (ℝ ∙ a)ᗮ = d - 1 := by
    have : Fact (Module.finrank ℝ (E d) = (d - 1) + 1) :=
      ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
    exact Submodule.finrank_orthogonal_span_singleton ha0
  exact Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)

private lemma aux_mc_norm_coe (a : E d) (ξ : sphere (0 : (ℝ ∙ a)ᗮ) 1) :
    ‖((ξ : (ℝ ∙ a)ᗮ) : E d)‖ = 1 := by
  rw [Submodule.norm_coe]; exact norm_eq_of_mem_sphere ξ

/-- For unit vectors, `∠(u, e) ≤ x ↔ cos x ≤ ⟨u, e⟩` (`0 ≤ x ≤ π`). -/
private lemma aux_mc_angle_le_iff {u e : E d} (hu : ‖u‖ = 1) (he : ‖e‖ = 1) {x : ℝ}
    (hx0 : 0 ≤ x) (hxπ : x ≤ π) : angle u e ≤ x ↔ Real.cos x ≤ ⟪u, e⟫ := by
  have hc : Real.cos (angle u e) = ⟪u, e⟫ := by rw [cos_angle, hu, he]; simp
  rw [← hc]
  exact (Real.strictAntiOn_cos.le_iff_ge ⟨hx0, hxπ⟩ ⟨angle_nonneg _ _, angle_le_pi _ _⟩).symm

/-- `⟨cos ψ · a + sin ψ · w, cos t · a + sin t · b⟩ = cos ψ cos t + sin ψ sin t ⟨w, b⟩` for unit
`a` and `w, b ⊥ a`. -/
theorem inner_geod_geod_of_orthogonal {a w b : E d} (ha : ‖a‖ = 1) (hw : ⟪a, w⟫ = 0)
    (hb : ⟪a, b⟫ = 0) (ψ t : ℝ) :
    ⟪geod a w ψ, geod a b t⟫ =
      Real.cos ψ * Real.cos t + Real.sin ψ * (Real.sin t * ⟪w, b⟫) := by
  have hwa : ⟪w, a⟫ = 0 := by rw [real_inner_comm]; exact hw
  simp only [geod, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, ha, hb, hwa]
  ring

/-- `∠(cos t · a + sin t · b, a) = |t|` for `|t| ≤ π`. -/
private lemma aux_mc_angle_geod_left {a b : E d} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫ = 0)
    {t : ℝ} (ht : |t| ≤ π) : angle (geod a b t) a = |t| := by
  rw [angle, inner_geod_left ha hab, norm_geod ha hb hab, ha, one_mul, div_one,
    ← Real.cos_abs t, Real.arccos_cos (abs_nonneg t) ht]

/-- `∠(p, q) ≤ (π/2) ‖p − q‖` for unit vectors (Jordan's inequality on the half angle). -/
theorem angle_le_pi_div_two_mul_norm_sub {p q : E d} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    angle p q ≤ π / 2 * ‖p - q‖ := by
  set θ := angle p q
  have hθ0 : 0 ≤ θ := angle_nonneg _ _
  have hθπ : θ ≤ π := angle_le_pi _ _
  have hcos : ⟪p, q⟫ = Real.cos θ := by rw [cos_angle, hp, hq]; simp
  have hsq : ‖p - q‖ ^ 2 = (2 * Real.sin (θ / 2)) ^ 2 := by
    rw [norm_sub_sq_real, hp, hq, hcos]
    have h2 : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have h3 := Real.sin_sq_add_cos_sq (θ / 2)
      have h4 : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
        rw [← Real.cos_two_mul]; congr 1; ring
      linarith
    rw [h2]; ring
  have hs0 : 0 ≤ Real.sin (θ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hnorm : ‖p - q‖ = 2 * Real.sin (θ / 2) :=
    (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq
  have hJ := Real.mul_le_sin (x := θ / 2) (by linarith) (by linarith)
  rw [hnorm]
  have hπ := Real.pi_pos
  have : 2 / π * (θ / 2) = θ / π := by field_simp
  rw [this, div_le_iff₀ hπ] at hJ
  nlinarith

/-- `S ∩ cap(e, x)` is measurable. -/
private lemma aux_mc_meas_inter {S : Set (sphere (0 : E d) 1)} (hS : MeasurableSet S) (e : E d)
    (x : ℝ) : MeasurableSet (S ∩ cap e x) :=
  hS.inter (isClosed_cap e x).measurableSet

private lemma aux_mc_abs_indicator_le (T : Set (sphere (0 : E d) 1)) (u : sphere (0 : E d) 1) :
    |T.indicator (1 : sphere (0 : E d) 1 → ℝ) u| ≤ 1 := by
  by_cases hu : u ∈ T <;> simp [hu]

private lemma aux_mc_indicator_nonneg (T : Set (sphere (0 : E d) 1)) (u : sphere (0 : E d) 1) :
    0 ≤ T.indicator (1 : sphere (0 : E d) 1 → ℝ) u := by
  by_cases hu : u ∈ T <;> simp [hu]

private lemma aux_mc_mul_le_one {u w : ℝ} (hu : u ≤ 1) (hw0 : 0 ≤ w) (hw : w ≤ 1) :
    u * w ≤ 1 := by nlinarith

private lemma aux_mc_abs_sin_pow_le (ψ : ℝ) (n : ℕ) : |Real.sin ψ ^ n| ≤ 1 := by
  rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one ψ)

/-! ### The ray integrals -/

/-- The ray integral `∫ 1_T(cos ψ · a + sin ψ · ξ) dν_d(ψ)` of `T` along the direction `ξ`. -/
private def aux_mc_ray (a : E d) (ha : ‖a‖ = 1) (T : Set (sphere (0 : E d) 1))
    (ξ : sphere (0 : (ℝ ∙ a)ᗮ) 1) : ℝ :=
  ∫ ψ, T.indicator (1 : sphere (0 : E d) 1 → ℝ) (geodPolar a ha (ξ, ψ)) ∂(angleLaw d)

/-- `ω(T) = ∫_{S_a} (ray integral of T) ds`. -/
private lemma aux_mc_measureReal_eq (hd : 2 ≤ d) {a : E d} (ha : ‖a‖ = 1)
    {T : Set (sphere (0 : E d) 1)} (hT : MeasurableSet T) :
    (omega d).real T = ∫ ξ, aux_mc_ray a ha T ξ ∂(omegaOf (ℝ ∙ a)ᗮ) := by
  have hF : Measurable (T.indicator (1 : sphere (0 : E d) 1 → ℝ)) := measurable_one.indicator hT
  rw [← integral_indicator_one hT, omega_eq_map_geodPolar hd ha,
    integral_map (measurable_geodPolar ha).aemeasurable hF.aestronglyMeasurable,
    integral_prod _ (integrable_comp_geodPolar ha hF (aux_mc_abs_indicator_le T))]
  rfl

private lemma aux_mc_ray_integrable {a : E d} (ha : ‖a‖ = 1) {T : Set (sphere (0 : E d) 1)}
    (hT : MeasurableSet T) : Integrable (aux_mc_ray a ha T) (omegaOf (ℝ ∙ a)ᗮ) :=
  integrable_integral_angleLaw_geodPolar ha (measurable_one.indicator hT)
    (aux_mc_abs_indicator_le T)

/-- The ray integrand `ψ ↦ 1_T(geod a ξ ψ) sin^{d−2}ψ` is measurable. -/
private lemma aux_mc_measurable_integrand {a : E d} (ha : ‖a‖ = 1) {T : Set (sphere (0 : E d) 1)}
    (hT : MeasurableSet T) (ξ : sphere (0 : (ℝ ∙ a)ᗮ) 1) :
    Measurable fun ψ : ℝ =>
      T.indicator (1 : sphere (0 : E d) 1 → ℝ) (geodPolar a ha (ξ, ψ)) * Real.sin ψ ^ (d - 2) :=
  ((measurable_one.indicator hT).comp ((measurable_geodPolar ha).comp measurable_prodMk_left)).mul
    (Real.continuous_sin.measurable.pow_const _)

private lemma aux_mc_intervalIntegrable {a : E d} (ha : ‖a‖ = 1) {T : Set (sphere (0 : E d) 1)}
    (hT : MeasurableSet T) (ξ : sphere (0 : (ℝ ∙ a)ᗮ) 1) (u v : ℝ) :
    IntervalIntegrable (fun ψ : ℝ =>
      T.indicator (1 : sphere (0 : E d) 1 → ℝ) (geodPolar a ha (ξ, ψ)) * Real.sin ψ ^ (d - 2))
      volume u v :=
  (intervalIntegrable_const (c := (1 : ℝ))).mono_fun
    (aux_mc_measurable_integrand ha hT ξ).aestronglyMeasurable
    (Eventually.of_forall fun ψ => by
      simp only [Real.norm_eq_abs, abs_one, abs_mul]
      exact aux_mc_mul_le_one (aux_mc_abs_indicator_le T _) (abs_nonneg _)
        (aux_mc_abs_sin_pow_le ψ _))

/-- **Pointwise cap-shift bound.** Along each ray from `a`, replacing `cap(a, x)` by `cap(q, x)`
changes the ray integral by at most `2∠(a, q)/Z_d`: by the triangle inequality for angles the
two caps can differ on the ray only for `ψ ∈ [x − ∠(a,q), x + ∠(a,q)]`. -/
private lemma aux_mc_ray_sub_le {a : E d} (ha : ‖a‖ = 1) (q : E d)
    {S : Set (sphere (0 : E d) 1)} (hS : MeasurableSet S) (x : ℝ) (ξ : sphere (0 : (ℝ ∙ a)ᗮ) 1) :
    |aux_mc_ray a ha (S ∩ cap q x) ξ - aux_mc_ray a ha (S ∩ cap a x) ξ| ≤
      2 * angle a q / ∫ t in (0 : ℝ)..π, Real.sin t ^ (d - 2) := by
  have hZ := integral_sin_pow_pos d
  set α := angle a q with hα
  have hα0 : 0 ≤ α := angle_nonneg _ _
  set g : Set (sphere (0 : E d) 1) → ℝ → ℝ := fun e ψ =>
    e.indicator (1 : sphere (0 : E d) 1 → ℝ) (geodPolar a ha (ξ, ψ)) * Real.sin ψ ^ (d - 2)
    with hg
  have hi : ∀ e : E d, IntervalIntegrable (g (S ∩ cap e x)) volume 0 π := fun e =>
    aux_mc_intervalIntegrable ha (aux_mc_meas_inter hS e x) ξ 0 π
  unfold aux_mc_ray
  rw [integral_angleLaw, integral_angleLaw, ← sub_div, abs_div, abs_of_pos hZ]
  refine div_le_div_of_nonneg_right ?_ hZ.le
  rw [← intervalIntegral.integral_sub (hi q) (hi a)]
  -- the integrand vanishes off `[x − α, x + α]` and is bounded by `1` on it
  have hpt : ∀ ψ ∈ Icc (0 : ℝ) π, |g (S ∩ cap q x) ψ - g (S ∩ cap a x) ψ| ≤
      (Icc (x - α) (x + α)).indicator (fun _ => (1 : ℝ)) ψ := by
    intro ψ hψ
    set u := geodPolar a ha (ξ, ψ)
    have hua : angle (u : E d) a = ψ := by
      simp only [u, coe_geodPolar]
      exact angle_geod_left ha (aux_mc_norm_coe a ξ) (inner_orthogonal_singleton (ξ : (ℝ ∙ a)ᗮ))
        hψ.1 hψ.2
    have ht1 : angle (u : E d) q ≤ ψ + α := by
      have := angle_le_angle_add_angle (u : E d) a q; linarith
    have ht2 : ψ ≤ angle (u : E d) q + α := by
      have := angle_le_angle_add_angle (u : E d) q a; rw [angle_comm q a] at this; linarith
    by_cases hin : ψ ∈ Icc (x - α) (x + α)
    · rw [indicator_of_mem hin]
      simp only [g, ← sub_mul, abs_mul]
      refine aux_mc_mul_le_one ?_ (abs_nonneg _) (aux_mc_abs_sin_pow_le ψ _)
      have h1 := aux_mc_indicator_nonneg (S ∩ cap q x) u
      have h2 := aux_mc_indicator_nonneg (S ∩ cap a x) u
      have h3 := (abs_le.1 (aux_mc_abs_indicator_le (S ∩ cap q x) u)).2
      have h4 := (abs_le.1 (aux_mc_abs_indicator_le (S ∩ cap a x) u)).2
      exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
    · rw [indicator_of_notMem hin]
      have hiff : u ∈ cap q x ↔ u ∈ cap a x := by
        simp only [mem_Icc, not_and_or, not_le] at hin
        change angle (u : E d) q ≤ x ↔ angle (u : E d) a ≤ x
        rw [hua]
        rcases hin with h | h
        · exact ⟨fun _ => by linarith, fun _ => by linarith⟩
        · exact ⟨fun h' => by linarith, fun h' => by linarith⟩
      have heq : u ∈ S ∩ cap q x ↔ u ∈ S ∩ cap a x := and_congr_right' hiff
      simp only [g]
      by_cases hm : u ∈ S ∩ cap a x
      · rw [indicator_of_mem hm, indicator_of_mem (heq.2 hm)]; simp
      · rw [indicator_of_notMem hm, indicator_of_notMem (fun h => hm (heq.1 h))]; simp
  have hind : IntervalIntegrable ((Icc (x - α) (x + α)).indicator (fun _ => (1 : ℝ))) volume 0 π :=
    (intervalIntegrable_const (c := (1 : ℝ))).mono_fun
      ((measurable_const.indicator measurableSet_Icc).aestronglyMeasurable)
      (Eventually.of_forall fun ψ => by
        by_cases h : ψ ∈ Icc (x - α) (x + α) <;> simp [h])
  calc |∫ ψ in (0 : ℝ)..π, (g (S ∩ cap q x) ψ - g (S ∩ cap a x) ψ)|
      ≤ ∫ ψ in (0 : ℝ)..π, |g (S ∩ cap q x) ψ - g (S ∩ cap a x) ψ| :=
        intervalIntegral.abs_integral_le_integral_abs Real.pi_pos.le
    _ ≤ ∫ ψ in (0 : ℝ)..π, (Icc (x - α) (x + α)).indicator (fun _ => (1 : ℝ)) ψ :=
        intervalIntegral.integral_mono_on Real.pi_pos.le ((hi q).sub (hi a)).abs hind hpt
    _ = volume.real (Icc (x - α) (x + α) ∩ Ioc 0 π) := by
        rw [intervalIntegral.integral_of_le Real.pi_pos.le, integral_indicator_const _
          measurableSet_Icc, smul_eq_mul, mul_one, measureReal_restrict_apply measurableSet_Icc]
    _ ≤ volume.real (Icc (x - α) (x + α)) :=
        measureReal_mono inter_subset_left (by simp)
    _ = 2 * α := by rw [Real.volume_real_Icc_of_le (by linarith)]; ring

/-! ### Statement 1: the cap-shift bound -/

/-- **Cap-shift bound** (statement 1 of the module docstring): for any measurable `S` and any
radius `x`, moving the centre of the cap from `p` to `q` changes `ω(S ∩ cap(·, x))` by at most
`2∠(p, q)/Z_d`, uniformly in `S`. -/
theorem abs_measureReal_inter_cap_sub_le (hd : 2 ≤ d) {p : E d} (hp : ‖p‖ = 1) (q : E d)
    {S : Set (sphere (0 : E d) 1)} (hS : MeasurableSet S) (x : ℝ) :
    |(omega d).real (S ∩ cap q x) - (omega d).real (S ∩ cap p x)| ≤
      2 * angle p q / ∫ t in (0 : ℝ)..π, Real.sin t ^ (d - 2) := by
  have := aux_mc_nontrivial hd hp
  rw [aux_mc_measureReal_eq hd hp (aux_mc_meas_inter hS q x),
    aux_mc_measureReal_eq hd hp (aux_mc_meas_inter hS p x),
    ← integral_sub (aux_mc_ray_integrable hp (aux_mc_meas_inter hS q x))
      (aux_mc_ray_integrable hp (aux_mc_meas_inter hS p x))]
  have h := norm_integral_le_of_norm_le_const (μ := omegaOf (ℝ ∙ p)ᗮ)
    (f := fun ξ => aux_mc_ray p hp (S ∩ cap q x) ξ - aux_mc_ray p hp (S ∩ cap p x) ξ)
    (Eventually.of_forall fun ξ => by
      rw [Real.norm_eq_abs]; exact aux_mc_ray_sub_le hp q hS x ξ)
  rw [probReal_univ, mul_one, Real.norm_eq_abs] at h
  exact h

/-- The cap-shift bound in chord form: `|ω(S ∩ cap(q, x)) − ω(S ∩ cap(p, x))| ≤ π‖p − q‖/Z_d`. -/
theorem abs_measureReal_inter_cap_sub_le_norm (hd : 2 ≤ d) {p q : E d} (hp : ‖p‖ = 1)
    (hq : ‖q‖ = 1) {S : Set (sphere (0 : E d) 1)} (hS : MeasurableSet S) (x : ℝ) :
    |(omega d).real (S ∩ cap q x) - (omega d).real (S ∩ cap p x)| ≤
      π / (∫ t in (0 : ℝ)..π, Real.sin t ^ (d - 2)) * ‖p - q‖ := by
  have hZ := integral_sin_pow_pos d
  refine (abs_measureReal_inter_cap_sub_le hd hp q hS x).trans ?_
  have h := angle_le_pi_div_two_mul_norm_sub hp hq
  rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hZ]
  linarith

/-! ### The exit angle -/

private lemma aux_mc_exitAngle_zero {lam x : ℝ} (hx0 : 0 ≤ x) (hxπ : x ≤ π) :
    exitAngle lam x 0 = x := by
  simp [exitAngle, Real.arccos_cos hx0 hxπ]

private lemma aux_mc_cos_ne_neg_one {x : ℝ} (hx0 : 0 < x) (hxπ : x < π) : Real.cos x ≠ -1 := by
  have := Real.cos_lt_cos_of_nonneg_of_le_pi hx0.le le_rfl hxπ
  rw [Real.cos_pi] at this; exact this.ne'

private lemma aux_mc_cos_ne_one {x : ℝ} (hx0 : 0 < x) (hxπ : x < π) : Real.cos x ≠ 1 := by
  have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hxπ.le hx0
  rw [Real.cos_zero] at this; exact this.ne

private lemma aux_mc_θ_hasDerivAt (lam : ℝ) :
    HasDerivAt (fun t => Real.arctan (lam * Real.tan t)) lam 0 := by
  have h := (Real.hasDerivAt_arctan (lam * Real.tan 0)).comp (0 : ℝ)
    ((Real.hasDerivAt_tan (by simp : Real.cos 0 ≠ 0)).const_mul lam)
  simpa [Function.comp_def] using h

private lemma aux_mc_R_hasDerivAt (lam : ℝ) :
    HasDerivAt (fun t => √(Real.cos t ^ 2 + lam ^ 2 * Real.sin t ^ 2)) 0 0 := by
  have h1 : HasDerivAt (fun t => Real.cos t ^ 2 + lam ^ 2 * Real.sin t ^ 2) 0 0 :=
    (((Real.hasDerivAt_cos 0).pow 2).add
      (((Real.hasDerivAt_sin 0).pow 2).const_mul (lam ^ 2))).congr_deriv (by simp)
  exact (h1.sqrt (by simp)).congr_deriv (by simp)

private lemma aux_mc_β_hasDerivAt (lam : ℝ) {x : ℝ} (hx0 : 0 < x) (hxπ : x < π) :
    HasDerivAt (fun t => Real.arccos (Real.cos x / √(Real.cos t ^ 2 + lam ^ 2 * Real.sin t ^ 2)))
      0 0 := by
  have hR0 : √(Real.cos 0 ^ 2 + lam ^ 2 * Real.sin 0 ^ 2) = 1 := by simp
  have hq := (hasDerivAt_const (0 : ℝ) (Real.cos x)).div (aux_mc_R_hasDerivAt lam)
    (by rw [hR0]; exact one_ne_zero)
  have h := (Real.hasDerivAt_arccos (x := Real.cos x / √(Real.cos 0 ^ 2 + lam ^ 2 * Real.sin 0 ^ 2))
    (by rw [hR0, div_one]; exact aux_mc_cos_ne_neg_one hx0 hxπ)
    (by rw [hR0, div_one]; exact aux_mc_cos_ne_one hx0 hxπ)).comp (0 : ℝ) hq
  simpa [Function.comp_def] using h

/-- `t ↦ exitAngle λ x t` has derivative `λ` at `0`. -/
theorem hasDerivAt_exitAngle (lam : ℝ) {x : ℝ} (hx0 : 0 < x) (hxπ : x < π) :
    HasDerivAt (exitAngle lam x) lam 0 := by
  have h : HasDerivAt (exitAngle lam x) (lam + 0) 0 :=
    (aux_mc_θ_hasDerivAt lam).add (aux_mc_β_hasDerivAt lam hx0 hxπ)
  rwa [add_zero] at h

/-- The conditions under which the rotated cap meets the ray in exactly `[0, exitAngle]`. -/
private def aux_mc_good (lam x t : ℝ) : Prop :=
  0 < Real.cos t ∧
    |Real.arctan (lam * Real.tan t)| <
      Real.arccos (Real.cos x / √(Real.cos t ^ 2 + lam ^ 2 * Real.sin t ^ 2)) ∧
    Real.arccos (Real.cos x / √(Real.cos t ^ 2 + lam ^ 2 * Real.sin t ^ 2)) +
      |Real.arctan (lam * Real.tan t)| < π ∧
    -1 ≤ Real.cos x / √(Real.cos t ^ 2 + lam ^ 2 * Real.sin t ^ 2) ∧
    Real.cos x / √(Real.cos t ^ 2 + lam ^ 2 * Real.sin t ^ 2) ≤ 1

private lemma aux_mc_eventually_good (lam : ℝ) {x : ℝ} (hx0 : 0 < x) (hxπ : x < π) :
    ∀ᶠ t in 𝓝 (0 : ℝ), aux_mc_good lam x t := by
  have hθc := (aux_mc_θ_hasDerivAt lam).continuousAt
  have hβc := (aux_mc_β_hasDerivAt lam hx0 hxπ).continuousAt
  have hRc := (aux_mc_R_hasDerivAt lam).continuousAt
  have hR0 : √(Real.cos 0 ^ 2 + lam ^ 2 * Real.sin 0 ^ 2) = 1 := by simp
  have hqc : ContinuousAt
      (fun t => Real.cos x / √(Real.cos t ^ 2 + lam ^ 2 * Real.sin t ^ 2)) 0 :=
    continuousAt_const.div hRc (by rw [hR0]; exact one_ne_zero)
  have hθ0 : Real.arctan (lam * Real.tan 0) = 0 := by simp
  have hβ0 : Real.arccos (Real.cos x / √(Real.cos 0 ^ 2 + lam ^ 2 * Real.sin 0 ^ 2)) = x := by
    rw [hR0, div_one, Real.arccos_cos hx0.le hxπ.le]
  have hq0 : Real.cos x / √(Real.cos 0 ^ 2 + lam ^ 2 * Real.sin 0 ^ 2) = Real.cos x := by
    rw [hR0, div_one]
  have hcm1 : -1 < Real.cos x := lt_of_le_of_ne (Real.neg_one_le_cos x)
    (aux_mc_cos_ne_neg_one hx0 hxπ).symm
  have hc1 : Real.cos x < 1 := lt_of_le_of_ne (Real.cos_le_one x) (aux_mc_cos_ne_one hx0 hxπ)
  have e1 : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < Real.cos t :=
    continuousAt_const.eventually_lt Real.continuous_cos.continuousAt (by simp)
  have e2 : ∀ᶠ t in 𝓝 (0 : ℝ), |Real.arctan (lam * Real.tan t)| <
      Real.arccos (Real.cos x / √(Real.cos t ^ 2 + lam ^ 2 * Real.sin t ^ 2)) :=
    hθc.abs.eventually_lt hβc (by simp only [hθ0, hβ0, abs_zero]; exact hx0)
  have e3 : ∀ᶠ t in 𝓝 (0 : ℝ),
      Real.arccos (Real.cos x / √(Real.cos t ^ 2 + lam ^ 2 * Real.sin t ^ 2)) +
        |Real.arctan (lam * Real.tan t)| < π :=
    (hβc.add hθc.abs).eventually_lt continuousAt_const
      (by simp only [Pi.add_apply, hθ0, hβ0, abs_zero, add_zero]; exact hxπ)
  have e4 : ∀ᶠ t in 𝓝 (0 : ℝ), -1 < Real.cos x / √(Real.cos t ^ 2 + lam ^ 2 * Real.sin t ^ 2) :=
    continuousAt_const.eventually_lt hqc (by simp only [hq0]; exact hcm1)
  have e5 : ∀ᶠ t in 𝓝 (0 : ℝ), Real.cos x / √(Real.cos t ^ 2 + lam ^ 2 * Real.sin t ^ 2) < 1 :=
    hqc.eventually_lt continuousAt_const (by simp only [hq0]; exact hc1)
  filter_upwards [e1, e2, e3, e4, e5] with t h1 h2 h3 h4 h5
  exact ⟨h1, h2, h3, h4.le, h5.le⟩

/-- **The rotated cap meets each ray in `[0, exitAngle]`.** For `ψ ∈ [0, π]`, under
`aux_mc_good`: `cos x ≤ cos ψ cos t + sin ψ sin t λ ↔ ψ ≤ exitAngle λ x t`. Proof: with
`θ = arctan(λ tan t)` and `R = (cos²t + λ² sin²t)^{1/2}` one has `cos t = R cos θ`,
`λ sin t = R sin θ`, so the left side is `cos(ψ − θ) ≥ cos x / R = cos β`. -/
private lemma aux_mc_mem_iff {lam x t ψ : ℝ} (hg : aux_mc_good lam x t) (hψ0 : 0 ≤ ψ)
    (hψπ : ψ ≤ π) :
    Real.cos x ≤ Real.cos ψ * Real.cos t + Real.sin ψ * (Real.sin t * lam) ↔
      ψ ≤ exitAngle lam x t := by
  obtain ⟨hcos, hθβ, hβπ, hq1, hq2⟩ := hg
  set θ := Real.arctan (lam * Real.tan t) with hθ
  set R := √(Real.cos t ^ 2 + lam ^ 2 * Real.sin t ^ 2) with hR
  set β := Real.arccos (Real.cos x / R) with hβ
  set W := √(1 + (lam * Real.tan t) ^ 2) with hW
  have hW0 : 0 < W := Real.sqrt_pos.2 (by positivity)
  have hRW : R = Real.cos t * W := by
    rw [hR, hW, ← Real.sqrt_sq hcos.le, ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hcos.le]
    congr 1
    rw [Real.tan_eq_sin_div_cos]
    field_simp
  have hR0 : 0 < R := by rw [hRW]; positivity
  have hcosθ : Real.cos θ = 1 / W := by rw [hθ, Real.cos_arctan]
  have hsinθ : Real.sin θ = lam * Real.tan t / W := by rw [hθ, Real.sin_arctan]
  have key : Real.cos ψ * Real.cos t + Real.sin ψ * (Real.sin t * lam) = R * Real.cos (ψ - θ) := by
    rw [Real.cos_sub, hcosθ, hsinθ, hRW, Real.tan_eq_sin_div_cos]
    field_simp
  have hcβ : Real.cos β = Real.cos x / R := Real.cos_arccos hq1 hq2
  have hβ0 : 0 ≤ β := Real.arccos_nonneg _
  have hβπ' : β ≤ π := Real.arccos_le_pi _
  have hθa := le_abs_self θ
  have hθb := neg_abs_le θ
  rw [key, ← div_le_iff₀' hR0, ← hcβ]
  change Real.cos β ≤ Real.cos (ψ - θ) ↔ ψ ≤ θ + β
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    rcases le_or_gt (ψ - θ) π with hφ | hφ
    · have := Real.cos_lt_cos_of_nonneg_of_le_pi hβ0 hφ (by linarith)
      linarith
    · have h2 : Real.cos (ψ - θ) = Real.cos (2 * π - (ψ - θ)) := (Real.cos_two_pi_sub _).symm
      have := Real.cos_lt_cos_of_nonneg_of_le_pi hβ0 (by linarith : 2 * π - (ψ - θ) ≤ π)
        (by linarith : β < 2 * π - (ψ - θ))
      linarith
  · intro h
    have habs : |ψ - θ| ≤ β := abs_le.2 ⟨by linarith, by linarith⟩
    rw [← Real.cos_abs (ψ - θ)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hβπ' habs

private lemma aux_mc_exitAngle_mem {lam x t : ℝ} (hg : aux_mc_good lam x t) :
    0 < exitAngle lam x t ∧ exitAngle lam x t < π := by
  obtain ⟨-, hθβ, hβπ, -, -⟩ := hg
  have h1 := le_abs_self (Real.arctan (lam * Real.tan t))
  have h2 := neg_abs_le (Real.arctan (lam * Real.tan t))
  unfold exitAngle
  constructor <;> linarith

/-! ### The derivative along one ray -/

/-- **The ray integral of `S ∩ cap(a_t, x)` is the integral of `S`'s ray integrand up to the
exit angle**, for `t` with `aux_mc_good`. -/
private lemma aux_mc_ray_eq {a b : E d} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫ = 0)
    {x : ℝ} (hx0 : 0 ≤ x) (hxπ : x ≤ π) {S : Set (sphere (0 : E d) 1)} (hS : MeasurableSet S)
    (ξ : sphere (0 : (ℝ ∙ a)ᗮ) 1) {t : ℝ}
    (hg : aux_mc_good ⟪((ξ : (ℝ ∙ a)ᗮ) : E d), b⟫ x t) :
    aux_mc_ray a ha (S ∩ cap (geod a b t) x) ξ =
      (∫ ψ in (0 : ℝ)..exitAngle ⟪((ξ : (ℝ ∙ a)ᗮ) : E d), b⟫ x t,
        S.indicator (1 : sphere (0 : E d) 1 → ℝ) (geodPolar a ha (ξ, ψ)) * Real.sin ψ ^ (d - 2)) /
        ∫ t in (0 : ℝ)..π, Real.sin t ^ (d - 2) := by
  set lam := ⟪((ξ : (ℝ ∙ a)ᗮ) : E d), b⟫
  set ρ := exitAngle lam x t
  obtain ⟨hρ0, hρπ⟩ := aux_mc_exitAngle_mem hg
  unfold aux_mc_ray
  rw [integral_angleLaw]
  congr 1
  set g : ℝ → ℝ := fun ψ => (S ∩ cap (geod a b t) x).indicator (1 : sphere (0 : E d) 1 → ℝ)
    (geodPolar a ha (ξ, ψ)) * Real.sin ψ ^ (d - 2)
  have hmem : ∀ ψ ∈ Icc (0 : ℝ) π, (geodPolar a ha (ξ, ψ) ∈ cap (geod a b t) x ↔ ψ ≤ ρ) := by
    intro ψ hψ
    change angle (geod a ((ξ : (ℝ ∙ a)ᗮ) : E d) ψ) (geod a b t) ≤ x ↔ ψ ≤ ρ
    rw [aux_mc_angle_le_iff (norm_geod ha (aux_mc_norm_coe a ξ)
      (inner_orthogonal_singleton (ξ : (ℝ ∙ a)ᗮ)) ψ) (norm_geod ha hb hab t) hx0 hxπ,
      inner_geod_geod_of_orthogonal ha (inner_orthogonal_singleton (ξ : (ℝ ∙ a)ᗮ)) hab]
    exact aux_mc_mem_iff hg hψ.1 hψ.2
  have hgi : ∀ u v : ℝ, IntervalIntegrable g volume u v := fun u v =>
    aux_mc_intervalIntegrable ha (aux_mc_meas_inter hS _ x) ξ u v
  change ∫ ψ in (0 : ℝ)..π, g ψ = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hgi 0 ρ) (hgi ρ π)]
  have h1 : ∫ ψ in (0 : ℝ)..ρ, g ψ = ∫ ψ in (0 : ℝ)..ρ,
      S.indicator (1 : sphere (0 : E d) 1 → ℝ) (geodPolar a ha (ξ, ψ)) * Real.sin ψ ^ (d - 2) := by
    refine intervalIntegral.integral_congr fun ψ hψ => ?_
    rw [uIcc_of_le hρ0.le] at hψ
    have hc := (hmem ψ ⟨hψ.1, hψ.2.trans hρπ.le⟩).2 hψ.2
    simp only [g, inter_indicator_one, Pi.mul_apply, indicator_of_mem hc, Pi.one_apply, mul_one]
  have h2 : ∫ ψ in ρ..π, g ψ = 0 := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℝ)) ?_,
      intervalIntegral.integral_zero]
    refine Eventually.of_forall fun ψ hψ => ?_
    rw [uIoc_of_le hρπ.le] at hψ
    have hc : geodPolar a ha (ξ, ψ) ∉ cap (geod a b t) x := fun h =>
      absurd ((hmem ψ ⟨hρ0.le.trans hψ.1.le, hψ.2⟩).1 h) (not_le.2 hψ.1)
    simp only [g, inter_indicator_one, Pi.mul_apply, indicator_of_notMem hc, mul_zero, zero_mul]
  rw [h1, h2, add_zero]

/-- **The derivative along one ray**: if `geodPolar a ha (ξ, x)` is not on the frontier of `S`,
the ray integral of `S ∩ cap(a_t, x)` has derivative `1_S(geod a ξ x) sin^{d−2}x ⟨ξ, b⟩ / Z_d`
at `t = 0` (FTC at the exit angle, chained with `hasDerivAt_exitAngle`). -/
private lemma aux_mc_ray_hasDerivAt {a b : E d} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hab : ⟪a, b⟫ = 0) {x : ℝ} (hx0 : 0 < x) (hxπ : x < π) {S : Set (sphere (0 : E d) 1)}
    (hS : MeasurableSet S) {ξ : sphere (0 : (ℝ ∙ a)ᗮ) 1}
    (hξ : geodPolar a ha (ξ, x) ∉ frontier S) :
    HasDerivAt (fun t => aux_mc_ray a ha (S ∩ cap (geod a b t) x) ξ)
      (S.indicator (1 : sphere (0 : E d) 1 → ℝ) (geodPolar a ha (ξ, x)) *
        Real.sin x ^ (d - 2) * ⟪((ξ : (ℝ ∙ a)ᗮ) : E d), b⟫ /
          ∫ t in (0 : ℝ)..π, Real.sin t ^ (d - 2)) 0 := by
  set lam := ⟪((ξ : (ℝ ∙ a)ᗮ) : E d), b⟫
  set f : ℝ → ℝ := fun ψ =>
    S.indicator (1 : sphere (0 : E d) 1 → ℝ) (geodPolar a ha (ξ, ψ)) * Real.sin ψ ^ (d - 2)
    with hf
  have hfm : Measurable f := aux_mc_measurable_integrand ha hS ξ
  have hfc : ContinuousAt f x := by
    have h1 : ContinuousAt (S.indicator (1 : sphere (0 : E d) 1 → ℝ)) (geodPolar a ha (ξ, x)) :=
      continuous_one.continuousOn.continuousAt_indicator hξ
    have h2 : Continuous fun ψ : ℝ => geodPolar a ha (ξ, ψ) :=
      (continuous_geodPolar ha).comp (continuous_const.prodMk continuous_id)
    exact (ContinuousAt.comp (f := fun ψ : ℝ => geodPolar a ha (ξ, ψ)) (x := x) h1
      h2.continuousAt).mul ((Real.continuous_sin.pow _).continuousAt)
  have hF : HasDerivAt (fun r => ∫ ψ in (0 : ℝ)..r, f ψ) (f x) x :=
    intervalIntegral.integral_hasDerivAt_right
      (aux_mc_intervalIntegrable ha hS ξ 0 x) hfm.stronglyMeasurable.stronglyMeasurableAtFilter hfc
  have hρ := hasDerivAt_exitAngle lam hx0 hxπ
  have hF' : HasDerivAt (fun r => ∫ ψ in (0 : ℝ)..r, f ψ) (f x) (exitAngle lam x 0) := by
    rw [aux_mc_exitAngle_zero hx0.le hxπ.le]; exact hF
  have hcomp := (hF'.comp (0 : ℝ) hρ).div_const (∫ t in (0 : ℝ)..π, Real.sin t ^ (d - 2))
  have hev : (fun t => aux_mc_ray a ha (S ∩ cap (geod a b t) x) ξ) =ᶠ[𝓝 0]
      fun t => ((fun r => ∫ ψ in (0 : ℝ)..r, f ψ) ∘ exitAngle lam x) t /
        ∫ t in (0 : ℝ)..π, Real.sin t ^ (d - 2) := by
    filter_upwards [aux_mc_eventually_good lam hx0 hxπ] with t ht
    exact aux_mc_ray_eq ha hb hab hx0.le hxπ.le hS ξ ht
  exact hcomp.congr_of_eventuallyEq hev

/-! ### Statement 2: the rotation derivative -/

/-- **The moving-cap derivative, rotation form** (statement 2 of the module docstring). Rotate the
centre `a` towards a unit `b ⊥ a`, `a_t = cos t · a + sin t · b`. If `S` is measurable and its
frontier meets the boundary sphere `{cos x · a + sin x · ξ : ξ ∈ S_a}` in an `s`-null set, then
`d/dt ω(S ∩ cap(a_t, x))|_{t=0} = (sin^{d−2}x / Z_d) ∫_{S_a} 1_S(cos x · a + sin x · ξ) ⟨ξ, b⟩ ds`.
-/
theorem hasDerivAt_measureReal_inter_cap_geod (hd : 2 ≤ d) {a b : E d} (ha : ‖a‖ = 1)
    (hb : ‖b‖ = 1) (hab : ⟪a, b⟫ = 0) {x : ℝ} (hx0 : 0 < x) (hxπ : x < π)
    {S : Set (sphere (0 : E d) 1)} (hS : MeasurableSet S)
    (hfr : ∀ᵐ ξ ∂(omegaOf (ℝ ∙ a)ᗮ), geodPolar a ha (ξ, x) ∉ frontier S) :
    HasDerivAt (fun t => (omega d).real (S ∩ cap (geod a b t) x))
      (Real.sin x ^ (d - 2) / (∫ t in (0 : ℝ)..π, Real.sin t ^ (d - 2)) *
        sectionFlux a ha S x b) 0 := by
  have := aux_mc_nontrivial hd ha
  set Z := ∫ t in (0 : ℝ)..π, Real.sin t ^ (d - 2) with hZdef
  have hZ : 0 < Z := integral_sin_pow_pos d
  set μ := omegaOf (ℝ ∙ a)ᗮ
  set F : ℝ → sphere (0 : (ℝ ∙ a)ᗮ) 1 → ℝ := fun t ξ => aux_mc_ray a ha (S ∩ cap (geod a b t) x) ξ
  set F' : sphere (0 : (ℝ ∙ a)ᗮ) 1 → ℝ := fun ξ =>
    S.indicator (1 : sphere (0 : E d) 1 → ℝ) (geodPolar a ha (ξ, x)) * Real.sin x ^ (d - 2) *
      ⟪((ξ : (ℝ ∙ a)ᗮ) : E d), b⟫ / Z
  have hrep : (fun t => (omega d).real (S ∩ cap (geod a b t) x)) = fun t => ∫ ξ, F t ξ ∂μ :=
    funext fun t => aux_mc_measureReal_eq hd ha (aux_mc_meas_inter hS _ x)
  rw [hrep]
  have hint : ∀ t, Integrable (F t) μ := fun t =>
    aux_mc_ray_integrable ha (aux_mc_meas_inter hS _ x)
  have hinner : Continuous fun ξ : sphere (0 : (ℝ ∙ a)ᗮ) 1 => ⟪((ξ : (ℝ ∙ a)ᗮ) : E d), b⟫ :=
    (continuous_subtype_val.comp continuous_subtype_val).inner continuous_const
  have hF'm : Measurable F' :=
    ((((measurable_one.indicator hS).comp
      ((measurable_geodPolar ha).comp (measurable_id.prodMk measurable_const))).mul
        measurable_const).mul hinner.measurable).div_const _
  have hF'b : ∀ ξ, ‖F' ξ‖ ≤ 1 / Z := by
    intro ξ
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hZ]
    refine div_le_div_of_nonneg_right ?_ hZ.le
    rw [abs_mul, abs_mul]
    have hl : |⟪((ξ : (ℝ ∙ a)ᗮ) : E d), b⟫| ≤ 1 := by
      have := abs_real_inner_le_norm ((ξ : (ℝ ∙ a)ᗮ) : E d) b
      rwa [aux_mc_norm_coe a ξ, hb, one_mul] at this
    exact aux_mc_mul_le_one (aux_mc_mul_le_one (aux_mc_abs_indicator_le S _) (abs_nonneg _)
      (aux_mc_abs_sin_pow_le x _)) (abs_nonneg _) hl
  have hF'int : Integrable F' μ :=
    Integrable.of_bound hF'm.aestronglyMeasurable (1 / Z) (Eventually.of_forall hF'b)
  have hgeod0 : geod a b 0 = a := by simp [geod]
  have hlip : ∀ᵐ ξ ∂μ, ∀ t ∈ ball (0 : ℝ) 1, ‖F t ξ - F 0 ξ‖ ≤ (2 / Z) * ‖t - 0‖ := by
    refine Eventually.of_forall fun ξ t ht => ?_
    rw [mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
    have h := aux_mc_ray_sub_le ha (geod a b t) hS x ξ
    rw [angle_comm, aux_mc_angle_geod_left ha hb hab (ht.le.trans (by linarith [Real.pi_gt_three]))]
      at h
    simp only [F, hgeod0, Real.norm_eq_abs, sub_zero]
    rw [div_mul_eq_mul_div]
    exact h
  have hdiff : ∀ᵐ ξ ∂μ, HasDerivAt (F · ξ) (F' ξ) 0 :=
    hfr.mono fun ξ hξ => aux_mc_ray_hasDerivAt ha hb hab hx0 hxπ hS hξ
  set L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1
  obtain ⟨-, key⟩ := hasFDerivAt_integral_of_dominated_loc_of_lip' (F := F)
    (F' := fun ξ => L (F' ξ)) (bound := fun _ => 2 / Z) (ball_mem_nhds (0 : ℝ) one_pos)
    (fun t _ => (hint t).aestronglyMeasurable) (hint 0)
    (L.continuous.comp_aestronglyMeasurable hF'm.aestronglyMeasurable) hlip (integrable_const _)
    (hdiff.mono fun ξ h => h.hasFDerivAt)
  rw [hasDerivAt_iff_hasFDerivAt]
  have hval : ∫ ξ, F' ξ ∂μ = Real.sin x ^ (d - 2) / Z * sectionFlux a ha S x b := by
    unfold sectionFlux
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    simp only [F']
    ring
  rw [← hval]
  rw [ContinuousLinearMap.integral_comp_comm L hF'int] at key
  exact key

/-! ### Statement 3: an arbitrary differentiable motion of the centre -/

/-- `sectionFlux` is homogeneous in the velocity. -/
theorem sectionFlux_smul (a : E d) (ha : ‖a‖ = 1) (S : Set (sphere (0 : E d) 1)) (x c : ℝ)
    (v : E d) : sectionFlux a ha S x (c • v) = c * sectionFlux a ha S x v := by
  unfold sectionFlux
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only [inner_smul_right]
  ring

/-- `sectionFlux` is additive in the velocity (for measurable `S`). -/
theorem sectionFlux_add (hd : 2 ≤ d) (a : E d) (ha : ‖a‖ = 1) {S : Set (sphere (0 : E d) 1)}
    (hS : MeasurableSet S) (x : ℝ) (v w : E d) :
    sectionFlux a ha S x (v + w) = sectionFlux a ha S x v + sectionFlux a ha S x w := by
  have := aux_mc_nontrivial hd ha
  have hint : ∀ u : E d, Integrable (fun ξ : sphere (0 : (ℝ ∙ a)ᗮ) 1 =>
      S.indicator (1 : sphere (0 : E d) 1 → ℝ) (geodPolar a ha (ξ, x)) *
        ⟪((ξ : (ℝ ∙ a)ᗮ) : E d), u⟫) (omegaOf (ℝ ∙ a)ᗮ) := by
    intro u
    have hinner : Continuous fun ξ : sphere (0 : (ℝ ∙ a)ᗮ) 1 => ⟪((ξ : (ℝ ∙ a)ᗮ) : E d), u⟫ :=
      (continuous_subtype_val.comp continuous_subtype_val).inner continuous_const
    refine Integrable.of_bound (((measurable_one.indicator hS).comp
      ((measurable_geodPolar ha).comp (measurable_id.prodMk measurable_const))).mul
        hinner.measurable).aestronglyMeasurable ‖u‖ (Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hl : |⟪((ξ : (ℝ ∙ a)ᗮ) : E d), u⟫| ≤ ‖u‖ := by
      have := abs_real_inner_le_norm ((ξ : (ℝ ∙ a)ᗮ) : E d) u
      rwa [aux_mc_norm_coe a ξ, one_mul] at this
    calc _ ≤ 1 * ‖u‖ := mul_le_mul (aux_mc_abs_indicator_le S _) hl (abs_nonneg _) zero_le_one
      _ = ‖u‖ := one_mul _
  unfold sectionFlux
  rw [← integral_add (hint v) (hint w)]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only [inner_add_right]
  ring

/-- **The moving-cap derivative for an arbitrary differentiable motion** (statement 3 of the
module docstring). Let `c` be a path on the unit sphere with `c′(t₀) = v`. If the frontier
of the measurable set `S` meets the boundary sphere of `cap(c t₀, x)` in an `s`-null set, then
`d/dt ω(S ∩ cap(c t, x))|_{t₀} = (sin^{d−2}x / Z_d) · sectionFlux (c t₀) S x v`.
Proof: `c` differs from the rotation `t ↦ cos(‖v‖(t − t₀)) c t₀ + sin(‖v‖(t − t₀)) v/‖v‖` by
`o(t − t₀)`, and the cap-shift bound turns that into an `o(t − t₀)` change of the measure. -/
theorem hasDerivAt_measureReal_inter_cap (hd : 2 ≤ d) {c : ℝ → E d} {v : E d} {t₀ : ℝ}
    (hc : ∀ t, ‖c t‖ = 1) (hcv : HasDerivAt c v t₀) {x : ℝ} (hx0 : 0 < x) (hxπ : x < π)
    {S : Set (sphere (0 : E d) 1)} (hS : MeasurableSet S)
    (hfr : ∀ᵐ ξ ∂(omegaOf (ℝ ∙ c t₀)ᗮ), geodPolar (c t₀) (hc t₀) (ξ, x) ∉ frontier S) :
    HasDerivAt (fun t => (omega d).real (S ∩ cap (c t) x))
      (Real.sin x ^ (d - 2) / (∫ t in (0 : ℝ)..π, Real.sin t ^ (d - 2)) *
        sectionFlux (c t₀) (hc t₀) S x v) t₀ := by
  have := aux_mc_nontrivial hd (hc t₀)
  set Z := ∫ t in (0 : ℝ)..π, Real.sin t ^ (d - 2) with hZdef
  have hZ : 0 < Z := integral_sin_pow_pos d
  have ha : ‖c t₀‖ = 1 := hc t₀
  -- the velocity is tangent: `⟨c t₀, v⟩ = 0`
  have hav : ⟪c t₀, v⟫ = 0 := by
    have h1 := hcv.inner ℝ hcv
    have h2 : (fun t => ⟪c t, c t⟫) = fun _ => (1 : ℝ) :=
      funext fun t => by rw [real_inner_self_eq_norm_sq, hc t, one_pow]
    rw [h2] at h1
    have := h1.unique (hasDerivAt_const t₀ (1 : ℝ))
    have h3 : ⟪v, c t₀⟫ = ⟪c t₀, v⟫ := real_inner_comm _ _
    linarith
  -- a unit direction `b ⊥ c t₀` with `v = ‖v‖ b`
  obtain ⟨b, hb, hab, hvb⟩ : ∃ b : E d, ‖b‖ = 1 ∧ ⟪c t₀, b⟫ = 0 ∧ v = ‖v‖ • b := by
    by_cases hv : v = 0
    · obtain ⟨w, hw⟩ := exists_norm_eq (ℝ ∙ c t₀)ᗮ zero_le_one
      exact ⟨w, by rw [Submodule.norm_coe]; exact hw, inner_orthogonal_singleton w,
        by simp [hv]⟩
    · have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
      refine ⟨‖v‖⁻¹ • v, ?_, ?_, ?_⟩
      · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
      · rw [inner_smul_right, hav, mul_zero]
      · rw [smul_smul, mul_inv_cancel₀ hn, one_smul]
  -- the comparison rotation
  set γ : ℝ → E d := fun t => geod (c t₀) b (‖v‖ * (t - t₀)) with hγdef
  have hl : HasDerivAt (fun t : ℝ => ‖v‖ * (t - t₀)) ‖v‖ t₀ := by
    simpa using ((hasDerivAt_id t₀).sub_const t₀).const_mul ‖v‖
  have hl0 : ‖v‖ * (t₀ - t₀) = 0 := by ring
  have hγ : HasDerivAt γ v t₀ := by
    have h1 := ((Real.hasDerivAt_cos _).comp t₀ hl).smul_const (c t₀)
    have h2 := ((Real.hasDerivAt_sin _).comp t₀ hl).smul_const b
    have h3 := h1.add h2
    rw [hl0, Real.sin_zero, Real.cos_zero, neg_zero, zero_mul, zero_smul, zero_add, one_mul,
      ← hvb] at h3
    exact h3
  have hγ0 : γ t₀ = c t₀ := by simp [γ, geod]
  -- the measure along the rotation
  have hM1 := hasDerivAt_measureReal_inter_cap_geod hd ha hb hab hx0 hxπ hS hfr
  have hM1' : HasDerivAt (fun s => (omega d).real (S ∩ cap (geod (c t₀) b s) x))
      (Real.sin x ^ (d - 2) / Z * sectionFlux (c t₀) ha S x b) (‖v‖ * (t₀ - t₀)) := by
    rw [hl0]; exact hM1
  have hΦγ := hM1'.comp t₀ hl
  -- the difference of the two motions is `o(t − t₀)`
  have hdiff : HasDerivAt (fun t => (omega d).real (S ∩ cap (c t) x) -
      (omega d).real (S ∩ cap (γ t) x)) 0 t₀ := by
    have hcγ : HasDerivAt (fun t => c t - γ t) 0 t₀ := (hcv.sub hγ).congr_deriv (sub_self v)
    rw [hasDerivAt_iff_isLittleO] at hcγ ⊢
    refine Asymptotics.IsBigO.trans_isLittleO ?_ hcγ
    refine Asymptotics.IsBigO.of_bound (π / Z) (Eventually.of_forall fun t => ?_)
    have h := abs_measureReal_inter_cap_sub_le_norm hd (norm_geod ha hb hab (‖v‖ * (t - t₀)))
      (hc t) hS x
    simp only [hγ0, sub_self, smul_zero, sub_zero, Real.norm_eq_abs]
    rw [norm_sub_rev]
    exact h
  have hsum := hΦγ.add hdiff
  have hfun : (fun t => (omega d).real (S ∩ cap (c t) x)) =
      fun t => ((fun s => (omega d).real (S ∩ cap (geod (c t₀) b s) x)) ∘
        fun t : ℝ => ‖v‖ * (t - t₀)) t +
        ((omega d).real (S ∩ cap (c t) x) - (omega d).real (S ∩ cap (γ t) x)) := by
    funext t; simp [γ]
  rw [hfun]
  convert hsum using 1
  have hfl : sectionFlux (c t₀) ha S x v = ‖v‖ * sectionFlux (c t₀) ha S x b := by
    conv_lhs => rw [hvb]
    exact sectionFlux_smul _ _ _ _ _ _
  rw [hfl]
  ring

/-! ### Statement 4: Boolean combinations of caps satisfy the frontier hypothesis -/

open Classical in
/-- `capCombo` is measurable. -/
theorem measurableSet_capCombo {k : ℕ} (y : Fin k → E d) (r : Fin k → ℝ)
    (Λ : (Fin k → Bool) → Bool) : MeasurableSet (capCombo y r Λ) := by
  have hm : ∀ m, Measurable fun u : sphere (0 : E d) 1 => decide (u ∈ cap (y m) (r m)) := by
    intro m
    refine measurable_to_bool ?_
    have : (fun u : sphere (0 : E d) 1 => decide (u ∈ cap (y m) (r m))) ⁻¹' {true} =
        cap (y m) (r m) := by ext u; simp
    rw [this]; exact (isClosed_cap _ _).measurableSet
  have hv : Measurable fun u : sphere (0 : E d) 1 => fun m => decide (u ∈ cap (y m) (r m)) :=
    measurable_pi_iff.2 hm
  exact hv (Set.to_countable {v : Fin k → Bool | Λ v = true}).measurableSet

open Classical in
/-- The frontier of a Boolean combination of caps lies in the union of the cap boundaries. -/
theorem frontier_capCombo_subset {k : ℕ} {y : Fin k → E d} (hy : ∀ m, y m ≠ 0)
    (r : Fin k → ℝ) (Λ : (Fin k → Bool) → Bool) :
    frontier (capCombo y r Λ) ⊆
      ⋃ m, {u : sphere (0 : E d) 1 | angle (u : E d) (y m) = r m} := by
  intro u hu
  by_contra hcon
  simp only [mem_iUnion, mem_ofPred_eq, not_exists] at hcon
  have hu0 : (u : E d) ≠ 0 := by
    intro h
    have := norm_eq_of_mem_sphere u
    rw [h, norm_zero] at this
    exact zero_ne_one this
  have hloc : ∀ᶠ v in 𝓝 u, ∀ m, (v ∈ cap (y m) (r m) ↔ u ∈ cap (y m) (r m)) := by
    rw [eventually_all]
    intro m
    have hcont : ContinuousAt (fun v : sphere (0 : E d) 1 => angle (v : E d) (y m)) u :=
      (continuousAt_angle (x := ((u : E d), y m)) hu0 (hy m)).comp
        (f := fun v : sphere (0 : E d) 1 => ((v : E d), y m))
        (continuous_subtype_val.prodMk continuous_const).continuousAt
    rcases lt_or_gt_of_ne (hcon m) with hlt | hgt
    · filter_upwards [hcont.eventually_lt continuousAt_const hlt] with v hv
      exact ⟨fun _ => hlt.le, fun _ => hv.le⟩
    · filter_upwards [continuousAt_const.eventually_lt hcont hgt] with v hv
      exact ⟨fun h => absurd h (not_le.2 hv), fun h => absurd h (not_le.2 hgt)⟩
  have hS : ∀ᶠ v in 𝓝 u, (v ∈ capCombo y r Λ ↔ u ∈ capCombo y r Λ) := by
    filter_upwards [hloc] with v hv
    have : (fun m => decide (v ∈ cap (y m) (r m))) = fun m => decide (u ∈ cap (y m) (r m)) :=
      funext fun m => decide_eq_decide.2 (hv m)
    simp only [capCombo, mem_ofPred_eq, this]
  by_cases hmem : u ∈ capCombo y r Λ
  · exact hu.2 (mem_interior_iff_mem_nhds.2 (hS.mono fun v hv => hv.2 hmem))
  · have : u ∈ interior (capCombo y r Λ)ᶜ :=
      mem_interior_iff_mem_nhds.2 (hS.mono fun v hv h => hmem (hv.1 h))
    rw [interior_compl] at this
    exact this hu.1

/-- **Level sets of a linear functional on `S_a` are null** (`d ≥ 3`): for a unit `w′ ∈ a^⊥`,
`s{ξ : ⟨ξ, w′⟩ = κ} = 0`. The set is the boundary `{∠(ξ, w′) = arccos κ}` of a cap of `S_a`,
whose measure `capMeasure (d − 1)` is continuous in the radius (`omegaOf_cap_orthogonal`). -/
theorem omegaOf_orthogonal_inner_eq_null (hd : 3 ≤ d) {a : E d} (ha : ‖a‖ = 1)
    {w' : (ℝ ∙ a)ᗮ} (hw' : ‖w'‖ = 1) (κ : ℝ) :
    omegaOf (ℝ ∙ a)ᗮ {w : sphere (0 : (ℝ ∙ a)ᗮ) 1 | ⟪(w : (ℝ ∙ a)ᗮ), w'⟫ = κ} = 0 := by
  set r := Real.arccos κ
  have hr0 : 0 ≤ r := Real.arccos_nonneg κ
  have hrπ : r ≤ π := Real.arccos_le_pi κ
  set A := {w : sphere (0 : (ℝ ∙ a)ᗮ) 1 | angle (w : (ℝ ∙ a)ᗮ) w' = r}
  have hsub : {w : sphere (0 : (ℝ ∙ a)ᗮ) 1 | ⟪(w : (ℝ ∙ a)ᗮ), w'⟫ = κ} ⊆ A := by
    intro w hw
    simp only [mem_ofPred_eq] at hw
    change angle (w : (ℝ ∙ a)ᗮ) w' = r
    unfold angle
    rw [hw, norm_eq_of_mem_sphere w, hw', one_mul, div_one]
  refine measure_mono_null hsub ?_
  have hang : Measurable fun z : (ℝ ∙ a)ᗮ => angle z w' := by unfold angle; fun_prop
  have hmeas : ∀ ρ : ℝ, MeasurableSet {w : sphere (0 : (ℝ ∙ a)ᗮ) 1 |
      angle (w : (ℝ ∙ a)ᗮ) w' ≤ ρ} :=
    fun ρ => measurableSet_le (hang.comp measurable_subtype_coe) measurable_const
  have hreal : (omegaOf (ℝ ∙ a)ᗮ).real A = 0 := by
    rcases hr0.lt_or_eq with hpos | hzero
    · refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) measureReal_nonneg
      obtain ⟨δ, hδ, hδε⟩ :=
        Metric.continuous_iff.1 (capMeasure_continuous (d := d - 1) (by omega)) r ε hε
      set r' := max 0 (r - δ / 2)
      have hr'0 : 0 ≤ r' := le_max_left _ _
      have hr'lt : r' < r := max_lt hpos (by linarith)
      have hr'ge : r - δ / 2 ≤ r' := le_max_right _ _
      have hsub2 : A ⊆ {w : sphere (0 : (ℝ ∙ a)ᗮ) 1 | angle (w : (ℝ ∙ a)ᗮ) w' ≤ r} \
          {w : sphere (0 : (ℝ ∙ a)ᗮ) 1 | angle (w : (ℝ ∙ a)ᗮ) w' ≤ r'} := by
        intro w hw
        simp only [A, mem_ofPred_eq] at hw
        refine ⟨le_of_eq hw, fun h => ?_⟩
        simp only [mem_ofPred_eq] at h
        linarith
      calc (omegaOf (ℝ ∙ a)ᗮ).real A
          ≤ (omegaOf (ℝ ∙ a)ᗮ).real ({w : sphere (0 : (ℝ ∙ a)ᗮ) 1 |
              angle (w : (ℝ ∙ a)ᗮ) w' ≤ r} \
              {w : sphere (0 : (ℝ ∙ a)ᗮ) 1 | angle (w : (ℝ ∙ a)ᗮ) w' ≤ r'}) :=
            measureReal_mono hsub2
        _ = capMeasure (d - 1) r - capMeasure (d - 1) r' := by
            rw [measureReal_sdiff (show {w : sphere (0 : (ℝ ∙ a)ᗮ) 1 | angle (w : (ℝ ∙ a)ᗮ) w' ≤ r'}
                ⊆ {w : sphere (0 : (ℝ ∙ a)ᗮ) 1 | angle (w : (ℝ ∙ a)ᗮ) w' ≤ r} from
                fun w hw => le_trans hw hr'lt.le) (hmeas r'),
              omegaOf_cap_orthogonal hd ha hw' hr0 hrπ,
              omegaOf_cap_orthogonal hd ha hw' hr'0 (hr'lt.le.trans hrπ)]
        _ ≤ 0 + ε := by
            have := hδε r' (by rw [Real.dist_eq, abs_sub_lt_iff]; constructor <;> linarith)
            rw [Real.dist_eq, abs_sub_lt_iff] at this
            linarith
    · refine le_antisymm ?_ measureReal_nonneg
      calc (omegaOf (ℝ ∙ a)ᗮ).real A ≤ (omegaOf (ℝ ∙ a)ᗮ).real
            {w : sphere (0 : (ℝ ∙ a)ᗮ) 1 | angle (w : (ℝ ∙ a)ᗮ) w' ≤ 0} :=
            measureReal_mono (show A ⊆ {w : sphere (0 : (ℝ ∙ a)ᗮ) 1 |
              angle (w : (ℝ ∙ a)ᗮ) w' ≤ 0} from fun w hw => by
                simp only [A, mem_ofPred_eq] at hw
                change angle (w : (ℝ ∙ a)ᗮ) w' ≤ 0
                rw [hw, ← hzero])
        _ = 0 := by rw [omegaOf_cap_orthogonal hd ha hw' le_rfl Real.pi_pos.le, capMeasure_zero]
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 hreal

/-- **Membership of a boundary point in another cap, in `a`'s chart**: for unit `y` and
`r ∈ [0, π]`, `cos x · a + sin x · ξ ∈ cap(y, r) ↔ cos r ≤ cos x ⟨a, y⟩ + sin x ⟨ξ, y⟩`. Inside
`a^⊥` this is a half-space in `ξ`, which is how the section term becomes a sum over walls. -/
theorem mem_cap_geodPolar_iff {a y : E d} (ha : ‖a‖ = 1) (hy : ‖y‖ = 1) {r : ℝ} (hr0 : 0 ≤ r)
    (hrπ : r ≤ π) (ξ : sphere (0 : (ℝ ∙ a)ᗮ) 1) (x : ℝ) :
    geodPolar a ha (ξ, x) ∈ cap y r ↔
      Real.cos r ≤ Real.cos x * ⟪a, y⟫ + Real.sin x * ⟪((ξ : (ℝ ∙ a)ᗮ) : E d), y⟫ := by
  change angle (geod a ((ξ : (ℝ ∙ a)ᗮ) : E d) x) y ≤ r ↔ _
  rw [aux_mc_angle_le_iff (norm_geod ha (aux_mc_norm_coe a ξ)
    (inner_orthogonal_singleton (ξ : (ℝ ∙ a)ᗮ)) x) hy hr0 hrπ]
  simp only [geod, inner_add_left, real_inner_smul_left]

/-- **Statement 4**: for `d ≥ 3`, `0 < x < π`, and unit centres `y_m ≠ ±a`, the frontier of any
Boolean combination of the caps `cap(y_m, r_m)` meets the boundary sphere of `cap(a, x)` in an
`s`-null set. Each cap boundary meets it in a level set of `ξ ↦ ⟨ξ, w_m⟩`, where `w_m` is the
(nonzero) component of `y_m` orthogonal to `a`. -/
theorem ae_geodPolar_notMem_frontier_capCombo (hd : 3 ≤ d) {a : E d} (ha : ‖a‖ = 1) {x : ℝ}
    (hx0 : 0 < x) (hxπ : x < π) {k : ℕ} {y : Fin k → E d} (hy : ∀ m, ‖y m‖ = 1)
    (hya : ∀ m, y m ≠ a ∧ y m ≠ -a) (r : Fin k → ℝ) (Λ : (Fin k → Bool) → Bool) :
    ∀ᵐ ξ ∂(omegaOf (ℝ ∙ a)ᗮ), geodPolar a ha (ξ, x) ∉ frontier (capCombo y r Λ) := by
  have hy0 : ∀ m, y m ≠ 0 := fun m h => by have := hy m; rw [h, norm_zero] at this; simp at this
  have hsx : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx0 hxπ
  rw [ae_iff]
  simp only [not_not]
  -- each cap boundary meets the boundary sphere in a null level set
  have hnull : ∀ m, omegaOf (ℝ ∙ a)ᗮ {ξ : sphere (0 : (ℝ ∙ a)ᗮ) 1 |
      angle (geod a ((ξ : (ℝ ∙ a)ᗮ) : E d) x) (y m) = r m} = 0 := by
    intro m
    set w0 : E d := y m - ⟪y m, a⟫ • a with hw0
    have hw0a : ⟪a, w0⟫ = 0 := by
      rw [hw0, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, ha,
        real_inner_comm a]; ring
    have hw0mem : w0 ∈ (ℝ ∙ a)ᗮ := Submodule.mem_orthogonal_singleton_iff_inner_right.2 hw0a
    have hw0ne : ‖w0‖ ≠ 0 := by
      intro h
      have h0 : w0 = 0 := norm_eq_zero.1 h
      have hy' : y m = ⟪y m, a⟫ • a := by rw [hw0] at h0; exact sub_eq_zero.1 h0
      have hn : |⟪y m, a⟫| = 1 := by
        have := hy m
        rw [hy', norm_smul, ha, mul_one, Real.norm_eq_abs] at this
        exact this
      rcases (abs_eq zero_le_one).1 hn with h1 | h1
      · exact (hya m).1 (by rw [hy', h1, one_smul])
      · exact (hya m).2 (by rw [hy', h1, neg_one_smul])
    set w' : (ℝ ∙ a)ᗮ := ‖w0‖⁻¹ • ⟨w0, hw0mem⟩
    have hw' : ‖w'‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm]
      exact inv_mul_cancel₀ hw0ne
    refine measure_mono_null (fun ξ hξ => ?_)
      (omegaOf_orthogonal_inner_eq_null hd ha hw'
        ((Real.cos (r m) - Real.cos x * ⟪a, y m⟫) / (Real.sin x * ‖w0‖)))
    simp only [mem_ofPred_eq] at hξ ⊢
    have hunit : ‖geod a ((ξ : (ℝ ∙ a)ᗮ) : E d) x‖ = 1 :=
      norm_geod ha (aux_mc_norm_coe a ξ) (inner_orthogonal_singleton (ξ : (ℝ ∙ a)ᗮ)) x
    have hc : ⟪geod a ((ξ : (ℝ ∙ a)ᗮ) : E d) x, y m⟫ = Real.cos (r m) := by
      rw [← hξ, cos_angle, hunit, hy m]; simp
    have hξa : ⟪((ξ : (ℝ ∙ a)ᗮ) : E d), a⟫ = 0 := by
      rw [real_inner_comm]; exact inner_orthogonal_singleton (ξ : (ℝ ∙ a)ᗮ)
    have hξw0 : ⟪((ξ : (ℝ ∙ a)ᗮ) : E d), w0⟫ = ⟪((ξ : (ℝ ∙ a)ᗮ) : E d), y m⟫ := by
      rw [hw0, inner_sub_right, inner_smul_right, hξa, mul_zero, sub_zero]
    have hξw' : ⟪(ξ : (ℝ ∙ a)ᗮ), w'⟫ = ‖w0‖⁻¹ * ⟪((ξ : (ℝ ∙ a)ᗮ) : E d), w0⟫ := by
      simp only [w', inner_smul_right, Submodule.coe_inner]
    have hξw : ⟪((ξ : (ℝ ∙ a)ᗮ) : E d), y m⟫ = ‖w0‖ * ⟪(ξ : (ℝ ∙ a)ᗮ), w'⟫ := by
      rw [hξw', ← mul_assoc, mul_inv_cancel₀ hw0ne, one_mul, hξw0]
    simp only [geod, inner_add_left, real_inner_smul_left, hξw] at hc
    field_simp
    linarith
  refine measure_mono_null (fun ξ hξ => ?_) (measure_iUnion_null hnull)
  have := frontier_capCombo_subset hy0 r Λ hξ
  simpa using this

/-! ### Statement 5: the combination -/

/-- **The moving-cap derivative for a Boolean combination of caps** (statement 5 of the module
docstring): `d ≥ 3`, `0 < x < π`, any number `k` of other caps with unit centres different from
`±c t₀`, any radii and any Boolean `Λ`, and any differentiable motion `c` of the moving centre on
the sphere with `c′(t₀) = v`:
`d/dt ω(capCombo y r Λ ∩ cap(c t, x))|_{t₀} = (sin^{d−2}x / Z_d) · sectionFlux (c t₀) S x v`. -/
theorem hasDerivAt_measureReal_capCombo_inter_cap (hd : 3 ≤ d) {c : ℝ → E d} {v : E d}
    {t₀ : ℝ} (hc : ∀ t, ‖c t‖ = 1) (hcv : HasDerivAt c v t₀) {x : ℝ} (hx0 : 0 < x) (hxπ : x < π)
    {k : ℕ} {y : Fin k → E d} (hy : ∀ m, ‖y m‖ = 1) (hya : ∀ m, y m ≠ c t₀ ∧ y m ≠ -c t₀)
    (r : Fin k → ℝ) (Λ : (Fin k → Bool) → Bool) :
    HasDerivAt (fun t => (omega d).real (capCombo y r Λ ∩ cap (c t) x))
      (Real.sin x ^ (d - 2) / (∫ t in (0 : ℝ)..π, Real.sin t ^ (d - 2)) *
        sectionFlux (c t₀) (hc t₀) (capCombo y r Λ) x v) t₀ :=
  hasDerivAt_measureReal_inter_cap (by omega) hc hcv hx0 hxπ (measurableSet_capCombo y r Λ)
    (ae_geodPolar_notMem_frontier_capCombo hd (hc t₀) hx0 hxπ hy hya r Λ)

end Csikos

end Sausage
