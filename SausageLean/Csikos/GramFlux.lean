module

public import SausageLean.Csikos.LineFluxWall

@[expose] public section

/-!
# The signed section flux of a configuration, and its continuity in the whole configuration

The paper's first-variation corollary (the Gram form of the derivative of the volume of a Boolean
combination of equal caps, behind Csikós 2001, Theorem 5.1; used by the code-contraction lemma,
the profile-rate lemma and the layer-variation lemma) is proved by moving the centres one at a
time. Moving the centre `y_i` alone changes `ω(S_Y)` through the signed section flux
`Q_i(Y, w) = ∫_{S_a} J_i(Y)(cos x · a + sin x · ξ) ⟨ξ, w⟩ ds(ξ)`, `a = y_i`, whose label
`J_i = Λ|_{i = in} − Λ|_{i = out}` reads the other centres by half-space membership.
The mean-value telescoping over the moving centres needs `Q_i` to be continuous in the whole
configuration, the pole `y_i` included. The domain `S_a = a^⊥ ∩ S^{d−1}` moves with the pole, so
the pole is first moved back to a fixed `a⁰` by an explicit rotation `R_a` (a product of two
reflections, continuous in `a`), and then dominated convergence applies on the fixed sphere
`S_{a⁰}`. No wall integral appears here, and no hypothesis on coincident facets is needed.

## The fixed statements

1. `omegaOf_inner_geod_eq_null` (`d ≥ 3`, `0 < x < π`, unit `a, y`): the level set
   `{ξ ∈ S_a : ⟨cos x · a + sin x · ξ, y⟩ = c}` is null unless the boundary circle of
   `cap(a, x)` lies in the hyperplane `⟨·, y⟩ = c`, which happens only for `y = a, c = cos x` or
   `y = −a, c = −cos x`. So an antipodal other centre is allowed whenever `cos x ≠ 0`.
2. `ae_geodPolar_notMem_frontier_capCombo_of_ne`: the frontier hypothesis of the moving-cap
   derivative for a Boolean combination of caps, under 1's hypotheses on each cap. This
   extends `ae_geodPolar_notMem_frontier_capCombo` (which assumes every other centre `≠ ±a`) to
   antipodal others and to a cap about the pole itself with a different radius.
3. `poleRot a⁰ a` (def), `poleRot_apply_self`, `poleRot_self`, `continuousAt_poleRot`: the
   rotation `R_a = σ_{(a⁰+a)^⊥} ∘ σ_{(a⁰)^⊥}`, a linear isometry with `R_a a⁰ = a` (equal
   norms), `R_{a⁰} = id`, and `a ↦ R_a u` continuous at `a⁰` for every `u`.
4. `labelFlux L Y x a w` (def): `∫_{S_a} L(capHalfVec Y (x, …, x) (cos x · a + sin x · ξ))
   ⟨ξ, w⟩ ds(ξ)` for any real label `L` of the membership vector; `Q_i` is
   `labelFlux (entryJump Λ i) Y x (y_i) w`.
   `labelFlux_eq_of_linearIsometryEquiv`: for a linear isometry `R` with `R a⁰ = a`, the flux
   about `a` is an integral over `S_{a⁰}` of the integrand transported by `R`.
5. `continuousWithinAt_labelFlux`: `(Y, w) ↦ labelFlux L Y x (y_i) w` is continuous at
   `(Y⁰, w⁰)` among configurations with `‖y_i‖ = 1`, provided each level set
   `{ξ ∈ S_{y⁰_i} : ⟨cos x · y⁰_i + sin x · ξ, y⁰_m⟩ = cos x}`, `m ≠ i`, is null (statement 1).
-/

open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace Real

noncomputable section

namespace Sausage.Csikos

variable {d : ℕ}

/-! ### Labels -/

/-- The signed jump of a Boolean `Λ` in entry `i`: `Λ(… , i ↦ in, …) − Λ(… , i ↦ out, …)` as a
real number, the other entries taken from `v`. -/
def entryJump {k : ℕ} (Λ : (Fin k → Bool) → Bool) (i : Fin k) (v : Fin k → Bool) : ℝ :=
  (if Λ (Function.update v i true) then 1 else 0) -
    (if Λ (Function.update v i false) then 1 else 0)

theorem capJump_eq_entryJump {k : ℕ} (Λ : (Fin k → Bool) → Bool) (y : Fin k → E d)
    (r : Fin k → ℝ) (m : Fin k) (u : E d) :
    capJump Λ y r m u = entryJump Λ m (capHalfVec y r u) := rfl

/-- Updating entry `i` of two vectors that agree off `i` gives the same vector. -/
theorem update_eq_update_of_eqOn {ι β : Type*} [DecidableEq ι] {v v' : ι → β} {i : ι}
    (h : ∀ m, m ≠ i → v m = v' m) (b : β) :
    Function.update v i b = Function.update v' i b := by
  funext m
  by_cases hm : m = i
  · subst hm; simp
  · simp [Function.update_of_ne hm, h m hm]

/-- `entryJump Λ i` does not read entry `i`. -/
theorem entryJump_congr {k : ℕ} (Λ : (Fin k → Bool) → Bool) (i : Fin k) {v v' : Fin k → Bool}
    (h : ∀ m, m ≠ i → v m = v' m) : entryJump Λ i v = entryJump Λ i v' := by
  simp only [entryJump, update_eq_update_of_eqOn h]

theorem abs_entryJump_le {k : ℕ} (Λ : (Fin k → Bool) → Bool) (i : Fin k) (v : Fin k → Bool) :
    |entryJump Λ i v| ≤ 1 := by
  unfold entryJump
  split_ifs <;> norm_num

/-- `capHalfVec` is the half-space vector `halfVec` of the centres at the cosines of the radii. -/
theorem capHalfVec_eq_halfVec {k : ℕ} (y : Fin k → E d) (r : Fin k → ℝ) :
    capHalfVec y r = halfVec y (fun m => Real.cos (r m)) := rfl

theorem measurable_capHalfVec {k : ℕ} (y : Fin k → E d) (r : Fin k → ℝ) :
    Measurable (capHalfVec y r) := by
  rw [capHalfVec_eq_halfVec]; exact measurable_halfVec y _

/-! ### Statement 1: the level sets of a cap boundary on the boundary circle -/

/-- `⟨cos x · a + sin x · ξ, y⟩ = cos x ⟨a, y⟩ + sin x ⟨ξ, y⟩`. -/
theorem inner_geod_left (a w y : E d) (x : ℝ) :
    ⟪geod a w x, y⟫ = Real.cos x * ⟪a, y⟫ + Real.sin x * ⟪w, y⟫ := by
  simp only [geod, inner_add_left, real_inner_smul_left]

/-- On the boundary circle of `cap(a, x)`, `⟨u, a⟩ = cos x`. -/
theorem inner_geod_self {a : E d} (ha : ‖a‖ = 1) (ξ : (ℝ ∙ a)ᗮ) (x : ℝ) :
    ⟪geod a (ξ : E d) x, a⟫ = Real.cos x := by
  have hξa : ⟪(ξ : E d), a⟫ = 0 := (Submodule.mem_orthogonal_singleton_iff_inner_left).1 ξ.2
  rw [inner_geod_left, real_inner_self_eq_norm_sq, ha, hξa]
  ring

/-- **Statement 1.** For `d ≥ 3`, `0 < x < π` and unit `a, y`, the set of `ξ ∈ S_a` with
`⟨cos x · a + sin x · ξ, y⟩ = c` is null, unless (`y = a` and `c = cos x`) or (`y = −a` and
`c = −cos x`). For `y ≠ ±a` it is a level set of `ξ ↦ ⟨ξ, w⟩`, `w` the unit direction of
`y − ⟨y, a⟩ a`; for `y = ±a` it is empty. -/
theorem omegaOf_inner_geod_eq_null (hd : 3 ≤ d) {a y : E d} (ha : ‖a‖ = 1) (hy : ‖y‖ = 1)
    {x : ℝ} (hx0 : 0 < x) (hxπ : x < π) {c : ℝ} (h1 : y = a → c ≠ Real.cos x)
    (h2 : y = -a → c ≠ -Real.cos x) :
    omegaOf (ℝ ∙ a)ᗮ {ξ : sphere (0 : (ℝ ∙ a)ᗮ) 1 | ⟪geod a ((ξ : (ℝ ∙ a)ᗮ) : E d) x, y⟫ = c} =
      0 := by
  by_cases hya : y = a
  · subst hya
    convert measure_empty (μ := omegaOf (ℝ ∙ y)ᗮ)
    refine eq_empty_iff_forall_notMem.2 fun ξ hξ => h1 rfl ?_
    simp only [mem_ofPred_eq, inner_geod_self ha] at hξ
    exact hξ.symm
  by_cases hya' : y = -a
  · subst hya'
    convert measure_empty (μ := omegaOf (ℝ ∙ a)ᗮ)
    refine eq_empty_iff_forall_notMem.2 fun ξ hξ => h2 rfl ?_
    simp only [mem_ofPred_eq, inner_neg_right, inner_geod_self ha] at hξ
    exact hξ.symm
  have hsx : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx0 hxπ
  set w0 : E d := y - ⟪y, a⟫ • a with hw0
  have hw0a : ⟪a, w0⟫ = 0 := by
    rw [hw0, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, ha,
      real_inner_comm a]; ring
  have hw0mem : w0 ∈ (ℝ ∙ a)ᗮ := Submodule.mem_orthogonal_singleton_iff_inner_right.2 hw0a
  have hw0ne : ‖w0‖ ≠ 0 := by
    intro h
    have h0 : w0 = 0 := norm_eq_zero.1 h
    have hy' : y = ⟪y, a⟫ • a := by rw [hw0] at h0; exact sub_eq_zero.1 h0
    have hn : |⟪y, a⟫| = 1 := by
      have := hy
      rw [hy', norm_smul, ha, mul_one, Real.norm_eq_abs] at this
      exact this
    rcases (abs_eq zero_le_one).1 hn with h1 | h1
    · exact hya (by rw [hy', h1, one_smul])
    · exact hya' (by rw [hy', h1, neg_one_smul])
  set w' : (ℝ ∙ a)ᗮ := ‖w0‖⁻¹ • ⟨w0, hw0mem⟩
  have hw' : ‖w'‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ hw0ne
  refine measure_mono_null (fun ξ hξ => ?_)
    (omegaOf_orthogonal_inner_eq_null hd ha hw'
      ((c - Real.cos x * ⟪a, y⟫) / (Real.sin x * ‖w0‖)))
  simp only [mem_ofPred_eq] at hξ ⊢
  have hξa : ⟪((ξ : (ℝ ∙ a)ᗮ) : E d), a⟫ = 0 := by
    rw [real_inner_comm]; exact inner_orthogonal_singleton (ξ : (ℝ ∙ a)ᗮ)
  have hξw0 : ⟪((ξ : (ℝ ∙ a)ᗮ) : E d), w0⟫ = ⟪((ξ : (ℝ ∙ a)ᗮ) : E d), y⟫ := by
    rw [hw0, inner_sub_right, inner_smul_right, hξa, mul_zero, sub_zero]
  have hξw' : ⟪(ξ : (ℝ ∙ a)ᗮ), w'⟫ = ‖w0‖⁻¹ * ⟪((ξ : (ℝ ∙ a)ᗮ) : E d), w0⟫ := by
    simp only [w', inner_smul_right, Submodule.coe_inner]
  have hξw : ⟪((ξ : (ℝ ∙ a)ᗮ) : E d), y⟫ = ‖w0‖ * ⟪(ξ : (ℝ ∙ a)ᗮ), w'⟫ := by
    rw [hξw', ← mul_assoc, mul_inv_cancel₀ hw0ne, one_mul, hξw0]
  rw [inner_geod_left, hξw] at hξ
  field_simp
  linarith

/-- **Statement 2.** The frontier hypothesis of `hasDerivAt_measureReal_inter_cap` for a Boolean
combination of caps, when no cap boundary contains the boundary circle of `cap(a, x)`: for each
`m`, `y_m = a ⇒ cos r_m ≠ cos x` and `y_m = −a ⇒ cos r_m ≠ −cos x`. -/
theorem ae_geodPolar_notMem_frontier_capCombo_of_ne (hd : 3 ≤ d) {a : E d} (ha : ‖a‖ = 1)
    {x : ℝ} (hx0 : 0 < x) (hxπ : x < π) {k : ℕ} {y : Fin k → E d} (hy : ∀ m, ‖y m‖ = 1)
    (r : Fin k → ℝ) (h1 : ∀ m, y m = a → Real.cos (r m) ≠ Real.cos x)
    (h2 : ∀ m, y m = -a → Real.cos (r m) ≠ -Real.cos x) (Λ : (Fin k → Bool) → Bool) :
    ∀ᵐ ξ ∂(omegaOf (ℝ ∙ a)ᗮ), geodPolar a ha (ξ, x) ∉ frontier (capCombo y r Λ) := by
  have hy0 : ∀ m, y m ≠ 0 := fun m h => by have := hy m; rw [h, norm_zero] at this; simp at this
  rw [ae_iff]
  simp only [not_not]
  refine measure_mono_null (fun ξ hξ => ?_) (measure_iUnion_null fun m =>
    omegaOf_inner_geod_eq_null hd ha (hy m) hx0 hxπ (h1 m) (h2 m))
  have := frontier_capCombo_subset hy0 r Λ hξ
  simp only [mem_iUnion, mem_ofPred_eq] at this ⊢
  obtain ⟨m, hm⟩ := this
  refine ⟨m, ?_⟩
  have hu : ‖geod a ((ξ : (ℝ ∙ a)ᗮ) : E d) x‖ = 1 := norm_geod_of_mem_sphere ha ξ x
  have hc := InnerProductGeometry.cos_angle (geod a ((ξ : (ℝ ∙ a)ᗮ) : E d) x) (y m)
  rw [hu, hy m, mul_one, div_one] at hc
  rw [← hc]
  exact congrArg Real.cos hm

/-! ### Statement 3: the pole rotation -/

/-- `σ_{v^⊥} z = z − 2 (⟨v, z⟩ / ‖v‖²) v`. -/
theorem reflection_orthogonal_singleton_apply (v z : E d) :
    (ℝ ∙ v)ᗮ.reflection z = z - (2 * (⟪v, z⟫ / ‖v‖ ^ 2)) • v := by
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
  simp only [neg_sub, RCLike.ofReal_real_eq_id, id_eq, mul_smul]
  congr 1
  exact (ofNat_smul_eq_nsmul ℝ 2 _).symm

/-- **The pole rotation** `R_a = σ_{(a⁰+a)^⊥} ∘ σ_{(a⁰)^⊥}`: a linear isometry taking `a⁰` to `a`
(`poleRot_apply_self`), equal to the identity at `a = a⁰` (`poleRot_self`) and continuous in
`a` there (`continuousAt_poleRot`). -/
def poleRot (a₀ a : E d) : E d ≃ₗᵢ[ℝ] E d :=
  ((ℝ ∙ a₀)ᗮ.reflection).trans ((ℝ ∙ (a₀ + a))ᗮ.reflection)

theorem poleRot_apply (a₀ a u : E d) :
    poleRot a₀ a u = (ℝ ∙ (a₀ + a))ᗮ.reflection ((ℝ ∙ a₀)ᗮ.reflection u) := rfl

/-- The reflection in `v^⊥` depends only on the line of `v`. -/
theorem reflection_orthogonal_smul {c : ℝ} (hc : c ≠ 0) (v z : E d) :
    (ℝ ∙ (c • v))ᗮ.reflection z = (ℝ ∙ v)ᗮ.reflection z := by
  rw [reflection_orthogonal_singleton_apply, reflection_orthogonal_singleton_apply,
    real_inner_smul_left, norm_smul, mul_pow, smul_smul, Real.norm_eq_abs, sq_abs]
  by_cases hv : ‖v‖ = 0
  · simp [hv]
  · congr 2
    field_simp

/-- `R_a a⁰ = a` whenever `‖a⁰‖ = ‖a‖` (for `a = −a⁰` both reflections fix the line, and
`R_a = −σ` still maps `a⁰` to `−a⁰ = a`). -/
theorem poleRot_apply_self {a₀ a : E d} (h : ‖a₀‖ = ‖a‖) : poleRot a₀ a a₀ = a := by
  rw [poleRot_apply, Submodule.reflection_orthogonalComplement_singleton_eq_neg,
    show a₀ + a = (-1 : ℝ) • (-a₀ - a) by rw [neg_one_smul]; abel,
    reflection_orthogonal_smul (by norm_num)]
  exact Submodule.reflection_sub (by rw [norm_neg, h])

/-- `R_{a⁰} = id`. -/
theorem poleRot_self (a₀ u : E d) : poleRot a₀ a₀ u = u := by
  rw [poleRot_apply, ← two_smul ℝ a₀, reflection_orthogonal_smul (by norm_num),
    Submodule.reflection_reflection]

/-- `a ↦ R_a u` is continuous at `a⁰ ≠ 0`, for every `u`. -/
theorem continuousAt_poleRot {a₀ : E d} (ha₀ : a₀ ≠ 0) (u : E d) :
    ContinuousAt (fun a => poleRot a₀ a u) a₀ := by
  set z := (ℝ ∙ a₀)ᗮ.reflection u
  have hfun : (fun a => poleRot a₀ a u) =
      fun a => z - (2 * (⟪a₀ + a, z⟫ / ‖a₀ + a‖ ^ 2)) • (a₀ + a) := by
    funext a; rw [poleRot_apply, reflection_orthogonal_singleton_apply]
  rw [hfun]
  have hne : ‖a₀ + a₀‖ ^ 2 ≠ 0 := by
    rw [← two_smul ℝ a₀, norm_smul]
    exact pow_ne_zero _ (mul_ne_zero (by norm_num) (norm_ne_zero_iff.2 ha₀))
  have hc : Continuous fun a : E d => a₀ + a := continuous_const.add continuous_id
  refine continuousAt_const.sub (ContinuousAt.smul (continuousAt_const.mul
    (ContinuousAt.div (hc.inner continuous_const).continuousAt
      ((hc.norm.pow 2).continuousAt) hne)) hc.continuousAt)

/-! ### Statement 4: the signed section flux and its transport -/

/-- **The signed section flux** `∫_{S_a} L(v(cos x · a + sin x · ξ)) ⟨ξ, w⟩ ds(ξ)`, where
`v(u) = (1[cos x ≤ ⟨u, y_m⟩])_m` is the membership vector of `u` in the closed half-spaces of the
caps `cap(y_m, x)` (`capHalfVec`) and `L` is any real label. With `L = entryJump Λ i` and
`a = y_i` it is the partial derivative of `ω(S_Y)` in the centre `y_i`, up to the constant
`sin^{d−2}x / Z_d`. -/
def labelFlux {k : ℕ} (L : (Fin k → Bool) → ℝ) (Y : Fin k → E d) (x : ℝ) (a w : E d) : ℝ :=
  ∫ ξ : sphere (0 : (ℝ ∙ a)ᗮ) 1,
    L (capHalfVec Y (fun _ => x) (geod a ((ξ : (ℝ ∙ a)ᗮ) : E d) x)) *
      ⟪((ξ : (ℝ ∙ a)ᗮ) : E d), w⟫ ∂(omegaOf (ℝ ∙ a)ᗮ)

/-- **Transport of the pole.** For a linear isometry `R` with `R a⁰ = a`, the signed flux about
`a` is the integral over `S_{a⁰}` of the integrand at `R ξ`. -/
theorem labelFlux_eq_of_linearIsometryEquiv {k : ℕ} (L : (Fin k → Bool) → ℝ) (Y : Fin k → E d)
    (x : ℝ) {a₀ a : E d} (R : E d ≃ₗᵢ[ℝ] E d) (hR : R a₀ = a) (w : E d) :
    labelFlux L Y x a w =
      ∫ ξ : sphere (0 : (ℝ ∙ a₀)ᗮ) 1,
        L (capHalfVec Y (fun _ => x) (R (geod a₀ ((ξ : (ℝ ∙ a₀)ᗮ) : E d) x))) *
          ⟪R ((ξ : (ℝ ∙ a₀)ᗮ) : E d), w⟫ ∂(omegaOf (ℝ ∙ a₀)ᗮ) := by
  subst hR
  have h := integral_omegaOf_linearIsometryEquiv (orthogonalSpanEquiv R a₀)
    (fun ξ : sphere (0 : (ℝ ∙ R a₀)ᗮ) 1 =>
      L (capHalfVec Y (fun _ => x) (geod (R a₀) ((ξ : (ℝ ∙ R a₀)ᗮ) : E d) x)) *
        ⟪((ξ : (ℝ ∙ R a₀)ᗮ) : E d), w⟫)
  rw [labelFlux, ← h]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only [coe_sphereHomeomorph, coe_orthogonalSpanEquiv, geod, map_add, map_smul]

/-! ### Statement 5: continuity in the whole configuration -/

theorem continuous_geod_coe (a : E d) (x : ℝ) :
    Continuous fun ξ : sphere (0 : (ℝ ∙ a)ᗮ) 1 => geod a ((ξ : (ℝ ∙ a)ᗮ) : E d) x := by
  unfold geod; fun_prop

/-- **Statement 5: continuity of the signed flux in the configuration, pole included.** Let
`‖y⁰_i‖ = 1`, and suppose that for every `m ≠ i` the boundary circle of `cap(y⁰_i, x)` meets the
hyperplane `⟨·, y⁰_m⟩ = cos x` in an `s`-null set (statement 1). Then
`(Y, w) ↦ labelFlux L Y x (y_i) w` is continuous at `(Y⁰, w⁰)` within `‖y_i‖ = 1`.

Proof: transport the pole by `R_{y_i}` (statement 4), so that every integral is over the fixed
sphere `S_{y⁰_i}`. Entry `i` of the label is then identically `true` (`⟨R u, R a⁰⟩ = ⟨u, a⁰⟩ =
cos x`), and every other entry is eventually constant off the null level set, since
`R_{y_i} → id`. The integrand is bounded by `(Σ |L|)(‖w⁰‖ + 1)`; dominated convergence. -/
theorem continuousWithinAt_labelFlux {k : ℕ} (L : (Fin k → Bool) → ℝ) {x : ℝ} (i : Fin k)
    {Y₀ : Fin k → E d} (ha₀ : ‖Y₀ i‖ = 1)
    (hN : ∀ m, m ≠ i → omegaOf (ℝ ∙ Y₀ i)ᗮ {ξ : sphere (0 : (ℝ ∙ Y₀ i)ᗮ) 1 |
      ⟪geod (Y₀ i) ((ξ : (ℝ ∙ Y₀ i)ᗮ) : E d) x, Y₀ m⟫ = Real.cos x} = 0) (w₀ : E d) :
    ContinuousWithinAt (fun p : (Fin k → E d) × E d => labelFlux L p.1 x (p.1 i) p.2)
      {p | ‖p.1 i‖ = 1} (Y₀, w₀) := by
  set a₀ := Y₀ i with ha₀def
  set s : Set ((Fin k → E d) × E d) := {p | ‖p.1 i‖ = 1} with hs
  set M : ℝ := ∑ v, |L v| with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have ha₀0 : a₀ ≠ 0 := fun h => by rw [h, norm_zero] at ha₀; exact zero_ne_one ha₀
  set F : (Fin k → E d) × E d → sphere (0 : (ℝ ∙ a₀)ᗮ) 1 → ℝ := fun p ξ =>
    L (capHalfVec p.1 (fun _ => x) (poleRot a₀ (p.1 i) (geod a₀ ((ξ : (ℝ ∙ a₀)ᗮ) : E d) x))) *
      ⟪poleRot a₀ (p.1 i) ((ξ : (ℝ ∙ a₀)ᗮ) : E d), p.2⟫ with hF
  have hrep : ∀ p ∈ s, labelFlux L p.1 x (p.1 i) p.2 = ∫ ξ, F p ξ ∂(omegaOf (ℝ ∙ a₀)ᗮ) :=
    fun p hp => labelFlux_eq_of_linearIsometryEquiv L p.1 x (poleRot a₀ (p.1 i))
      (poleRot_apply_self (by rw [ha₀]; exact hp.symm)) p.2
  -- the rotation tends to the identity
  have hRu : ∀ u : E d, Tendsto (fun p : (Fin k → E d) × E d => poleRot a₀ (p.1 i) u)
      (𝓝[s] (Y₀, w₀)) (𝓝 u) := by
    intro u
    have h1 : Tendsto (fun p : (Fin k → E d) × E d => p.1 i) (𝓝 (Y₀, w₀)) (𝓝 a₀) :=
      ((continuous_apply i).comp continuous_fst).tendsto _
    have h2 := (continuousAt_poleRot ha₀0 u).tendsto.comp h1
    rw [poleRot_self] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  unfold ContinuousWithinAt
  refine Tendsto.congr' (eventually_nhdsWithin_of_forall fun p hp => (hrep p hp).symm) ?_
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => M * (‖w₀‖ + 1)) ?_ ?_
    (integrable_const _) ?_
  · -- measurability
    refine Eventually.of_forall fun p => ?_
    refine (((measurable_of_countable L).comp ((measurable_capHalfVec _ _).comp
      ((poleRot a₀ (p.1 i)).continuous.comp (continuous_geod_coe a₀ x)).measurable)).mul
        ?_).aestronglyMeasurable
    exact (((poleRot a₀ (p.1 i)).continuous.comp
      (continuous_subtype_val.comp continuous_subtype_val)).inner continuous_const).measurable
  · -- the bound
    have hw : ∀ᶠ p in 𝓝[s] (Y₀, w₀), ‖p.2‖ < ‖w₀‖ + 1 := by
      have : Tendsto (fun p : (Fin k → E d) × E d => ‖p.2‖) (𝓝 (Y₀, w₀)) (𝓝 ‖w₀‖) :=
        (continuous_norm.comp continuous_snd).tendsto _
      exact (this.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds (by linarith))
    filter_upwards [hw] with p hp
    refine Eventually.of_forall fun ξ => ?_
    rw [Real.norm_eq_abs, abs_mul]
    have hξ : ‖poleRot a₀ (p.1 i) ((ξ : (ℝ ∙ a₀)ᗮ) : E d)‖ = 1 := by
      rw [LinearIsometryEquiv.norm_map, Submodule.norm_coe]; exact norm_eq_of_mem_sphere ξ
    have hi : |⟪poleRot a₀ (p.1 i) ((ξ : (ℝ ∙ a₀)ᗮ) : E d), p.2⟫| ≤ ‖w₀‖ + 1 := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [hξ, one_mul]; exact hp.le
    exact mul_le_mul (abs_le_sum_abs L _) hi (abs_nonneg _) hM0
  · -- pointwise convergence off the level sets
    have hae : ∀ᵐ (ξ : sphere (0 : (ℝ ∙ a₀)ᗮ) 1) ∂(omegaOf (ℝ ∙ a₀)ᗮ), ∀ m, m ≠ i →
        ⟪geod a₀ ((ξ : (ℝ ∙ a₀)ᗮ) : E d) x, Y₀ m⟫ ≠ Real.cos x := by
      rw [ae_all_iff]
      intro m
      by_cases hm : m = i
      · exact Eventually.of_forall fun _ h => absurd hm h
      · have := (measure_eq_zero_iff_ae_notMem).1 (hN m hm)
        filter_upwards [this] with ξ hξ _ h
        exact hξ h
    filter_upwards [hae] with ξ hξ
    set u₀ := geod a₀ ((ξ : (ℝ ∙ a₀)ᗮ) : E d) x
    -- the label is eventually constant
    have hlab : ∀ᶠ p in 𝓝[s] (Y₀, w₀),
        capHalfVec p.1 (fun _ => x) (poleRot a₀ (p.1 i) u₀) = capHalfVec Y₀ (fun _ => x) u₀ := by
      have hall : ∀ m, ∀ᶠ p in 𝓝[s] (Y₀, w₀),
          capHalfVec p.1 (fun _ => x) (poleRot a₀ (p.1 i) u₀) m =
            capHalfVec Y₀ (fun _ => x) u₀ m := by
        intro m
        by_cases hm : m = i
        · subst hm
          refine eventually_nhdsWithin_of_forall fun p hp => ?_
          have hR : poleRot a₀ (p.1 m) a₀ = p.1 m :=
            poleRot_apply_self (by rw [ha₀]; exact hp.symm)
          have hin : ⟪poleRot a₀ (p.1 m) u₀, p.1 m⟫ = ⟪u₀, a₀⟫ := by
            have h := LinearIsometryEquiv.inner_map_map (poleRot a₀ (p.1 m)) u₀ a₀
            rw [hR] at h
            exact h
          simp only [capHalfVec]
          refine decide_eq_decide.2 ?_
          rw [hin, inner_geod_self ha₀]
        · have hlim : Tendsto (fun p : (Fin k → E d) × E d => ⟪poleRot a₀ (p.1 i) u₀, p.1 m⟫)
              (𝓝[s] (Y₀, w₀)) (𝓝 ⟪u₀, Y₀ m⟫) := by
            refine (hRu u₀).inner ?_
            exact (((continuous_apply m).comp continuous_fst).tendsto _).mono_left
              nhdsWithin_le_nhds
          rcases lt_or_gt_of_ne (hξ m hm) with hlt | hgt
          · filter_upwards [hlim.eventually (gt_mem_nhds hlt)] with p hp
            simp only [capHalfVec]
            exact decide_eq_decide.2 ⟨fun h => absurd h (not_le.2 hp),
              fun h => absurd h (not_le.2 hlt)⟩
          · filter_upwards [hlim.eventually (lt_mem_nhds hgt)] with p hp
            simp only [capHalfVec]
            exact decide_eq_decide.2 ⟨fun _ => hgt.le, fun _ => hp.le⟩
      filter_upwards [eventually_all.2 hall] with p hp
      exact funext hp
    have h1 : Tendsto (fun p : (Fin k → E d) × E d =>
        L (capHalfVec p.1 (fun _ => x) (poleRot a₀ (p.1 i) u₀))) (𝓝[s] (Y₀, w₀))
        (𝓝 (L (capHalfVec Y₀ (fun _ => x) u₀))) :=
      tendsto_const_nhds.congr' (hlab.mono fun p hp => by simp only [hp])
    have h2 : Tendsto (fun p : (Fin k → E d) × E d =>
        ⟪poleRot a₀ (p.1 i) ((ξ : (ℝ ∙ a₀)ᗮ) : E d), p.2⟫) (𝓝[s] (Y₀, w₀))
        (𝓝 ⟪((ξ : (ℝ ∙ a₀)ᗮ) : E d), w₀⟫) :=
      (hRu _).inner ((continuous_snd.tendsto _).mono_left nhdsWithin_le_nhds)
    exact h1.mul h2

end Sausage.Csikos
