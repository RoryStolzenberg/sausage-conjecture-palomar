module

public import SausageLean.Cert1D.PairAcute
public import SausageLean.KeyProp

@[expose] public section

/-!
# The three-point bridge: `𝔐(E, 2) ≥ Σ F(γ_ij)` for a 3-point code

The decomposition behind the paper's exact three-point bound (the
three-point identity (N3-EXACT) and the dual bound `R ≥ θ` (N3R-DUAL)), read for Lean as three
pointwise identities plus antipodal symmetry.

Notation. `a_j = ⟪u, η_j⟫`, `φ(a) = phiK d a = w_2(arccos a)^d · 1[a > 0]`. The kernel integral of a
code is `∫ w_2(α_E) dω`, with `α_E(u) = arccos (max_j a_j)` (`alphaE_eq_arccos_maxCos`) and
`w_2(x)^d = 1` for `x ≥ π/2` (`wRad_of_half_pi_le`), so `w_2(arccos a)^d = φ(a) + 1[a ≤ 0]`
(`wKernel_arccos_eq_phiK`) and `∫ w_2(α_E) dω = ∫ φ(max_j a_j) dω + θ(E)`.

* `phiK_max_three`, `phiK_max_two`: for any `φ` and reals, `φ(max x (max y z)) = φ x + φ y + φ z
  − φ(min x y) − φ(min x z) − φ(min y z) + φ(min x (min y z))` and `φ(max x y) + φ(min x y) = φ x + φ y`
  (sort the reals). (N3-EXACT) is the first one integrated.
* `Ecap_eq`: `∫ φ(a) dω = 1/K_d` for one unit vector — from `Mnear_singleton_two` (the END
  identity `∫ w_2(α_{η}) = 1/K + 1/2`, `EndCell.lean`) and `θ({η}) = 1/2`.
* `Jpair_eq_acute` / `Jpair_eq_obtuse` / `Jpair_antipodal`: `J(η, η′) := ∫ φ(min(a, a′)) dω` equals
  `2/K − E₂` by `phiK_max_two`, where `E₂ = ∫ w_2(α_{η,η′}) − θ({η, η′})` is closed-form on each side
  (`PairAcute.lean`: `integral_wKernel_pair_acute`, `thetaCode_pair_eq_acute`; `PairClosed.lean`:
  `integral_wKernel_pair`, `thetaCode_pair_eq`); at `γ = π`, `min(a, −a) ≤ 0` so `J = 0`.
* `antipode`, `omega_antipode`: `u ↦ −u` preserves `ω` (`omegaOf` is the normalised `toSphere` of
  Lebesgue measure, which is negation-invariant: `Measure.toSphere_apply'`/the cone
  `Ioo 0 1 • s`, `Measure.IsNegInvariant`). `omega_inner_eq_zero`: `{⟪u, η⟫ = 0}` is `ω`-null for
  `η ≠ 0` (a hyperplane section; e.g. through `omega_hemisphere` or `omega_cap` at `x = π/2`:
  `ω{a ≥ 0} = 1/2 = ω{a > 0}` from `ω{a ≤ 0} = 1/2` by antipodes).
* `Rtriple_ge_theta` (N3R-DUAL): `R := ∫ φ(min_j a_j) dω ≥ ω{min_j a_j > 0} = ω{max_j a_j ≤ 0} = θ(E)`
  (`φ ≥ 1[· > 0]` since `w_2 ≥ 1`; antipodes; the null boundary).
* `theta_triple_eq`: `θ({η₁, η₂, η₃}) = (2π − γ₁₂ − γ₁₃ − γ₂₃)/(4π)` — inclusion–exclusion of the
  three sets `{a_j > 0}` (`ω{a_j > 0} = 1/2`, `ω{a_i > 0 ∧ a_j > 0} = θ({η_i, η_j}) = (π − γ_ij)/(2π)`
  by antipodes and `thetaCode_pair_eq(_acute)` — for `γ_ij = π` the pair set is null —, and
  `ω{all > 0} = θ(E)`); no Girard.
* `Mnear_triple_ge`: `𝔐(E, 2) = K(3/K − Σ J + R) + K θ + (2 − K) θ − 2 = Σ F(γ_ij) + K(R − θ)`,
  hence `≥ Σ F(γ_ij)` with `F(γ) = 1/3 + (2 + K)(2π/3 − γ)/(4π) − K Jcl(γ)` and `Jcl` the closed
  form of `J`.
-/

open MeasureTheory Metric Set InnerProductGeometry
open scoped RealInnerProductSpace Real ENNReal

noncomputable section

namespace Sausage.Cert1D

open Sausage

variable {d : ℕ}

/-- `φ(a) = w_2(arccos a)^d` for `a > 0`, `0` otherwise. -/
def phiK (d : ℕ) (a : ℝ) : ℝ := if 0 < a then wKernel d 2 (Real.arccos a) else 0

/-- `w_2(arccos a)^d = φ(a) + 1[a ≤ 0]`. -/
theorem wKernel_arccos_eq_phiK (d : ℕ) (a : ℝ) :
    wKernel d 2 (Real.arccos a) = phiK d a + (if a ≤ 0 then 1 else 0) := by
  unfold phiK
  by_cases ha : 0 < a
  · rw [if_pos ha, if_neg (not_le.2 ha), add_zero]
  · have ha' : a ≤ 0 := not_lt.1 ha
    rw [if_neg ha, if_pos ha', zero_add]
    unfold wKernel
    rw [wRad_of_half_pi_le (Real.pi_div_two_le_arccos.2 ha'), one_pow]

/-- The two-point identity, for any `φ`. -/
theorem phiK_max_two (φ : ℝ → ℝ) (x y : ℝ) : φ (max x y) + φ (min x y) = φ x + φ y := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, min_eq_left h, add_comm]
  · rw [max_eq_left h, min_eq_right h]

/-- The three-point identity (N3-EXACT pointwise), for any `φ`. -/
theorem phiK_max_three (φ : ℝ → ℝ) (x y z : ℝ) :
    φ (max x (max y z)) =
      φ x + φ y + φ z - φ (min x y) - φ (min x z) - φ (min y z) + φ (min x (min y z)) := by
  have h1 := phiK_max_two φ x (max y z)
  have h2 := phiK_max_two φ y z
  have h3 := phiK_max_two φ (min x y) (min x z)
  rw [min_max_distrib_left] at h1
  have h4 : min (min x y) (min x z) = min x (min y z) := by
    rw [min_assoc, min_left_comm y x z, ← min_assoc, min_self]
  rw [h4] at h3
  linarith

/-! ### Private helpers -/

/-- `φ ≥ 0`. -/
private lemma aux_phiK_nonneg (d : ℕ) (a : ℝ) : 0 ≤ phiK d a := by
  unfold phiK wKernel
  split_ifs
  · exact pow_nonneg (le_trans zero_le_one
      (one_le_wRad le_rfl (Real.arccos_nonneg _) (Real.arccos_le_pi _))) _
  · exact le_rfl

/-- `φ(a) ≥ 1` for `a > 0` (`w_2 ≥ 1`). -/
private lemma aux_one_le_phiK (d : ℕ) {a : ℝ} (ha : 0 < a) : 1 ≤ phiK d a := by
  unfold phiK wKernel
  rw [if_pos ha]
  exact one_le_pow₀ (one_le_wRad le_rfl (Real.arccos_nonneg _) (Real.arccos_le_pi _))

/-- `|φ| ≤ √2^d`. -/
private lemma aux_abs_phiK_le (d : ℕ) (a : ℝ) : |phiK d a| ≤ Real.sqrt 2 ^ d := by
  unfold phiK
  split_ifs
  · have h1 := one_le_wRad (L := 2) le_rfl (Real.arccos_nonneg a) (Real.arccos_le_pi a)
    have h2 := wRad_le_sqrt_two (L := 2) (Real.arccos_nonneg a)
    unfold wKernel
    rw [abs_pow, abs_of_nonneg (by linarith)]
    exact pow_le_pow_left₀ (by linarith) h2 d
  · simp

private lemma aux_measurable_phiK (d : ℕ) : Measurable (phiK d) := by
  unfold phiK wKernel
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
    (((measurable_wRad 2).comp Real.continuous_arccos.measurable).pow_const d) measurable_const

private lemma aux_integrable_phiK {g : sphere (0 : E d) 1 → ℝ} (hg : Measurable g) :
    Integrable (fun u => phiK d (g u)) (omega d) :=
  Integrable.of_bound ((aux_measurable_phiK d).comp hg).aestronglyMeasurable (Real.sqrt 2 ^ d)
    (ae_of_all _ fun u => by rw [Real.norm_eq_abs]; exact aux_abs_phiK_le d _)

private lemma aux_measurable_inner (η : E d) :
    Measurable fun u : sphere (0 : E d) 1 => ⟪(u : E d), η⟫ :=
  (continuous_subtype_val.inner continuous_const).measurable

/-- For a singleton, `maxCos {η} u = ⟨u, η⟩`. -/
private lemma aux_maxCos_singleton (η u : E d) : maxCos {η} u = ⟪u, η⟫ := by
  simp [maxCos]

/-- For a pair, `maxCos {η, η'} u = max ⟨u, η⟩ ⟨u, η'⟩`. -/
private lemma aux_maxCos_pair (η η' u : E d) :
    maxCos {η, η'} u = max ⟪u, η⟫ ⟪u, η'⟫ := by
  classical
  simp only [maxCos, Finset.insert_nonempty, dite_true]
  rw [Finset.sup'_insert (H := Finset.singleton_nonempty η'), Finset.sup'_singleton]

/-- For a triple, `maxCos {η₁, η₂, η₃} u = max ⟨u, η₁⟩ (max ⟨u, η₂⟩ ⟨u, η₃⟩)`. -/
private lemma aux_maxCos_triple (η₁ η₂ η₃ u : E d) :
    maxCos {η₁, η₂, η₃} u = max ⟪u, η₁⟫ (max ⟪u, η₂⟫ ⟪u, η₃⟫) := by
  classical
  simp only [maxCos, Finset.insert_nonempty, dite_true]
  rw [Finset.sup'_insert (H := Finset.insert_nonempty _ _),
    Finset.sup'_insert (H := Finset.singleton_nonempty η₃), Finset.sup'_singleton]

/-- The kernel integral splits as `∫ φ(max_j a_j) dω + θ(E)`, given a continuous `m` equal to
`maxCos E`. -/
private lemma aux_integral_wKernel_split {D : Finset (E d)} (hE : ∀ η ∈ D, ‖η‖ = 1)
    (hne : D.Nonempty) {m : E d → ℝ} (hm : Continuous m) (hmD : ∀ u, maxCos D u = m u) :
    ∫ u, wKernel d 2 (alphaE D (u : E d)) ∂(omega d) =
      ∫ u, phiK d (m (u : E d)) ∂(omega d) + thetaCode D := by
  have hmm : Measurable fun u : sphere (0 : E d) 1 => m (u : E d) :=
    (hm.comp continuous_subtype_val).measurable
  have hS : MeasurableSet {u : sphere (0 : E d) 1 | m (u : E d) ≤ 0} :=
    measurableSet_le hmm measurable_const
  have hpt : ∀ u : sphere (0 : E d) 1, wKernel d 2 (alphaE D (u : E d)) =
      phiK d (m (u : E d)) + {u : sphere (0 : E d) 1 | m (u : E d) ≤ 0}.indicator 1 u := by
    intro u
    rw [alphaE_eq_arccos_maxCos hE hne (norm_eq_of_mem_sphere u), hmD, wKernel_arccos_eq_phiK]
    simp only [Set.indicator_apply, Set.mem_setOf_eq, Pi.one_apply]
  have hI : Integrable (fun u => {u : sphere (0 : E d) 1 | m (u : E d) ≤ 0}.indicator
      (1 : sphere (0 : E d) 1 → ℝ) u) (omega d) := (integrable_const (1 : ℝ)).indicator hS
  simp_rw [hpt]
  rw [integral_add (aux_integrable_phiK hmm) hI, integral_indicator_one hS]
  congr 1
  unfold thetaCode
  congr 1
  ext u
  simp only [Set.mem_setOf_eq]
  rw [alphaE_eq_arccos_maxCos hE hne (norm_eq_of_mem_sphere u), hmD, Real.pi_div_two_le_arccos]

/-- The END identity in integral form, from `Mnear_singleton_two` (`d ≥ 2`). -/
private lemma aux_integral_singleton (hd : 2 ≤ d) {η : E d} (hη : ‖η‖ = 1) :
    ∫ u, wKernel d 2 (alphaE {η} (u : E d)) ∂(omega d) = 1 / K d + 1 / 2 := by
  have h := Mnear_singleton_two hd hη
  unfold Mnear at h
  rw [thetaCode_singleton_eq_half (by omega) hη] at h
  have hK := K_pos d
  set I := ∫ u, wKernel d 2 (alphaE {η} (u : E d)) ∂(omega d)
  have hI : K d * I = K d * (1 / K d + 1 / 2) := by
    rw [mul_add, mul_one_div_cancel hK.ne']
    linarith
  exact mul_left_cancel₀ hK.ne' hI

/-- `E_cap = ∫ φ(⟪u, η⟫) dω = 1/K_d` (`d ≥ 2`). -/
theorem Ecap_eq (hd : 2 ≤ d) {η : E d} (hη : ‖η‖ = 1) :
    ∫ u, phiK d ⟪(u : E d), η⟫ ∂(omega d) = 1 / K d := by
  have hE : ∀ x ∈ ({η} : Finset (E d)), ‖x‖ = 1 := by
    intro x hx
    rw [Finset.mem_singleton] at hx
    rw [hx, hη]
  have h := aux_integral_wKernel_split hE (Finset.singleton_nonempty η)
    (m := fun x => ⟪x, η⟫) (continuous_id.inner continuous_const)
    (fun u => aux_maxCos_singleton η u)
  rw [aux_integral_singleton hd hη, thetaCode_singleton_eq_half (by omega) hη] at h
  linarith

/-- `J(η, η′) = ∫ φ(min(⟪u, η⟫, ⟪u, η′⟫)) dω`. -/
def Jpair (d : ℕ) (η η' : E d) : ℝ :=
  ∫ u, phiK d (min ⟪(u : E d), η⟫ ⟪(u : E d), η'⟫) ∂(omega d)

/-- `J = 2/K − ∫ w_2(α_{η,η′}) dω + θ({η, η′})` (`phiK_max_two` integrated, `d ≥ 2`). -/
private lemma aux_Jpair_eq (hd : 2 ≤ d) {η η' : E d} (hη : ‖η‖ = 1) (hη' : ‖η'‖ = 1) :
    Jpair d η η' = 2 / K d - (∫ u, wKernel d 2 (alphaE {η, η'} (u : E d)) ∂(omega d)) +
      thetaCode {η, η'} := by
  have hE : ∀ x ∈ ({η, η'} : Finset (E d)), ‖x‖ = 1 := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hs := aux_integral_wKernel_split hE (Finset.insert_nonempty _ _)
    (m := fun x => max ⟪x, η⟫ ⟪x, η'⟫)
    ((continuous_id.inner continuous_const).max (continuous_id.inner continuous_const))
    (fun u => aux_maxCos_pair η η' u)
  have ha := aux_measurable_inner (d := d) η
  have ha' := aux_measurable_inner (d := d) η'
  have iM := aux_integrable_phiK (d := d) (ha.max ha')
  have im := aux_integrable_phiK (d := d) (ha.min ha')
  have i1 := aux_integrable_phiK (d := d) ha
  have i2 := aux_integrable_phiK (d := d) ha'
  have hsum : (∫ u, phiK d (max ⟪(u : E d), η⟫ ⟪(u : E d), η'⟫) ∂(omega d)) + Jpair d η η' =
      (∫ u, phiK d ⟪(u : E d), η⟫ ∂(omega d)) + ∫ u, phiK d ⟪(u : E d), η'⟫ ∂(omega d) := by
    unfold Jpair
    rw [← integral_add iM im, ← integral_add i1 i2]
    exact integral_congr_ae (ae_of_all _ fun u => phiK_max_two (phiK d) _ _)
  rw [Ecap_eq hd hη, Ecap_eq hd hη'] at hsum
  have h2 : (2 : ℝ) / K d = 1 / K d + 1 / K d := by ring
  linarith

/-- `J` on the acute side: `1/K − (1/π) ∫_0^{γ/2} Ĝ`, `γ ∈ (0, π/2]`, `d ≥ 3`. -/
theorem Jpair_eq_acute (hd : 3 ≤ d) {η η' : E d} (hη : ‖η‖ = 1) (hη' : ‖η'‖ = 1)
    (hγ : 0 < angle η η') (hγ' : angle η η' ≤ π / 2) :
    Jpair d η η' = 1 / K d - (∫ m in (0 : ℝ)..(angle η η' / 2), Ghat d m) / π := by
  have hp := Real.pi_pos
  rw [aux_Jpair_eq (by omega) hη hη', integral_wKernel_pair_acute hd hη hη' hγ hγ',
    thetaCode_pair_eq_acute hd hη hη' hγ (by linarith)]
  have hK := (K_pos d).ne'
  field_simp
  ring

/-- `J` on the obtuse side: `cot(γ/2)/π`, `γ ∈ [π/2, π)`, `d ≥ 3`. -/
theorem Jpair_eq_obtuse (hd : 3 ≤ d) {η η' : E d} (hη : ‖η‖ = 1) (hη' : ‖η'‖ = 1)
    (hγ : π / 2 ≤ angle η η') (hγ' : angle η η' < π) :
    Jpair d η η' = (Real.cos (angle η η' / 2) / Real.sin (angle η η' / 2)) / π := by
  have hp := Real.pi_pos
  rw [aux_Jpair_eq (by omega) hη hη', integral_wKernel_pair hd hη hη' hγ hγ',
    thetaCode_pair_eq hd hη hη' hγ hγ']
  ring

/-- `J = 0` for an antipodal pair (`min(a, −a) ≤ 0`). -/
theorem Jpair_antipodal {η η' : E d} (hη : ‖η‖ = 1) (hη' : ‖η'‖ = 1) (hγ : angle η η' = π) :
    Jpair d η η' = 0 := by
  obtain ⟨-, r, hr, rfl⟩ := angle_eq_pi_iff.1 hγ
  have hr1 : r = -1 := by
    rw [norm_smul, hη, mul_one, Real.norm_eq_abs, abs_of_neg hr] at hη'
    linarith
  subst hr1
  unfold Jpair
  have hz : ∀ u : sphere (0 : E d) 1,
      phiK d (min ⟪(u : E d), η⟫ ⟪(u : E d), (-1 : ℝ) • η⟫) = 0 := by
    intro u
    rw [inner_smul_right]
    unfold phiK
    rw [if_neg]
    intro h
    have h1 := (lt_min_iff.1 h).1
    have h2 := (lt_min_iff.1 h).2
    linarith
  simp_rw [hz]
  exact integral_zero _ _

/-- `∫_0^{π/4} Ĝ = π/K − 1` (`integral_Ghat_half_pi` minus `∫_{π/4}^{π/2} csc² = 1`, as in
`PairClosed.lean`'s `integral_Ghat_abs_sub`), `d ≥ 3`. The certificate uses it where an acute
panel overhangs `π/2`. -/
theorem integral_Ghat_quarter (hd : 3 ≤ d) :
    ∫ m in (0 : ℝ)..(π / 4), Ghat d m = π / K d - 1 := by
  have hp := Real.pi_pos
  have hc := continuous_Ghat hd
  have hii : ∀ a b : ℝ, IntervalIntegrable (Ghat d) volume a b :=
    fun a b => hc.intervalIntegrable a b
  have hsin : ∀ x ∈ uIcc (π / 4) (π / 2), 0 < Real.sin x := by
    intro x hx
    rw [uIcc_of_le (by linarith)] at hx
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2])
  have hcsc : ∫ x in π / 4..π / 2, Ghat d x = 1 := by
    have heq : EqOn (Ghat d) (fun x => 1 / Real.sin x ^ 2) (uIcc (π / 4) (π / 2)) := by
      intro x hx
      rw [uIcc_of_le (by linarith)] at hx
      rcases hx.2.lt_or_eq with hlt | heq
      · exact Ghat_eq_csc_sq hd hx.1 hlt
      · rw [heq, Ghat_eq_one hd le_rfl (by linarith)]
        simp [Real.sin_pi_div_two]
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
    · have h2 : Real.sqrt 2 / 2 ≠ 0 := by positivity
      simp [Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi_div_four,
        Real.sin_pi_div_four, h2]
    · refine ContinuousOn.intervalIntegrable ?_
      exact continuousOn_const.div (Real.continuous_sin.continuousOn.pow 2)
        fun x hx => pow_ne_zero 2 (hsin x hx).ne'
  rw [← integral_Ghat_half_pi hd, ← intervalIntegral.integral_add_adjacent_intervals
    (hii 0 (π / 4)) (hii (π / 4) (π / 2)), hcsc]
  ring

/-- The closed form of `J` as a function of the angle, both sides. -/
def Jcl (d : ℕ) (γ : ℝ) : ℝ :=
  if γ ≤ π / 2 then 1 / K d - (∫ m in (0 : ℝ)..(γ / 2), Ghat d m) / π
  else if γ < π then (Real.cos (γ / 2) / Real.sin (γ / 2)) / π else 0

theorem Jpair_eq_Jcl (hd : 3 ≤ d) {η η' : E d} (hη : ‖η‖ = 1) (hη' : ‖η'‖ = 1) (hne : η ≠ η') :
    Jpair d η η' = Jcl d (angle η η') := by
  have hp := Real.pi_pos
  have h0 := angle_pos_of_unit_ne hη hη' hne
  unfold Jcl
  by_cases h1 : angle η η' ≤ π / 2
  · rw [if_pos h1]
    exact Jpair_eq_acute hd hη hη' h0 h1
  · rw [if_neg h1]
    rcases (angle_le_pi η η').lt_or_eq with h2 | h2
    · rw [if_pos h2]
      exact Jpair_eq_obtuse hd hη hη' (by linarith) h2
    · rw [if_neg (by linarith)]
      exact Jpair_antipodal hη hη' h2

/-- The antipode on the unit sphere. -/
def antipode (d : ℕ) (u : sphere (0 : E d) 1) : sphere (0 : E d) 1 :=
  ⟨-(u : E d), by simpa using u.2⟩

/-- `ω` is antipodally invariant. -/
theorem omega_antipode (hd : 1 ≤ d) {S : Set (sphere (0 : E d) 1)} (hS : MeasurableSet S) :
    omega d (antipode d ⁻¹' S) = omega d S := by
  have hmap := omega_map_linearIsometryEquiv (d := d) (LinearIsometryEquiv.neg ℝ)
  have hF : Measurable (antipode d) :=
    ((continuous_subtype_val.neg).subtype_mk _).measurable
  have hmap' : (omega d).map (antipode d) = omega d := hmap
  rw [← Measure.map_apply hF hS, hmap']

/-- A hyperplane section of the sphere is `ω`-null (`d ≥ 2`). -/
theorem omega_inner_eq_zero (hd : 2 ≤ d) {η : E d} (hη : ‖η‖ = 1) :
    omega d {u : sphere (0 : E d) 1 | ⟪(u : E d), η⟫ = 0} = 0 := by
  have hη0 : η ≠ 0 := by rintro rfl; simp at hη
  exact omega_hyperplane_null hη0

/-- `θ(D) = ω{∀ η ∈ D, ⟨u, η⟩ ≤ 0}`. -/
private lemma aux_theta_eq_forall {D : Finset (E d)} (hD : D.Nonempty) :
    thetaCode D = (omega d).real {u : sphere (0 : E d) 1 | ∀ η ∈ D, ⟪(u : E d), η⟫ ≤ 0} := by
  unfold thetaCode
  congr 1
  ext u
  exact half_pi_le_alphaE_iff_forall hD _

/-- Antipodes and null great subspheres: `ω{∀ η ∈ D, ⟨u, η⟩ > 0} = θ(D)` for a nonempty code of
unit vectors (`d ≥ 2`). -/
private lemma aux_real_pos_eq_theta (hd : 2 ≤ d) {D : Finset (E d)} (hD : D.Nonempty)
    (hE : ∀ η ∈ D, ‖η‖ = 1) :
    (omega d).real {u : sphere (0 : E d) 1 | ∀ η ∈ D, 0 < ⟪(u : E d), η⟫} = thetaCode D := by
  rw [aux_theta_eq_forall hD]
  have hSm : MeasurableSet {u : sphere (0 : E d) 1 | ∀ η ∈ D, 0 < ⟪(u : E d), η⟫} := by
    have : {u : sphere (0 : E d) 1 | ∀ η ∈ D, 0 < ⟪(u : E d), η⟫} =
        ⋂ η ∈ D, {u : sphere (0 : E d) 1 | 0 < ⟪(u : E d), η⟫} := by
      ext u
      simp
    rw [this]
    exact Finset.measurableSet_biInter D fun η _ =>
      measurableSet_lt measurable_const (aux_measurable_inner η)
  have hanti := omega_antipode (by omega) hSm
  have hpre : antipode d ⁻¹' {u : sphere (0 : E d) 1 | ∀ η ∈ D, 0 < ⟪(u : E d), η⟫} =
      {u : sphere (0 : E d) 1 | ∀ η ∈ D, ⟪(u : E d), η⟫ < 0} := by
    ext u
    simp [antipode, inner_neg_left]
  rw [hpre] at hanti
  have hae : ∀ᵐ u : sphere (0 : E d) 1 ∂(omega d), ∀ η ∈ D, ⟪(u : E d), η⟫ ≠ 0 := by
    rw [Filter.eventually_all_finset]
    intro η hη
    have h0 := omega_inner_eq_zero hd (hE η hη)
    rw [measure_eq_zero_iff_ae_notMem] at h0
    filter_upwards [h0] with u hu
    exact hu
  have hcongr : omega d {u : sphere (0 : E d) 1 | ∀ η ∈ D, ⟪(u : E d), η⟫ < 0} =
      omega d {u : sphere (0 : E d) 1 | ∀ η ∈ D, ⟪(u : E d), η⟫ ≤ 0} := by
    refine measure_congr (Filter.eventuallyEqSet_iff.2 ?_)
    filter_upwards [hae] with u hu
    exact forall₂_congr fun η hη => ⟨le_of_lt, fun h => lt_of_le_of_ne h (hu η hη)⟩
  rw [measureReal_def, measureReal_def, ← hanti, hcongr]

/-- `R(E) = ∫ φ(min_j ⟪u, η_j⟫) dω`. -/
def Rtriple (d : ℕ) (η₁ η₂ η₃ : E d) : ℝ :=
  ∫ u, phiK d (min ⟪(u : E d), η₁⟫ (min ⟪(u : E d), η₂⟫ ⟪(u : E d), η₃⟫)) ∂(omega d)

/-- (N3R-DUAL) `θ(E) ≤ R(E)` for three unit vectors, `d ≥ 2`. -/
theorem Rtriple_ge_theta (hd : 2 ≤ d) {η₁ η₂ η₃ : E d} (h₁ : ‖η₁‖ = 1) (h₂ : ‖η₂‖ = 1)
    (h₃ : ‖η₃‖ = 1) : thetaCode {η₁, η₂, η₃} ≤ Rtriple d η₁ η₂ η₃ := by
  have hE : ∀ x ∈ ({η₁, η₂, η₃} : Finset (E d)), ‖x‖ = 1 := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  rw [← aux_real_pos_eq_theta hd (Finset.insert_nonempty _ _) hE]
  set S := {u : sphere (0 : E d) 1 | ∀ η ∈ ({η₁, η₂, η₃} : Finset (E d)), 0 < ⟪(u : E d), η⟫}
    with hSdef
  have hS : S = {u : sphere (0 : E d) 1 |
      0 < min ⟪(u : E d), η₁⟫ (min ⟪(u : E d), η₂⟫ ⟪(u : E d), η₃⟫)} := by
    ext u
    simp [hSdef, lt_min_iff]
  have ha₁ := aux_measurable_inner (d := d) η₁
  have ha₂ := aux_measurable_inner (d := d) η₂
  have ha₃ := aux_measurable_inner (d := d) η₃
  have hmin : Measurable fun u : sphere (0 : E d) 1 =>
      min ⟪(u : E d), η₁⟫ (min ⟪(u : E d), η₂⟫ ⟪(u : E d), η₃⟫) := ha₁.min (ha₂.min ha₃)
  have hSm : MeasurableSet S := by
    rw [hS]
    exact measurableSet_lt measurable_const hmin
  rw [← integral_indicator_one hSm]
  unfold Rtriple
  refine integral_mono ((integrable_const (1 : ℝ)).indicator hSm) (aux_integrable_phiK hmin)
    fun u => ?_
  by_cases hu : u ∈ S
  · rw [Set.indicator_of_mem hu, Pi.one_apply]
    rw [hS] at hu
    exact aux_one_le_phiK d hu
  · rw [Set.indicator_of_notMem hu]
    exact aux_phiK_nonneg d _

/-- `θ({η₁, η₂, η₃}) = (2π − γ₁₂ − γ₁₃ − γ₂₃)/(4π)` for three distinct unit vectors, `d ≥ 3`. -/
theorem theta_triple_eq (hd : 3 ≤ d) {η₁ η₂ η₃ : E d} (h₁ : ‖η₁‖ = 1) (h₂ : ‖η₂‖ = 1)
    (h₃ : ‖η₃‖ = 1) (h₁₂ : η₁ ≠ η₂) (h₁₃ : η₁ ≠ η₃) (h₂₃ : η₂ ≠ η₃) :
    thetaCode {η₁, η₂, η₃} =
      (2 * π - angle η₁ η₂ - angle η₁ η₃ - angle η₂ η₃) / (4 * π) := by
  have hp := Real.pi_pos
  have hd2 : 2 ≤ d := by omega
  -- the single and pair measures of the open half-spaces `{a_j > 0}`
  have hsingle : ∀ {η : E d}, ‖η‖ = 1 →
      (omega d).real {u : sphere (0 : E d) 1 | 0 < ⟪(u : E d), η⟫} = 1 / 2 := by
    intro η hη
    have hE : ∀ x ∈ ({η} : Finset (E d)), ‖x‖ = 1 := by
      intro x hx
      rw [Finset.mem_singleton] at hx
      rw [hx, hη]
    have h := aux_real_pos_eq_theta hd2 (Finset.singleton_nonempty η) hE
    rw [thetaCode_singleton_eq_half (by omega) hη] at h
    rw [← h]
    congr 1
    ext u
    simp
  have hpair : ∀ {η η' : E d}, ‖η‖ = 1 → ‖η'‖ = 1 → η ≠ η' →
      (omega d).real ({u : sphere (0 : E d) 1 | 0 < ⟪(u : E d), η⟫} ∩
        {u : sphere (0 : E d) 1 | 0 < ⟪(u : E d), η'⟫}) = (π - angle η η') / (2 * π) := by
    intro η η' hη hη' hne
    have hE : ∀ x ∈ ({η, η'} : Finset (E d)), ‖x‖ = 1 := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have h := aux_real_pos_eq_theta hd2 (Finset.insert_nonempty η {η'}) hE
    have hset : {u : sphere (0 : E d) 1 | 0 < ⟪(u : E d), η⟫} ∩
        {u : sphere (0 : E d) 1 | 0 < ⟪(u : E d), η'⟫} =
        {u : sphere (0 : E d) 1 | ∀ x ∈ ({η, η'} : Finset (E d)), 0 < ⟪(u : E d), x⟫} := by
      ext u
      simp
    rw [hset, h]
    rcases (angle_le_pi η η').lt_or_eq with hlt | heq
    · exact thetaCode_pair_eq_acute hd hη hη' (angle_pos_of_unit_ne hη hη' hne) hlt
    · rw [thetaCode_pair_eq_zero_of_antipodal hη hη' heq, heq, sub_self, zero_div]
  have hE3 : ∀ x ∈ ({η₁, η₂, η₃} : Finset (E d)), ‖x‖ = 1 := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have htriple := aux_real_pos_eq_theta hd2 (Finset.insert_nonempty η₁ {η₂, η₃}) hE3
  set P₁ := {u : sphere (0 : E d) 1 | 0 < ⟪(u : E d), η₁⟫} with hP₁def
  set P₂ := {u : sphere (0 : E d) 1 | 0 < ⟪(u : E d), η₂⟫} with hP₂def
  set P₃ := {u : sphere (0 : E d) 1 | 0 < ⟪(u : E d), η₃⟫} with hP₃def
  have hP₁ : MeasurableSet P₁ := measurableSet_lt measurable_const (aux_measurable_inner η₁)
  have hP₂ : MeasurableSet P₂ := measurableSet_lt measurable_const (aux_measurable_inner η₂)
  have hP₃ : MeasurableSet P₃ := measurableSet_lt measurable_const (aux_measurable_inner η₃)
  have hset3 : {u : sphere (0 : E d) 1 | ∀ x ∈ ({η₁, η₂, η₃} : Finset (E d)),
      0 < ⟪(u : E d), x⟫} = P₁ ∩ (P₂ ∩ P₃) := by
    ext u
    simp [hP₁def, hP₂def, hP₃def]
  rw [hset3] at htriple
  -- `θ(E)` is the complement of `P₁ ∪ P₂ ∪ P₃`
  have hcompl : thetaCode {η₁, η₂, η₃} = 1 - (omega d).real (P₁ ∪ (P₂ ∪ P₃)) := by
    rw [aux_theta_eq_forall (Finset.insert_nonempty _ _)]
    have hset : {u : sphere (0 : E d) 1 | ∀ x ∈ ({η₁, η₂, η₃} : Finset (E d)),
        ⟪(u : E d), x⟫ ≤ 0} = (P₁ ∪ (P₂ ∪ P₃))ᶜ := by
      ext u
      simp [hP₁def, hP₂def, hP₃def]
    have hu : (omega d).real univ = 1 := by
      rw [measureReal_def, omega_univ (by omega), ENNReal.toReal_one]
    rw [hset, measureReal_compl (hP₁.union (hP₂.union hP₃)), hu]
  -- inclusion–exclusion
  have e1 := measureReal_union_add_inter (μ := omega d) (s := P₁) (hP₂.union hP₃)
  have e2 := measureReal_union_add_inter (μ := omega d) (s := P₂) hP₃
  rw [Set.inter_union_distrib_left] at e1
  have e3 := measureReal_union_add_inter (μ := omega d) (s := P₁ ∩ P₂) (hP₁.inter hP₃)
  have hset4 : P₁ ∩ P₂ ∩ (P₁ ∩ P₃) = P₁ ∩ (P₂ ∩ P₃) := by
    ext u
    simp only [Set.mem_inter_iff]
    tauto
  rw [hset4, htriple, hpair h₁ h₂ h₁₂, hpair h₁ h₃ h₁₃] at e3
  rw [hpair h₂ h₃ h₂₃, hsingle h₂, hsingle h₃] at e2
  rw [hsingle h₁] at e1
  have hθ2 : 2 * thetaCode {η₁, η₂, η₃} = -1 / 2 + (π - angle η₁ η₂) / (2 * π) +
      (π - angle η₁ η₃) / (2 * π) + (π - angle η₂ η₃) / (2 * π) := by
    linarith
  rw [eq_div_iff (by positivity)]
  have hpne := hp.ne'
  field_simp at hθ2
  linarith

/-- (N3-EXACT) integrated: `∫ w_2(α_E) dω = 3/K − Σ J + R + θ(E)`, `d ≥ 2`. -/
theorem integral_wKernel_triple (hd : 2 ≤ d) {η₁ η₂ η₃ : E d} (h₁ : ‖η₁‖ = 1) (h₂ : ‖η₂‖ = 1)
    (h₃ : ‖η₃‖ = 1) :
    ∫ u, wKernel d 2 (alphaE {η₁, η₂, η₃} (u : E d)) ∂(omega d) =
      3 / K d - (Jpair d η₁ η₂ + Jpair d η₁ η₃ + Jpair d η₂ η₃) + Rtriple d η₁ η₂ η₃ +
        thetaCode {η₁, η₂, η₃} := by
  have hE : ∀ x ∈ ({η₁, η₂, η₃} : Finset (E d)), ‖x‖ = 1 := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hs := aux_integral_wKernel_split hE (Finset.insert_nonempty _ _)
    (m := fun x => max ⟪x, η₁⟫ (max ⟪x, η₂⟫ ⟪x, η₃⟫))
    ((continuous_id.inner continuous_const).max
      ((continuous_id.inner continuous_const).max (continuous_id.inner continuous_const)))
    (fun u => aux_maxCos_triple η₁ η₂ η₃ u)
  rw [hs]
  have ha₁ := aux_measurable_inner (d := d) η₁
  have ha₂ := aux_measurable_inner (d := d) η₂
  have ha₃ := aux_measurable_inner (d := d) η₃
  have iM := aux_integrable_phiK (d := d) (ha₁.max (ha₂.max ha₃))
  have i1 := aux_integrable_phiK (d := d) ha₁
  have i2 := aux_integrable_phiK (d := d) ha₂
  have i3 := aux_integrable_phiK (d := d) ha₃
  have i12 := aux_integrable_phiK (d := d) (ha₁.min ha₂)
  have i13 := aux_integrable_phiK (d := d) (ha₁.min ha₃)
  have i23 := aux_integrable_phiK (d := d) (ha₂.min ha₃)
  have i123 := aux_integrable_phiK (d := d) (ha₁.min (ha₂.min ha₃))
  have key : (∫ u, phiK d (max ⟪(u : E d), η₁⟫ (max ⟪(u : E d), η₂⟫ ⟪(u : E d), η₃⟫))
      ∂(omega d)) + Jpair d η₁ η₂ + Jpair d η₁ η₃ + Jpair d η₂ η₃ =
      (∫ u, phiK d ⟪(u : E d), η₁⟫ ∂(omega d)) + (∫ u, phiK d ⟪(u : E d), η₂⟫ ∂(omega d)) +
        (∫ u, phiK d ⟪(u : E d), η₃⟫ ∂(omega d)) + Rtriple d η₁ η₂ η₃ := by
    unfold Jpair Rtriple
    set fM := fun u : sphere (0 : E d) 1 =>
      phiK d (max ⟪(u : E d), η₁⟫ (max ⟪(u : E d), η₂⟫ ⟪(u : E d), η₃⟫))
    set f1 := fun u : sphere (0 : E d) 1 => phiK d ⟪(u : E d), η₁⟫
    set f2 := fun u : sphere (0 : E d) 1 => phiK d ⟪(u : E d), η₂⟫
    set f3 := fun u : sphere (0 : E d) 1 => phiK d ⟪(u : E d), η₃⟫
    set f12 := fun u : sphere (0 : E d) 1 => phiK d (min ⟪(u : E d), η₁⟫ ⟪(u : E d), η₂⟫)
    set f13 := fun u : sphere (0 : E d) 1 => phiK d (min ⟪(u : E d), η₁⟫ ⟪(u : E d), η₃⟫)
    set f23 := fun u : sphere (0 : E d) 1 => phiK d (min ⟪(u : E d), η₂⟫ ⟪(u : E d), η₃⟫)
    set f123 := fun u : sphere (0 : E d) 1 =>
      phiK d (min ⟪(u : E d), η₁⟫ (min ⟪(u : E d), η₂⟫ ⟪(u : E d), η₃⟫))
    have j1 : Integrable (fun u => fM u + f12 u) (omega d) := iM.add i12
    have j2 : Integrable (fun u => fM u + f12 u + f13 u) (omega d) := j1.add i13
    have k1 : Integrable (fun u => f1 u + f2 u) (omega d) := i1.add i2
    have k2 : Integrable (fun u => f1 u + f2 u + f3 u) (omega d) := k1.add i3
    rw [← integral_add iM i12, ← integral_add j1 i13, ← integral_add j2 i23,
      ← integral_add i1 i2, ← integral_add k1 i3, ← integral_add k2 i123]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    have := phiK_max_three (phiK d) ⟪(u : E d), η₁⟫ ⟪(u : E d), η₂⟫ ⟪(u : E d), η₃⟫
    simp only [Pi.add_apply]
    linarith
  rw [Ecap_eq hd h₁, Ecap_eq hd h₂, Ecap_eq hd h₃] at key
  have h3 : (3 : ℝ) / K d = 1 / K d + 1 / K d + 1 / K d := by ring
  linarith

/-- The stage-1 summand `F(γ) = 1/3 + (2 + K)(2π/3 − γ)/(4π) − K Jcl(γ)`. -/
def Fgam (d : ℕ) (γ : ℝ) : ℝ :=
  1 / 3 + (2 + K d) * (2 * π / 3 - γ) / (4 * π) - K d * Jcl d γ

/-- **The bridge**: `Σ F(γ_ij) ≤ 𝔐({η₁, η₂, η₃}, 2)` for three distinct unit vectors, `d ≥ 3`. -/
theorem Mnear_triple_ge (hd : 3 ≤ d) {η₁ η₂ η₃ : E d} (h₁ : ‖η₁‖ = 1) (h₂ : ‖η₂‖ = 1)
    (h₃ : ‖η₃‖ = 1) (h₁₂ : η₁ ≠ η₂) (h₁₃ : η₁ ≠ η₃) (h₂₃ : η₂ ≠ η₃) :
    Fgam d (angle η₁ η₂) + Fgam d (angle η₁ η₃) + Fgam d (angle η₂ η₃) ≤
      Mnear d {η₁, η₂, η₃} 2 := by
  have hp := Real.pi_pos
  have hK := K_pos d
  have hR := Rtriple_ge_theta (by omega) h₁ h₂ h₃
  have hθ := theta_triple_eq hd h₁ h₂ h₃ h₁₂ h₁₃ h₂₃
  unfold Mnear
  rw [integral_wKernel_triple (by omega) h₁ h₂ h₃, Jpair_eq_Jcl hd h₁ h₂ h₁₂,
    Jpair_eq_Jcl hd h₁ h₃ h₁₃, Jpair_eq_Jcl hd h₂ h₃ h₂₃]
  unfold Fgam
  set θ := thetaCode {η₁, η₂, η₃}
  set R := Rtriple d η₁ η₂ η₃
  have key : K d * (3 / K d - (Jcl d (angle η₁ η₂) + Jcl d (angle η₁ η₃) +
      Jcl d (angle η₂ η₃)) + R + θ) + (2 - K d) * θ - 2 -
      ((1 / 3 + (2 + K d) * (2 * π / 3 - angle η₁ η₂) / (4 * π) - K d * Jcl d (angle η₁ η₂)) +
        (1 / 3 + (2 + K d) * (2 * π / 3 - angle η₁ η₃) / (4 * π) -
          K d * Jcl d (angle η₁ η₃)) +
        (1 / 3 + (2 + K d) * (2 * π / 3 - angle η₂ η₃) / (4 * π) -
          K d * Jcl d (angle η₂ η₃))) = K d * (R - θ) := by
    rw [hθ]
    field_simp
    ring
  have hnn := mul_nonneg hK.le (sub_nonneg.2 hR)
  linarith

#print axioms wKernel_arccos_eq_phiK
#print axioms phiK_max_two
#print axioms phiK_max_three
#print axioms Ecap_eq
#print axioms Jpair_eq_acute
#print axioms Jpair_eq_obtuse
#print axioms Jpair_antipodal
#print axioms integral_Ghat_quarter
#print axioms Jpair_eq_Jcl
#print axioms omega_antipode
#print axioms omega_inner_eq_zero
#print axioms Rtriple_ge_theta
#print axioms theta_triple_eq
#print axioms integral_wKernel_triple
#print axioms Mnear_triple_ge

end Sausage.Cert1D
