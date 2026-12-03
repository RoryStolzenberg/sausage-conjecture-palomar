module

public import SausageLean.Small.DischargeCore

@[expose] public section

/-!
# The shadow-path proof of DP soundness

`dp_sound_path` says: for every code `E` of the class `ℰ`
there is a path of the discrete programme — the SHADOW of `E`, `ȷ_i = ⌊u_i/h⌋` with
`u_i = C_d⁻¹(G_E(x_i)) − x_i` — whose cost satisfies `s + cost − Δ ≤ ∫ φ(α_E) dω`. This file
proves it in the paper's two steps:

* **the shadow is a path** — the constraints (i)–(iv): `G = k C_d`
  at `γ/2`, `G ≤ k C_d` (Boole), the Lévy constraint `u_i ≤ u_{i+1}` (`levy_code`), the hole
  constraint `G(x) ≤ 1 − C_d(θ₀ − x)`;
* **comparison** — `∫ φ(α_E) ≥ k ∫_0^{γ/2} φ dC_d + Σ_{i ≤ q} b_i (G(x_{i+1}) − G(x_i))` (the band
  decomposition with `b_i ≤ φ` on each band and `G(x_{q+1}) = 1`), and summation by parts with
  `|Ĝ_i(ȷ_i) − G(x_i)| ≤ g_i`.

The first section collects the facts about `C_d⁻¹`, `G_E` and the angle law used on the way;
they are stated publicly (the kin in `HighArity.lean` are private to that file).
-/

open MeasureTheory Metric Set InnerProductGeometry Function
open scoped RealInnerProductSpace Real

noncomputable section

namespace Sausage

/-! ### `C_d⁻¹` -/

private lemma aux_sh_bdd (d : ℕ) (s : ℝ) :
    BddAbove {r : ℝ | 0 ≤ r ∧ r ≤ π ∧ capMeasure d r ≤ s} :=
  ⟨π, fun _ hr => hr.2.1⟩

/-- `C_d(r) ≥ 0` on `[0, π]`. -/
theorem capMeasure_nonneg' {d : ℕ} (hd : 2 ≤ d) {r : ℝ} (hr0 : 0 ≤ r) (hrπ : r ≤ π) :
    0 ≤ capMeasure d r := by
  have := capMeasure_mono hd ⟨le_rfl, Real.pi_pos.le⟩ ⟨hr0, hrπ⟩ hr0
  rwa [capMeasure_zero] at this

/-- `C_d(r) ≤ 1` on `[0, π]`. -/
theorem capMeasure_le_one' {d : ℕ} (hd : 2 ≤ d) {r : ℝ} (hr0 : 0 ≤ r) (hrπ : r ≤ π) :
    capMeasure d r ≤ 1 := by
  have := capMeasure_mono hd ⟨hr0, hrπ⟩ ⟨Real.pi_pos.le, le_rfl⟩ hrπ
  rwa [capMeasure_pi hd] at this

theorem capInv_le_pi (d : ℕ) (s : ℝ) : capInv d s ≤ π := by
  unfold capInv
  rcases Set.eq_empty_or_nonempty {r : ℝ | 0 ≤ r ∧ r ≤ π ∧ capMeasure d r ≤ s} with h | h
  · rw [h, Real.sSup_empty]; exact Real.pi_pos.le
  · exact csSup_le h fun r hr => hr.2.1

/-- `r ≤ C_d⁻¹(s)` whenever `r ∈ [0, π]` has `C_d(r) ≤ s`. -/
theorem le_capInv_of_capMeasure_le {d : ℕ} {s r : ℝ} (hr0 : 0 ≤ r) (hrπ : r ≤ π)
    (hrs : capMeasure d r ≤ s) : r ≤ capInv d s :=
  le_csSup (aux_sh_bdd d s) ⟨hr0, hrπ, hrs⟩

theorem capInv_nonneg {d : ℕ} {s : ℝ} (hs : 0 ≤ s) : 0 ≤ capInv d s :=
  le_capInv_of_capMeasure_le le_rfl Real.pi_pos.le (by rw [capMeasure_zero]; exact hs)

/-- `C_d⁻¹(s) ≤ r` whenever `r ∈ [0, π]` has `s ≤ C_d(r)` (and `s ≥ 0`). -/
theorem capInv_le_of_le_capMeasure {d : ℕ} (hd : 2 ≤ d) {s r : ℝ} (hs : 0 ≤ s) (hr0 : 0 ≤ r)
    (hrπ : r ≤ π) (hsr : s ≤ capMeasure d r) : capInv d s ≤ r := by
  unfold capInv
  refine csSup_le ⟨0, le_rfl, Real.pi_pos.le, by rw [capMeasure_zero]; exact hs⟩
    fun r' hr' => ?_
  exact ((capMeasure_strictMonoOn hd).le_iff_le ⟨hr'.1, hr'.2.1⟩ ⟨hr0, hrπ⟩).1 (hr'.2.2.trans hsr)

/-- `C_d(C_d⁻¹(s)) = s` for `s ∈ [0, 1]`. -/
theorem capMeasure_capInv {d : ℕ} (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    capMeasure d (capInv d s) = s := by
  have hc := capMeasure_continuous hd
  set S := {r : ℝ | 0 ≤ r ∧ r ≤ π ∧ capMeasure d r ≤ s} with hS
  have hne : S.Nonempty := ⟨0, le_rfl, Real.pi_pos.le, by rw [capMeasure_zero]; exact hs0⟩
  have hcl : IsClosed S :=
    (isClosed_le continuous_const continuous_id).inter
      ((isClosed_le continuous_id continuous_const).inter (isClosed_le hc continuous_const))
  have hmem : capInv d s ∈ S := hcl.csSup_mem hne (aux_sh_bdd d s)
  obtain ⟨hρ0, hρπ, hρs⟩ := hmem
  have hIVT := intermediate_value_Icc hρπ hc.continuousOn
  obtain ⟨r, ⟨hr1, hr2⟩, hrs⟩ := hIVT ⟨hρs, by rw [capMeasure_pi hd]; exact hs1⟩
  have hrle : r ≤ capInv d s := le_capInv_of_capMeasure_le (hρ0.trans hr1) hr2 hrs.le
  rw [le_antisymm hrle hr1] at hrs
  exact hrs

/-- `C_d⁻¹(C_d(ρ)) = ρ` for `ρ ∈ [0, π]`. -/
theorem capInv_capMeasure {d : ℕ} (hd : 2 ≤ d) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρπ : ρ ≤ π) :
    capInv d (capMeasure d ρ) = ρ :=
  le_antisymm (capInv_le_of_le_capMeasure hd (capMeasure_nonneg' hd hρ0 hρπ) hρ0 hρπ le_rfl)
    (le_capInv_of_capMeasure_le hρ0 hρπ le_rfl)

/-! ### `G_E`: the one-cap floor, Boole, Lévy, the hole -/

theorem G_nonneg {d : ℕ} (Ecode : Finset (E d)) (x : ℝ) : 0 ≤ G Ecode x := measureReal_nonneg

theorem G_le_one {d : ℕ} (hd : 1 ≤ d) (Ecode : Finset (E d)) (x : ℝ) : G Ecode x ≤ 1 := by
  unfold G
  calc (omega d).real _ ≤ (omega d).real univ := measureReal_mono (subset_univ _)
    _ = 1 := by rw [measureReal_def, omega_univ hd, ENNReal.toReal_one]

theorem measurableSet_sublevel_alphaE {d : ℕ} (Ecode : Finset (E d)) (x : ℝ) :
    MeasurableSet {u : sphere (0 : E d) 1 | alphaE Ecode (u : E d) ≤ x} :=
  (isClosed_sublevel_alphaE Ecode x).measurableSet

/-- **Constraint (ii), lower half**: one cap, `C_d(x) ≤ G_E(x)` for a nonempty unit code. -/
theorem capMeasure_le_G {d : ℕ} (hd : 2 ≤ d) {Ecode : Finset (E d)} (hne : Ecode.Nonempty)
    (hE : ∀ η ∈ Ecode, ‖η‖ = 1) {x : ℝ} (hx0 : 0 ≤ x) (hxπ : x ≤ π) :
    capMeasure d x ≤ G Ecode x := by
  obtain ⟨η, hη⟩ := id hne
  rw [← omega_cap hd (hE η hη) hx0 hxπ, G]
  refine measureReal_mono fun u hu => ?_
  change angle (u : E d) η ≤ x at hu
  change alphaE Ecode (u : E d) ≤ x
  simp only [alphaE, hne, dite_true]
  exact (Finset.inf'_le _ hη).trans hu

/-- **Constraint (ii)**: Boole, `G_E(x) ≤ |E| C_d(x)`. -/
theorem G_le_card_mul_capMeasure {d : ℕ} (hd : 2 ≤ d) {Ecode : Finset (E d)}
    (hne : Ecode.Nonempty) (hE : ∀ η ∈ Ecode, ‖η‖ = 1) {x : ℝ} (hx0 : 0 ≤ x) (hxπ : x ≤ π) :
    G Ecode x ≤ Ecode.card * capMeasure d x := by
  rw [G, sublevel_alphaE_eq_biUnion_cap Ecode hne]
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  rw [Finset.sum_congr rfl fun η hη => omega_cap hd (hE η hη) hx0 hxπ, Finset.sum_const,
    nsmul_eq_mul]

/-- **Constraint (iii) in the `U`-form**: `U(x) = C_d⁻¹(G(x)) − x` is non-decreasing where
`G < 1` (from `levy_code`, i.e. the isoperimetric inequality). -/
theorem levy_U {d : ℕ} (hd : 2 ≤ d) {Ecode : Finset (E d)} (hne : Ecode.Nonempty)
    (hE : ∀ η ∈ Ecode, ‖η‖ = 1) {x y : ℝ} (hx0 : 0 ≤ x) (hxy : x < y) (hyπ : y ≤ π)
    (hGy : G Ecode y < 1) :
    capInv d (G Ecode x) - x ≤ capInv d (G Ecode y) - y := by
  have hd1 : 1 ≤ d := by omega
  set r := capInv d (G Ecode x) with hr
  have hr0 : 0 ≤ r := capInv_nonneg (G_nonneg _ _)
  have hrπ : r ≤ π := capInv_le_pi _ _
  have hCr : capMeasure d r = G Ecode x := capMeasure_capInv hd (G_nonneg _ _) (G_le_one hd1 _ _)
  obtain ⟨η, hη⟩ := id hne
  have he := hE η hη
  have hrlt : r < π := lt_of_le_of_ne hrπ fun h => by
    rw [h, capMeasure_pi hd] at hCr
    have := G_mono Ecode hxy.le
    linarith
  by_cases hrε : r + (y - x) ≤ π
  · have h := levy_code hd Ecode hne hE hx0 he hr0 hrπ hCr (by linarith) hrε
    rw [show x + (y - x) = y by ring] at h
    have := le_capInv_of_capMeasure_le (by linarith) hrε h
    linarith
  · exfalso
    push Not at hrε
    have h := levy_code hd Ecode hne hE hx0 he hr0 hrπ hCr (ε := π - r) (by linarith)
      (by linarith)
    rw [show r + (π - r) = π by ring, capMeasure_pi hd] at h
    have : G Ecode (x + (π - r)) ≤ G Ecode y := G_mono Ecode (by linarith)
    linarith

/-- **Constraint (iv)**: a point `u*` with `α_E(u*) ≥ θ₀` gives `G_E(x) ≤ 1 − C_d(θ₀ − x)`
for `0 ≤ x ≤ θ₀`: the sublevel set `{α_E ≤ x}` misses the open cap of radius `θ₀ − x` about
`u*` (`α_E` is `1`-Lipschitz), whose boundary is null. -/
theorem G_le_of_hole {d : ℕ} (hd : 2 ≤ d) (Ecode : Finset (E d)) {u : sphere (0 : E d) 1}
    {θ0 : ℝ} (hθ : θ0 ≤ alphaE Ecode (u : E d)) (hθπ : θ0 ≤ π) {x : ℝ} (hx0 : 0 ≤ x)
    (hxθ : x ≤ θ0) : G Ecode x ≤ 1 - capMeasure d (θ0 - x) := by
  have hd1 : 1 ≤ d := by omega
  have hu1 : ‖(u : E d)‖ = 1 := norm_eq_of_mem_sphere u
  have hu0 : (u : E d) ≠ 0 := by rw [← norm_ne_zero_iff, hu1]; norm_num
  set r := θ0 - x with hr
  have hr0 : 0 ≤ r := by linarith
  have hrπ : r ≤ π := by linarith
  have hsub : {w : sphere (0 : E d) 1 | alphaE Ecode (w : E d) ≤ x} ⊆
      (cap (u : E d) r)ᶜ ∪ {w : sphere (0 : E d) 1 | angle (w : E d) (u : E d) = r} := by
    intro w hw
    have hw' : alphaE Ecode (w : E d) ≤ x := hw
    have hw0 : (w : E d) ≠ 0 := by
      rw [← norm_ne_zero_iff, norm_eq_of_mem_sphere w]; norm_num
    have hlip := alphaE_le_alphaE_add_angle Ecode hu0 hw0
    rw [angle_comm] at hlip
    have hge : r ≤ angle (w : E d) (u : E d) := by linarith
    rcases hge.lt_or_eq with hlt | heq
    · exact Or.inl (not_le.2 hlt)
    · exact Or.inr heq.symm
  calc G Ecode x ≤ (omega d).real ((cap (u : E d) r)ᶜ ∪
        {w : sphere (0 : E d) 1 | angle (w : E d) (u : E d) = r}) := measureReal_mono hsub
    _ ≤ (omega d).real (cap (u : E d) r)ᶜ +
        (omega d).real {w : sphere (0 : E d) 1 | angle (w : E d) (u : E d) = r} :=
        measureReal_union_le _ _
    _ = 1 - capMeasure d r := by
        rw [measureReal_compl (isClosed_cap _ _).measurableSet, omega_cap hd hu1 hr0 hrπ,
          measureReal_def (s := univ), omega_univ hd1, ENNReal.toReal_one,
          measureReal_def, omega_angle_eq_null hd hu1 hr0 hrπ, ENNReal.toReal_zero, add_zero]

/-- Inside the cap of radius `γ/2` about a point of a code at separation `γ`, the nearest-point
angle is the angle to that point. -/
theorem alphaE_eq_angle_of_sep {d : ℕ} (Ecode : Finset (E d)) {γ : ℝ} (hsep : Separated Ecode γ)
    {η : E d} (hη : η ∈ Ecode) {u : E d} (hu : angle u η ≤ γ / 2) :
    alphaE Ecode u = angle u η := by
  have hne : Ecode.Nonempty := ⟨η, hη⟩
  simp only [alphaE, hne, dite_true]
  refine le_antisymm (Finset.inf'_le _ hη) (Finset.le_inf' _ _ fun η' hη' => ?_)
  by_cases h : η' = η
  · subst h; exact le_rfl
  · have h1 := hsep η hη η' hη' (Ne.symm h)
    have h2 := angle_le_angle_add_angle η u η'
    rw [angle_comm η u] at h2
    linarith

/-! ### The angle law on a cap -/

/-- The angle to a unit vector, as a measurable function on the sphere (`α_{{e}}`). -/
theorem measurable_angle_sphere {d : ℕ} (e : E d) :
    Measurable fun u : sphere (0 : E d) 1 => angle (u : E d) e := by
  have := measurable_alphaE ({e} : Finset (E d))
  simpa [alphaE] using this

/-- **The angle law on a cap**: for a bounded measurable `f`, unit `e` and `x ∈ [0, π]`,
`∫_{cap(e, x)} f(∠(u, e)) dω = ∫_0^x f(t) C_d′(t) dt` (`integral_angle_eq` on the sphere, with
the indicator of `(−∞, x]`). -/
theorem integral_cap_angle {d : ℕ} (hd : 2 ≤ d) {e : E d} (he : ‖e‖ = 1) {f : ℝ → ℝ}
    (hf : Measurable f) {M : ℝ} (hM : ∀ t, |f t| ≤ M) {x : ℝ} (hx0 : 0 ≤ x) (hxπ : x ≤ π) :
    ∫ u in cap e x, f (angle (u : E d) e) ∂(omega d) = ∫ t in (0 : ℝ)..x, f t * capDensity d t := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hind := integral_angle_eq hd he (f := ({t : ℝ | t ≤ x}).indicator f)
    (hf.indicator measurableSet_Iic) (M := M) (fun t _ => by
      simp only [Set.indicator_apply, mem_setOf_eq]
      split_ifs
      · exact hM t
      · rw [abs_zero]; exact hM0)
  have hleft : ∫ u, ({t : ℝ | t ≤ x}).indicator f (angle (u : E d) e) ∂(omega d) =
      ∫ u in cap e x, f (angle (u : E d) e) ∂(omega d) := by
    rw [← integral_indicator (isClosed_cap e x).measurableSet]
    rfl
  rw [hleft] at hind
  have hnum : ∫ t in (0 : ℝ)..π, ({t : ℝ | t ≤ x}).indicator f t * Real.sin t ^ (d - 2) =
      ∫ t in (0 : ℝ)..π, ({t : ℝ | t ≤ x}).indicator (fun t => f t * Real.sin t ^ (d - 2)) t :=
    intervalIntegral.integral_congr fun t _ => by
      simp only [Set.indicator_apply, mem_setOf_eq]
      split_ifs <;> simp
  rw [hind, hnum, intervalIntegral.integral_indicator ⟨hx0, hxπ⟩, ← intervalIntegral.integral_div]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [capDensity]
  ring

/-- **Constraint (i), integrated**: for a code at separation `γ ∈ (0, π]`,
`∫_{α_E ≤ γ/2} φ(α_E) dω = |E| ∫_0^{γ/2} φ(t) C_d′(t) dt`. The caps of radius `γ/2` meet only in
null sets (their boundaries), and on each `α_E` is the angle to its centre. -/
theorem integral_sublevel_half_sep {d : ℕ} (hd : 2 ≤ d) {Ecode : Finset (E d)}
    (hne : Ecode.Nonempty) (hE : ∀ η ∈ Ecode, ‖η‖ = 1) {γ : ℝ} (hγ0 : 0 < γ) (hγπ : γ ≤ π)
    (hsep : Separated Ecode γ) {φ : ℝ → ℝ} (hφ : Measurable φ) {M : ℝ} (hM : ∀ t, |φ t| ≤ M) :
    ∫ u in {u : sphere (0 : E d) 1 | alphaE Ecode (u : E d) ≤ γ / 2},
        φ (alphaE Ecode (u : E d)) ∂(omega d) =
      Ecode.card * ∫ t in (0 : ℝ)..γ / 2, φ t * capDensity d t := by
  classical
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hγ2 : 0 ≤ γ / 2 := by linarith
  have hγ2π : γ / 2 ≤ π := by linarith
  -- the open caps `{∠(·, η) < γ/2}`
  set O : E d → Set (sphere (0 : E d) 1) := fun η => {u | angle (u : E d) η < γ / 2} with hO
  have hOmeas : ∀ η, MeasurableSet (O η) := fun η =>
    measurableSet_lt (measurable_angle_sphere η) measurable_const
  have hOdisj : Set.Pairwise (↑Ecode) (Disjoint on O) := by
    intro η hη η' hη' hne'
    rw [Function.onFun, Set.disjoint_left]
    intro u hu hu'
    have h1 : angle (u : E d) η < γ / 2 := hu
    have h2 : angle (u : E d) η' < γ / 2 := hu'
    have h3 := hsep η hη η' hη' hne'
    have h4 := angle_le_angle_add_angle η (u : E d) η'
    rw [angle_comm η (u : E d)] at h4
    linarith
  -- the closed cap and the open cap differ by a null boundary
  have hOae : ∀ η ∈ Ecode, O η =ᵐ[omega d] cap η (γ / 2) := by
    intro η hη
    rw [ae_eq_set]
    refine ⟨measure_mono_null (fun u ⟨h1, h2⟩ =>
        (h2 (le_of_lt (show angle (u : E d) η < γ / 2 from h1))).elim)
        (measure_empty (μ := omega d)),
      measure_mono_null ?_ (omega_angle_eq_null hd (hE η hη) hγ2 hγ2π)⟩
    rintro u ⟨h1, h2⟩
    have h1' : angle (u : E d) η ≤ γ / 2 := h1
    have h2' : ¬ angle (u : E d) η < γ / 2 := h2
    exact le_antisymm h1' (not_lt.1 h2')
  have hUae : (⋃ η ∈ Ecode, O η) =ᵐ[omega d]
      {u : sphere (0 : E d) 1 | alphaE Ecode (u : E d) ≤ γ / 2} := by
    rw [sublevel_alphaE_eq_biUnion_cap Ecode hne]
    exact ae_eq_set_biUnion Ecode.countable_toSet hOae
  -- integrability on the sphere
  have hint : Integrable (fun u : sphere (0 : E d) 1 => φ (alphaE Ecode (u : E d))) (omega d) :=
    Integrable.of_bound (hφ.comp (measurable_alphaE Ecode)).aestronglyMeasurable M
      (Filter.Eventually.of_forall fun u => by rw [Real.norm_eq_abs]; exact hM _)
  rw [← setIntegral_congr_set hUae, integral_biUnion_finset Ecode (fun η _ => hOmeas η) hOdisj
    (fun η _ => hint.integrableOn)]
  -- each open cap: the closed cap, on which `α_E = ∠(·, η)`, then the angle law
  have hcap : ∀ η ∈ Ecode, ∫ u in O η, φ (alphaE Ecode (u : E d)) ∂(omega d) =
      ∫ t in (0 : ℝ)..γ / 2, φ t * capDensity d t := by
    intro η hη
    rw [setIntegral_congr_set (hOae η hη)]
    rw [← integral_cap_angle hd (hE η hη) hφ hM hγ2 hγ2π]
    refine setIntegral_congr_fun (isClosed_cap _ _).measurableSet fun u hu => ?_
    rw [alphaE_eq_angle_of_sep Ecode hsep hη hu]
  rw [Finset.sum_congr rfl hcap, Finset.sum_const, nsmul_eq_mul]

/-! ### Summation by parts and the `C_d′` supremum bound -/

/-- `Σ_{i<q} b_i (δ_{i+1} − δ_i) − b_q δ_q = −b_0 δ_0 + Σ_{i=1}^{q} (b_{i−1} − b_i) δ_i`
(the proof of DP soundness). -/
theorem sum_by_parts (b δ : ℕ → ℝ) (q : ℕ) :
    ∑ i ∈ Finset.range q, b i * (δ (i + 1) - δ i) - b q * δ q =
      -(b 0 * δ 0) + ∑ i ∈ Finset.Ico 1 (q + 1), (b (i - 1) - b i) * δ i := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.sum_range_succ, Finset.sum_Ico_succ_top (by omega), show q + 1 - 1 = q by omega]
    linear_combination ih

/-- `C_d(b) − C_d(a) ≤ (b − a) · sup_{[lo, hi]} C_d′` for `lo ≤ a ≤ b ≤ hi`. -/
theorem capMeasure_sub_le_mul_sSup (d : ℕ) {a b lo hi : ℝ} (hla : lo ≤ a) (hab : a ≤ b)
    (hbh : b ≤ hi) :
    capMeasure d b - capMeasure d a ≤ (b - a) * sSup (capDensity d '' Icc lo hi) := by
  have hZ := integral_sin_pow_pos d
  have hcont : Continuous (capDensity d) := (Real.continuous_sin.pow _).div_const _
  have hbdd : BddAbove (capDensity d '' Icc lo hi) := by
    refine ⟨1 / ∫ t in (0 : ℝ)..π, Real.sin t ^ (d - 2), ?_⟩
    rintro _ ⟨t, -, rfl⟩
    unfold capDensity
    refine div_le_div_of_nonneg_right ?_ hZ.le
    calc Real.sin t ^ (d - 2) ≤ |Real.sin t ^ (d - 2)| := le_abs_self _
      _ = |Real.sin t| ^ (d - 2) := abs_pow _ _
      _ ≤ 1 := pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one t)
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun t => Real.sin t ^ (d - 2)) volume a b :=
    fun a b => (Real.continuous_sin.pow _).intervalIntegrable a b
  have heq : capMeasure d b - capMeasure d a = ∫ t in a..b, capDensity d t := by
    unfold capMeasure capDensity
    rw [← sub_div, intervalIntegral.integral_div,
      intervalIntegral.integral_interval_sub_left (hint 0 b) (hint 0 a)]
  rw [heq]
  have := intervalIntegral.integral_mono_on hab (hcont.intervalIntegrable _ _)
    (intervalIntegrable_const (μ := volume) (a := a) (b := b)
      (c := sSup (capDensity d '' Icc lo hi)))
    fun t ht => le_csSup hbdd ⟨t, ⟨hla.trans ht.1, ht.2.trans hbh⟩, rfl⟩
  rwa [intervalIntegral.integral_const, smul_eq_mul] at this

/-- `C_d′ ≥ 0` on `[0, π]`. -/
theorem capDensity_nonneg {d : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (htπ : t ≤ π) : 0 ≤ capDensity d t :=
  div_nonneg (pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht0 htπ) _)
    (integral_sin_pow_pos d).le

/-! ### The shadow path -/

/-- **DP soundness, the shadow-path form**: for every
`E ∈ ℰ` there is a path — the shadow — with `s + cost − Δ ≤ ∫ φ(α_E) dω`. Proved: the
shadow `ȷ_i = ⌊u_i/h⌋`, `u_i = C_d⁻¹(G_E(x_i)) − x_i`, `q = i* − 1` with `i*` the least index
`≥ 1` where `G_E(x_{i*}) = 1`, is a path (constraints (i)–(iv)), and its cost exceeds
`Σ_{i≤q} b_i (G(x_{i+1}) − G(x_i))` by at most `Δ` (summation by parts, `|Ĝ_i(ȷ_i) − G(x_i)| ≤ g_i`);
the band decomposition gives `∫ φ(α_E) ≥ k ∫_0^{γ/2} φ dC_d + Σ_{i≤q} b_i (G(x_{i+1}) − G(x_i))`. -/
theorem dp_sound_path {d : ℕ} (hd : 3 ≤ d) (P : DPData) (ℰ : Set (Finset (E d)))
    (hP : P.Valid d ℰ) :
    ∀ Ecode ∈ ℰ, ∃ p : P.Path d,
      P.s + P.cost p - P.Delta d ≤ ∫ u, P.φ (alphaE Ecode (u : E d)) ∂(omega d) := by
  classical
  intro Ecode hE
  have hd2 : 2 ≤ d := by omega
  have hd1 : 1 ≤ d := by omega
  obtain ⟨hcard, hunit, hsep⟩ := hP.class_code Ecode hE
  obtain ⟨ustar, hustar⟩ := hP.class_hole Ecode hE
  have hne : Ecode.Nonempty := Finset.card_pos.1 (by rw [hcard]; exact hP.k_pos)
  have hγ0 := hP.γ_pos
  have hγπ := hP.γ_lt
  have hJ : (0 : ℝ) < P.J := by exact_mod_cast hP.J_pos
  have hh : 0 < P.h := div_pos Real.pi_pos hJ
  have hJh : (P.J : ℝ) * P.h = π := by unfold DPData.h; field_simp
  have hk1 : (1 : ℝ) ≤ P.k := by exact_mod_cast hP.k_pos
  have hx_le : ∀ i j, i ≤ j → j ≤ P.n → P.x i ≤ P.x j := by
    intro i j hij hjn
    revert hjn
    induction j, hij using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ m _ ih => exact fun h => (ih (by omega)).trans (hP.x_mono m (by omega)).le
  have hx0 : ∀ i ≤ P.n, 0 ≤ P.x i := fun i hi => P.x_nonneg hP hi
  have hxπ : ∀ i ≤ P.n, P.x i ≤ π := fun i hi => (hx_le i P.n hi le_rfl).trans_eq hP.xn
  have hG1 : ∀ x, G Ecode x ≤ 1 := G_le_one hd1 Ecode
  have hG0 : ∀ x, 0 ≤ G Ecode x := G_nonneg Ecode
  have hBoole : ∀ i ≤ P.n, G Ecode (P.x i) ≤ P.k * capMeasure d (P.x i) := fun i hi => by
    have := G_le_card_mul_capMeasure hd2 hne hunit (hx0 i hi) (hxπ i hi)
    rwa [hcard] at this
  have hcapG : ∀ i ≤ P.n, capMeasure d (P.x i) ≤ G Ecode (P.x i) := fun i hi =>
    capMeasure_le_G hd2 hne hunit (hx0 i hi) (hxπ i hi)
  -- constraint (i) at `x₀ ≤ γ/2`: the code is separated at `2x₀ ≤ γ` too, so
  -- `G(x₀) = k C_d(x₀)` (and `< k C_d(γ/2) < 1`)
  have hx00 := hP.x0_pos
  have hsep2 : Separated Ecode (2 * P.x 0) := fun η hη η' hη' hne' =>
    (by linarith [hP.x0] : 2 * P.x 0 ≤ P.γ).trans (hsep η hη η' hη' hne')
  have h2x0 : 2 * P.x 0 / 2 = P.x 0 := by ring
  have hGhalf : G Ecode (P.x 0) = P.k * capMeasure d (P.x 0) := by
    have h := integral_sublevel_half_sep hd2 hne hunit (by linarith) (by linarith [hP.γ_lt, hP.x0])
      hsep2 (φ := fun _ => (1 : ℝ)) measurable_const (M := 1) (fun _ => by simp)
    rw [h2x0] at h
    have hC : ∫ t in (0 : ℝ)..P.x 0, capDensity d t = capMeasure d (P.x 0) := by
      unfold capDensity capMeasure
      rw [intervalIntegral.integral_div]
    simp only [setIntegral_const, smul_eq_mul, mul_one, one_mul] at h
    rw [hC, hcard] at h
    exact h
  have hGx0 : G Ecode (P.x 0) < 1 := by
    rw [hGhalf]
    have hmono := capMeasure_mono hd2 ⟨hx00.le, by linarith [hP.γ_lt, hP.x0]⟩
      ⟨by linarith, by linarith [hP.γ_lt]⟩ hP.x0
    calc (P.k : ℝ) * capMeasure d (P.x 0) ≤ P.k * capMeasure d (P.γ / 2) :=
          mul_le_mul_of_nonneg_left hmono (by positivity)
      _ < 1 := hP.small
  -- `i*`, `q`
  have hexists : ∃ i, 1 ≤ i ∧ i ≤ P.n ∧ G Ecode (P.x i) = 1 :=
    ⟨P.n, hP.n_pos, le_rfl, by rw [hP.xn]; exact G_pi hd1 Ecode⟩
  obtain ⟨hi1, hin, hGi⟩ := Nat.find_spec hexists
  set q := Nat.find hexists - 1 with hq
  have hq1 : q + 1 = Nat.find hexists := by omega
  have hqn : q < P.n := by omega
  have hGq1 : G Ecode (P.x (q + 1)) = 1 := by rw [hq1]; exact hGi
  have hGlt : ∀ i ≤ q, G Ecode (P.x i) < 1 := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · exact hGx0
    · have hlt : i < Nat.find hexists := by omega
      have := Nat.find_min hexists hlt
      push Not at this
      exact lt_of_le_of_ne (hG1 _) (this hpos (by omega))
  -- `u_i`
  set u : ℕ → ℝ := fun i => capInv d (G Ecode (P.x i)) - P.x i with hu
  have hu0 : ∀ i ≤ q, 0 ≤ u i := fun i hi => by
    have := le_capInv_of_capMeasure_le (hx0 i (by omega)) (hxπ i (by omega)) (hcapG i (by omega))
    simp only [hu]; linarith
  have huπ : ∀ i, u i ≤ π - P.x i := fun i => by
    simp only [hu]; linarith [capInv_le_pi d (G Ecode (P.x i))]
  have hu_mono : ∀ i < q, u i ≤ u (i + 1) := fun i hi =>
    levy_U hd2 hne hunit (hx0 i (by omega)) (hP.x_mono i (by omega)) (hxπ (i + 1) (by omega))
      (hGlt (i + 1) (by omega))
  have hu0eq : u 0 = P.u0 d := by simp only [hu, DPData.u0, hGhalf]
  -- the hole
  have hθ0 := hP.θ0_mem
  have hhole : ∀ i ≤ P.n, P.x i < P.θ0 →
      G Ecode (P.x i) ≤ 1 - capMeasure d (P.θ0 - P.x i) := fun i hi hlt =>
    G_le_of_hole hd2 Ecode hustar hθ0.2 (hx0 i hi) hlt.le
  have hθq : P.θ0 ≤ P.x (q + 1) := by
    by_contra hlt
    push Not at hlt
    have h1 := hhole (q + 1) (by omega) hlt
    have h2 : 0 < capMeasure d (P.θ0 - P.x (q + 1)) := by
      have := capMeasure_strictMonoOn hd2 ⟨le_rfl, Real.pi_pos.le⟩
        ⟨by linarith, by linarith [hx0 (q + 1) (by omega), hθ0.2]⟩
        (by linarith : (0 : ℝ) < P.θ0 - P.x (q + 1))
      rwa [capMeasure_zero] at this
    linarith
  have hkCq : 1 ≤ P.k * capMeasure d (P.x (q + 1)) := hGq1 ▸ hBoole (q + 1) (by omega)
  have hu_chat : ∀ i ≤ q, u i ≤ P.chat i := by
    intro i hi
    rcases hP.chat_ge i (by omega) with h | ⟨-, h⟩ | ⟨hlt, h⟩
    · exact (huπ i).trans h
    · have := capInv_mono d (hBoole i (by omega))
      simp only [hu]; linarith
    · have h1 := hhole i (by omega) hlt
      rw [← capMeasure_pi_sub hd2 (by linarith) (by linarith [hx0 i (by omega), hθ0.2])] at h1
      have h2 := capInv_le_of_le_capMeasure hd2 (hG0 _) (by linarith [hθ0.2, hx0 i (by omega)])
        (by linarith [hx0 i (by omega), hθ0.1]) h1
      simp only [hu]; linarith
  have hchat0 : ∀ i ≤ P.n, 0 ≤ P.chat i := by
    intro i hi
    rcases hP.chat_ge i hi with h | ⟨-, h⟩ | ⟨-, h⟩
    · linarith [hxπ i hi]
    · have hC0 := capMeasure_nonneg' hd2 (hx0 i hi) (hxπ i hi)
      have : P.x i ≤ capInv d (P.k * capMeasure d (P.x i)) :=
        le_capInv_of_capMeasure_le (hx0 i hi) (hxπ i hi) (by nlinarith)
      linarith
    · linarith [hθ0.2]
  -- the shadow indices
  set jj : ℕ → ℕ := fun i => if i = 0 then P.js else ⌊u i / P.h⌋₊ with hjj
  have hjj0 : jj 0 = P.js := by simp [hjj]
  have hjjs : ∀ i, 1 ≤ i → jj i = ⌊u i / P.h⌋₊ := fun i hi => by
    simp [hjj, Nat.pos_iff_ne_zero.1 hi]
  have hjs_le : (P.js : ℝ) ≤ u 0 / P.h := by rw [hu0eq]; exact hP.js_le
  have hU0 : ∀ j, 0 ≤ P.U j := fun j => by unfold DPData.U; positivity
  have hU_le : ∀ i ≤ q, P.U (jj i) ≤ u i := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · rw [hjj0]; unfold DPData.U; rw [← le_div_iff₀ hh]; exact hjs_le
    · rw [hjjs i hpos]; unfold DPData.U
      rw [← le_div_iff₀ hh]
      exact Nat.floor_le (div_nonneg (hu0 i hi) hh.le)
  have hU_lt : ∀ i, 1 ≤ i → i ≤ q → u i < P.U (jj i) + P.h := by
    intro i h1 _
    rw [hjjs i h1]; unfold DPData.U
    have := Nat.lt_floor_add_one (u i / P.h)
    rw [div_lt_iff₀ hh] at this
    have e : ((⌊u i / P.h⌋₊ : ℝ) + 1) * P.h = ⌊u i / P.h⌋₊ * P.h + P.h := by ring
    linarith
  -- the path
  let p : P.Path d :=
    { q := q
      hq := hqn
      hqD := hP.D_sup (q + 1) (by omega) (by omega) hkCq hθq
      j := jj
      hj0 := hjj0
      hmono := fun i hi => by
        rcases Nat.eq_zero_or_pos i with rfl | hpos
        · rw [hjj0, hjjs 1 le_rfl]
          apply Nat.le_floor
          calc (P.js : ℝ) ≤ u 0 / P.h := hjs_le
            _ ≤ u 1 / P.h := div_le_div_of_nonneg_right (hu_mono 0 hi) hh.le
        · rw [hjjs i hpos, hjjs (i + 1) (by omega)]
          exact Nat.floor_mono (div_le_div_of_nonneg_right (hu_mono i hi) hh.le)
      hbound := fun i h1 hi => by
        rw [hjjs i h1]
        constructor
        · unfold DPData.a
          apply Nat.floor_mono
          refine div_le_div_of_nonneg_right ?_ hh.le
          have := capInv_mono d (hP.f_le i (by omega) Ecode hE)
          simp only [hu]; linarith
        · unfold DPData.c
          refine le_min ?_ ?_
          · apply Nat.floor_le_of_le
            rw [div_le_iff₀ hh, hJh]
            linarith [huπ i, hx0 i (by omega)]
          · exact (Nat.floor_mono (div_le_div_of_nonneg_right (hu_chat i hi) hh.le)).trans
              (Nat.floor_le_ceil _) }
  refine ⟨p, ?_⟩
  -- the band decomposition
  obtain ⟨M, hM⟩ := hP.φ_bdd
  have hint : Integrable (fun w : sphere (0 : E d) 1 => P.φ (alphaE Ecode (w : E d))) (omega d) :=
    Integrable.of_bound (hP.φ_meas.comp (measurable_alphaE Ecode)).aestronglyMeasurable M
      (Filter.Eventually.of_forall fun w => by rw [Real.norm_eq_abs]; exact hM _)
  set A : ℕ → Set (sphere (0 : E d) 1) := fun i => {w | alphaE Ecode (w : E d) ≤ P.x i} with hA
  have hAmeas : ∀ i, MeasurableSet (A i) := fun i => measurableSet_sublevel_alphaE Ecode (P.x i)
  have hAsub : ∀ i < P.n, A i ⊆ A (i + 1) := fun i hi w hw =>
    le_trans (show alphaE Ecode (w : E d) ≤ P.x i from hw) (hP.x_mono i hi).le
  have hGA : ∀ i, G Ecode (P.x i) = (omega d).real (A i) := fun i => rfl
  have hband : ∀ m ≤ q + 1,
      (∫ w in A 0, P.φ (alphaE Ecode (w : E d)) ∂(omega d)) +
        ∑ i ∈ Finset.range m, P.b i * (G Ecode (P.x (i + 1)) - G Ecode (P.x i)) ≤
        ∫ w in A m, P.φ (alphaE Ecode (w : E d)) ∂(omega d) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hmn : m < P.n := by omega
      rw [Finset.sum_range_succ, ← add_assoc]
      have hdiff := setIntegral_sdiff (μ := omega d)
        (f := fun w : sphere (0 : E d) 1 => P.φ (alphaE Ecode (w : E d))) (hAmeas m)
        hint.integrableOn (hAsub m hmn)
      have hlow : (omega d).real (A (m + 1) \ A m) * P.b m ≤
          ∫ w in A (m + 1) \ A m, P.φ (alphaE Ecode (w : E d)) ∂(omega d) := by
        have := setIntegral_ge_of_const_le (μ := omega d) (c := P.b m)
          ((hAmeas (m + 1)).diff (hAmeas m)) (measure_ne_top _ _) (fun w hw => ?_)
          hint.integrableOn
        · simpa [smul_eq_mul] using this
        · obtain ⟨hw1, hw2⟩ := hw
          have h1 : alphaE Ecode (w : E d) ≤ P.x (m + 1) := hw1
          have h2 : ¬ alphaE Ecode (w : E d) ≤ P.x m := hw2
          exact hP.b_le m hmn _ ⟨(not_le.1 h2).le, h1⟩
      rw [measureReal_sdiff (hAsub m hmn) (hAmeas m), ← hGA, ← hGA] at hlow
      linarith [ih (by omega)]
  have hfull : ∫ w, P.φ (alphaE Ecode (w : E d)) ∂(omega d) =
      ∫ w in A (q + 1), P.φ (alphaE Ecode (w : E d)) ∂(omega d) := by
    rw [← integral_add_compl (hAmeas (q + 1)) hint]
    have hnull : omega d (A (q + 1))ᶜ = 0 := by
      have h := measureReal_compl (μ := omega d) (hAmeas (q + 1))
      rw [← hGA, hGq1, measureReal_def (s := univ), omega_univ hd1, ENNReal.toReal_one,
        sub_self] at h
      exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 h
    rw [setIntegral_measure_zero _ hnull, add_zero]
  have hA0 : ∫ w in A 0, P.φ (alphaE Ecode (w : E d)) ∂(omega d) =
      P.k * ∫ t in (0 : ℝ)..P.x 0, P.φ t * capDensity d t := by
    have := integral_sublevel_half_sep hd2 hne hunit (by linarith) (by linarith [hP.γ_lt, hP.x0])
      hsep2 hP.φ_meas hM
    rw [hcard, h2x0] at this
    simp only [hA]
    exact this
  have hSumG : P.s + ∑ i ∈ Finset.range (q + 1), P.b i * (G Ecode (P.x (i + 1)) - G Ecode (P.x i)) ≤
      ∫ w, P.φ (alphaE Ecode (w : E d)) ∂(omega d) := by
    rw [hfull]
    have := hband (q + 1) le_rfl
    rw [hA0] at this
    linarith [hP.s_le]
  -- `|Ĝ_i(ȷ_i) − G(x_i)| ≤ g_i`
  have hε0 : 0 ≤ P.ε := (abs_nonneg _).trans (hP.Ct_close 0 ⟨le_rfl, Real.pi_pos.le⟩)
  have hMi : ∀ i ≤ P.n, 0 ≤ sSup (capDensity d '' Icc (P.x i) (min π (P.x i + P.chat i))) :=
    fun i hi => Real.sSup_nonneg' ⟨capDensity d (P.x i),
      ⟨P.x i, ⟨le_rfl, le_min (hxπ i hi) (by linarith [hchat0 i hi])⟩, rfl⟩,
      capDensity_nonneg (hx0 i hi) (hxπ i hi)⟩
  have hubar0 : 0 ≤ P.ubar0 := by linarith [hP.ubar0_ge, hu0eq, hu0 0 (Nat.zero_le _)]
  have hM0 : 0 ≤ sSup (capDensity d '' Icc (P.x 0) (P.x 0 + P.ubar0)) :=
    Real.sSup_nonneg' ⟨capDensity d (P.x 0), ⟨P.x 0, ⟨le_rfl, by linarith⟩, rfl⟩,
      capDensity_nonneg (hx0 0 (by omega)) (hxπ 0 (by omega))⟩
  have hg0 : ∀ i ≤ P.n, 0 ≤ P.g d i := by
    intro i hi
    unfold DPData.g
    split_ifs with h0
    · subst h0
      have : P.U P.js ≤ P.ubar0 := by
        have := hU_le 0 (Nat.zero_le _); rw [hjj0] at this; linarith [hP.ubar0_ge, hu0eq]
      exact add_nonneg hε0 (mul_nonneg (by linarith) hM0)
    · exact add_nonneg hε0 (mul_nonneg hh.le (hMi i hi))
  have hδ : ∀ i ≤ q, |P.Ghat i (jj i) - G Ecode (P.x i)| ≤ P.g d i := by
    intro i hi
    have hxi0 := hx0 i (by omega)
    have hxiπ := hxπ i (by omega)
    have hbb_eq : capInv d (G Ecode (P.x i)) = u i + P.x i := by simp only [hu]; ring
    have hbbπ : capInv d (G Ecode (P.x i)) ≤ π := capInv_le_pi d _
    have hab : P.U (jj i) + P.x i ≤ capInv d (G Ecode (P.x i)) := by
      rw [hbb_eq]; linarith [hU_le i hi]
    have hxa : P.x i ≤ P.U (jj i) + P.x i := by linarith [hU0 (jj i)]
    have ha0 : 0 ≤ P.U (jj i) + P.x i := by linarith
    have hCbb : capMeasure d (capInv d (G Ecode (P.x i))) = G Ecode (P.x i) :=
      capMeasure_capInv hd2 (hG0 _) (hG1 _)
    have hGhat : P.Ghat i (jj i) = P.Ct (P.U (jj i) + P.x i) := by
      unfold DPData.Ghat; rw [min_eq_left (hab.trans hbbπ)]
    rw [hGhat, ← hCbb]
    have hclose := hP.Ct_close _ ⟨ha0, hab.trans hbbπ⟩
    have hmono : capMeasure d (P.U (jj i) + P.x i) ≤ capMeasure d (capInv d (G Ecode (P.x i))) :=
      capMeasure_mono hd2 ⟨ha0, hab.trans hbbπ⟩ ⟨ha0.trans hab, hbbπ⟩ hab
    have htri : |P.Ct (P.U (jj i) + P.x i) - capMeasure d (capInv d (G Ecode (P.x i)))| ≤
        |P.Ct (P.U (jj i) + P.x i) - capMeasure d (P.U (jj i) + P.x i)| +
          (capMeasure d (capInv d (G Ecode (P.x i))) - capMeasure d (P.U (jj i) + P.x i)) := by
      have := abs_sub_le (P.Ct (P.U (jj i) + P.x i)) (capMeasure d (P.U (jj i) + P.x i))
        (capMeasure d (capInv d (G Ecode (P.x i))))
      rwa [abs_sub_comm (capMeasure d (P.U (jj i) + P.x i)), abs_of_nonneg (sub_nonneg.2 hmono)]
        at this
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · have hsup := capMeasure_sub_le_mul_sSup d (lo := P.x 0) (hi := P.x 0 + P.ubar0) hxa hab
        (by rw [hbb_eq]; linarith [hP.ubar0_ge, hu0eq])
      have hba : capInv d (G Ecode (P.x 0)) - (P.U (jj 0) + P.x 0) ≤ P.ubar0 - P.U P.js := by
        rw [hbb_eq, hjj0]; linarith [hP.ubar0_ge, hu0eq]
      rw [DPData.g, if_pos rfl]
      rw [hjj0] at htri hclose hsup hba ⊢
      calc _ ≤ _ := htri
        _ ≤ P.ε + (capInv d (G Ecode (P.x 0)) - (P.U P.js + P.x 0)) *
            sSup (capDensity d '' Icc (P.x 0) (P.x 0 + P.ubar0)) := add_le_add hclose hsup
        _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right hba hM0)
    · have hsup := capMeasure_sub_le_mul_sSup d (lo := P.x i) (hi := min π (P.x i + P.chat i))
        hxa hab (le_min hbbπ (by rw [hbb_eq]; linarith [hu_chat i hi]))
      have hba : capInv d (G Ecode (P.x i)) - (P.U (jj i) + P.x i) ≤ P.h := by
        rw [hbb_eq]; linarith [hU_lt i hpos hi]
      rw [DPData.g, if_neg (Nat.pos_iff_ne_zero.1 hpos)]
      calc _ ≤ _ := htri
        _ ≤ P.ε + (capInv d (G Ecode (P.x i)) - (P.U (jj i) + P.x i)) *
            sSup (capDensity d '' Icc (P.x i) (min π (P.x i + P.chat i))) := add_le_add hclose hsup
        _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right hba (hMi i (by omega)))
  -- summation by parts
  set δ : ℕ → ℝ := fun i => P.Ghat i (jj i) - G Ecode (P.x i) with hδdef
  have hcost : P.cost p -
      ∑ i ∈ Finset.range (q + 1), P.b i * (G Ecode (P.x (i + 1)) - G Ecode (P.x i)) =
      ∑ i ∈ Finset.range q, P.b i * (δ (i + 1) - δ i) - P.b q * δ q := by
    change (∑ i ∈ Finset.range q, P.b i * (P.Ghat (i + 1) (jj (i + 1)) - P.Ghat i (jj i)) +
      P.b q * (1 - P.Ghat q (jj q))) - _ = _
    rw [Finset.sum_range_succ, hGq1]
    have : ∑ i ∈ Finset.range q, P.b i * (P.Ghat (i + 1) (jj (i + 1)) - P.Ghat i (jj i)) -
        ∑ i ∈ Finset.range q, P.b i * (G Ecode (P.x (i + 1)) - G Ecode (P.x i)) =
        ∑ i ∈ Finset.range q, P.b i * (δ (i + 1) - δ i) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp only [hδdef]; ring
    simp only [hδdef] at this ⊢
    linear_combination this
  rw [sum_by_parts] at hcost
  have hterm0 : -(P.b 0 * δ 0) ≤ |P.b 0| * P.g d 0 := by
    calc -(P.b 0 * δ 0) ≤ |P.b 0 * δ 0| := neg_le_abs _
      _ = |P.b 0| * |δ 0| := abs_mul _ _
      _ ≤ |P.b 0| * P.g d 0 :=
        mul_le_mul_of_nonneg_left (hδ 0 (Nat.zero_le _)) (abs_nonneg _)
  have hterms : ∑ i ∈ Finset.Ico 1 (q + 1), (P.b (i - 1) - P.b i) * δ i ≤
      ∑ i ∈ Finset.Ico 1 P.n, |P.b (i - 1) - P.b i| * P.g d i := by
    calc ∑ i ∈ Finset.Ico 1 (q + 1), (P.b (i - 1) - P.b i) * δ i
        ≤ ∑ i ∈ Finset.Ico 1 (q + 1), |P.b (i - 1) - P.b i| * P.g d i := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi' := Finset.mem_Ico.1 hi
          calc (P.b (i - 1) - P.b i) * δ i ≤ |(P.b (i - 1) - P.b i) * δ i| := le_abs_self _
            _ = |P.b (i - 1) - P.b i| * |δ i| := abs_mul _ _
            _ ≤ _ := mul_le_mul_of_nonneg_left (hδ i (by omega)) (abs_nonneg _)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.Ico_subset_Ico le_rfl (by omega))
          fun i hi _ => mul_nonneg (abs_nonneg _) (hg0 i (Finset.mem_Ico.1 hi).2.le)
  have hΔ : P.Delta d =
      |P.b 0| * P.g d 0 + ∑ i ∈ Finset.Ico 1 P.n, |P.b (i - 1) - P.b i| * P.g d i := rfl
  linarith [hSumG, hcost, hterm0, hterms, hΔ]

/-- **DP soundness**: "For every `E ∈ ℰ`,
`∫ φ(α_E(u)) dω(u) ≥ 𝒵 − Δ`." The soundness of the DP checker: in the formal proof the
certificates of the DP lower bounds rest on it. The paper also applies it, with other floors
`f_i`, to the four small cells; that use is not formalized, the small cells being proved by
another route. Proved from `dp_sound_path` and `DPData.cost_bddBelow` (`ciInf_le`). -/
theorem dp_sound {d : ℕ} (hd : 3 ≤ d) (P : DPData) (ℰ : Set (Finset (E d))) (hP : P.Valid d ℰ) :
    ∀ Ecode ∈ ℰ, P.Z d - P.Delta d ≤ ∫ u, P.φ (alphaE Ecode (u : E d)) ∂(omega d) := by
  intro Ecode hE
  obtain ⟨p, hp⟩ := dp_sound_path hd P ℰ hP Ecode hE
  unfold DPData.Z
  have := ciInf_le (P.cost_bddBelow hP) p
  linarith

end Sausage
