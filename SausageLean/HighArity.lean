module

public import SausageLean.DeepHull
public import SausageLean.Levy
public import SausageLean.Peel
public import SausageLean.SpherePolar

@[expose] public section

/-!
# High arity: the Lévy route

The Lévy comparison is the paper's, re-derived step by step, with one point of care in its use:
the kernel's code must contain every facet claimant, `X = 𝒴_i`; a well-separated subset enters
only through `R(X) ≤ R(X′)`. The near/far split it starts from is `nearfar_split`
(`DeepHull.lean`), proved for every cell, bounded or not.

* `uncovered d X t = p(t) := ω{β_X > t}`; `capInv d s = C_d⁻¹(s)` (the radius of the cap of
  measure `s`); `Rlevy d X = R(X) := 45° + C_d⁻¹(p(45°))` — the radius of the cap-shaped hole
  whose `45°`-uncovered set has the measure of the code's own.
* `wpart d t = w(t) := d csc^d t cot t`; `Phi d R = Φ_d(R) := (2^{d/2} − T_d) C_d(R − 45°) −
  ∫_{45°}^{90°} w(t) C_d(R − t) dt`, with `C_d` clamped to `0` below `0` and `1` above `π`
  (`capClamp`); `Rmax d m γ = R_max(m, γ) := 180° + γ/2 − C_d⁻¹(m C_d(γ/2))`.
* **Kernel by parts**: for any measurable `β` with values in
  `[0, π]`, `E[χ_{1,d}(β)] = (2^{d/2} − T_d) ω{β > 45°} − ∫_{45°}^{90°} w(t) ω{β > t} dt`.
* **Lévy comparison**:
  `E[χ_{1,d}(β_X)] ≥ Φ_d(R(X))`
  for every finite nonempty code `X`. Proof: kernel by parts, then Lévy on the level sets
  `X ⊕ t = (X ⊕ 45°) ⊕ (t − 45°)` (`levy_code`, which rests on `levy_isoperimetric`).
* **Bounds on `R`** (b), (c), (a): `R(X) ≤ R(X′)` for `X ⊇ X′`;
  `R(X′) ≤ R_max(|X′|, γ)` for a
  `γ`-separated `X′`; `R(X) ≥ R_h` when some direction is at distance
  `≥ R_h > 45°` from `X` (the hole clause).
* **Positivity of `Φ_d`** on `[arccos t(2), R_max(m*_d, γ₀)]` and the **high-arity theorem**
  at every `d ≥ 5` are `AllD.Phi_pos` and `AllD.high_arity`, `AllD.high_arity_mu_pos`,
  `AllD.high_arity_mu_nonneg` in the full formalization (their copies at the fixed
  dimension of this entry are in `FixedDim/Spine.lean`), from the objects and the comparison
  here.
-/

open MeasureTheory Metric Set InnerProductGeometry
open scoped RealInnerProductSpace Real

noncomputable section

namespace Sausage

/-! ### The objects -/

/-- `C_d` clamped: `0` below `0`, `1` above `π`. -/
def capClamp (d : ℕ) (r : ℝ) : ℝ := capMeasure d (max 0 (min π r))

/-- `C_d⁻¹(s)`: the radius of the cap of measure `s`, as `sup {r ∈ [0, π] : C_d(r) ≤ s}` (`π` for
`s ≥ 1`, `0` for `s ≤ 0`). -/
def capInv (d : ℕ) (s : ℝ) : ℝ := sSup {r : ℝ | 0 ≤ r ∧ r ≤ π ∧ capMeasure d r ≤ s}

/-- `p(t) = ω{u : β_X(u) > t}`, the measure of the `t`-uncovered set of the code `X`. -/
def uncovered (d : ℕ) (X : Finset (E d)) (t : ℝ) : ℝ :=
  (omega d).real {u | t < alphaE X (u : E d)}

/-- **`R(X) = 45° + C_d⁻¹(p(45°))`**, the Lévy radius of the code. -/
def Rlevy (d : ℕ) (X : Finset (E d)) : ℝ := π / 4 + capInv d (uncovered d X (π / 4))

/-- `w(t) = d csc^d t cot t`, the density of `−χ′` on `(45°, 90°)`. -/
def wpart (d : ℕ) (t : ℝ) : ℝ := d * (1 / Real.sin t) ^ d * (Real.cos t / Real.sin t)

/-- **`Φ_d(R)`**, the continuum-rim comparison function (closed form in
the bounded convention). -/
def Phi (d : ℕ) (R : ℝ) : ℝ :=
  (Real.sqrt 2 ^ d - T d) * capClamp d (R - π / 4) -
    ∫ t in (π / 4)..(π / 2), wpart d t * capClamp d (R - t)

/-- **`R_max(m, γ) = 180° + γ/2 − C_d⁻¹(m C_d(γ/2))`**, the arity cap on
`R(X)`. -/
def Rmax (d m : ℕ) (γ : ℝ) : ℝ := π + γ / 2 - capInv d (m * capMeasure d (γ / 2))

/-! ### Private helpers: `C_d⁻¹`, `C_d ≥ 0`, `α` monotone -/

/-- The set whose supremum is `capInv d s`. -/
private lemma aux_highar_bdd (d : ℕ) (s : ℝ) :
    BddAbove {r : ℝ | 0 ≤ r ∧ r ≤ π ∧ capMeasure d r ≤ s} :=
  ⟨π, fun _ hr => hr.2.1⟩

private lemma aux_highar_capInv_nonneg (d : ℕ) (s : ℝ) : 0 ≤ capInv d s :=
  Real.sSup_nonneg fun _ hr => hr.1

private lemma aux_highar_capInv_le_pi (d : ℕ) (s : ℝ) : capInv d s ≤ π := by
  unfold capInv
  rcases Set.eq_empty_or_nonempty {r : ℝ | 0 ≤ r ∧ r ≤ π ∧ capMeasure d r ≤ s} with h | h
  · rw [h, Real.sSup_empty]; exact Real.pi_pos.le
  · exact csSup_le h fun _ hr => hr.2.1

private lemma aux_highar_le_capInv {d : ℕ} {s r : ℝ} (hr0 : 0 ≤ r) (hrπ : r ≤ π)
    (hrs : capMeasure d r ≤ s) : r ≤ capInv d s :=
  le_csSup (aux_highar_bdd d s) ⟨hr0, hrπ, hrs⟩

/-- `C_d(C_d⁻¹(s)) = s` for `s ∈ [0, 1]` (closedness of the sublevel set + intermediate value). -/
private lemma aux_highar_capMeasure_capInv {d : ℕ} (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) : capMeasure d (capInv d s) = s := by
  have hc := capMeasure_continuous hd
  set S := {r : ℝ | 0 ≤ r ∧ r ≤ π ∧ capMeasure d r ≤ s} with hS
  have hne : S.Nonempty := ⟨0, le_rfl, Real.pi_pos.le, by rw [capMeasure_zero]; exact hs0⟩
  have hcl : IsClosed S :=
    (isClosed_le continuous_const continuous_id).inter
      ((isClosed_le continuous_id continuous_const).inter (isClosed_le hc continuous_const))
  have hmem : capInv d s ∈ S := hcl.csSup_mem hne (aux_highar_bdd d s)
  obtain ⟨hρ0, hρπ, hρs⟩ := hmem
  have hIVT := intermediate_value_Icc hρπ hc.continuousOn
  obtain ⟨r, ⟨hr1, hr2⟩, hrs⟩ := hIVT ⟨hρs, by rw [capMeasure_pi hd]; exact hs1⟩
  have hrle : r ≤ capInv d s := aux_highar_le_capInv (hρ0.trans hr1) hr2 hrs.le
  rw [le_antisymm hrle hr1] at hrs
  exact hrs

/-- `C_d⁻¹(C_d(ρ)) = ρ` for `ρ ∈ [0, π]` (strict monotonicity). -/
private lemma aux_highar_capInv_capMeasure {d : ℕ} (hd : 2 ≤ d) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρπ : ρ ≤ π) : capInv d (capMeasure d ρ) = ρ := by
  refine le_antisymm (csSup_le ⟨ρ, hρ0, hρπ, le_rfl⟩ fun r hr => ?_)
    (aux_highar_le_capInv hρ0 hρπ le_rfl)
  exact ((capMeasure_strictMonoOn hd).le_iff_le ⟨hr.1, hr.2.1⟩ ⟨hρ0, hρπ⟩).1 hr.2.2

/-- `∫_0^x sin^k ≥ 0` for every `x ≥ 0` and every `k` (odd `k`: substitute `c = cos t`). -/
private lemma aux_highar_integral_sin_pow_nonneg (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ ∫ t in (0 : ℝ)..x, Real.sin t ^ k := by
  rcases Nat.even_or_odd k with hk | ⟨m, rfl⟩
  · exact intervalIntegral.integral_nonneg hx fun t _ => hk.pow_nonneg _
  · have hsub := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := x) (f := Real.cos)
      (f' := fun t => -Real.sin t) (g := fun c => -(1 - c ^ 2) ^ m)
      (fun t _ => Real.hasDerivAt_cos t) (Real.continuous_sin.neg.continuousOn)
      (by fun_prop)
    have hfun : (fun t => ((fun c : ℝ => -(1 - c ^ 2) ^ m) ∘ Real.cos) t * -Real.sin t) =
        fun t => Real.sin t ^ (2 * m + 1) := by
      funext t
      simp only [Function.comp]
      rw [show Real.sin t ^ (2 * m + 1) = (Real.sin t ^ 2) ^ m * Real.sin t by ring,
        Real.sin_sq]
      ring
    rw [hfun] at hsub
    rw [hsub, Real.cos_zero, intervalIntegral.integral_symm, intervalIntegral.integral_neg,
      neg_neg]
    refine intervalIntegral.integral_nonneg (Real.cos_le_one x) fun c hc => ?_
    refine pow_nonneg ?_ _
    have h1 : -1 ≤ c := (Real.neg_one_le_cos x).trans hc.1
    nlinarith [hc.2]

/-- `C_d(x) ≥ 0` for `x ≥ 0` (any `d`). -/
private lemma aux_highar_capMeasure_nonneg (d : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ capMeasure d x :=
  div_nonneg (aux_highar_integral_sin_pow_nonneg _ hx)
    (aux_highar_integral_sin_pow_nonneg _ Real.pi_pos.le)

/-- A larger code has a smaller `α` (`Caps.lean` has it privately). -/
private lemma aux_highar_alphaE_anti {d : ℕ} {E₁ E₂ : Finset (E d)} (h : E₁ ⊆ E₂) (u : E d) :
    alphaE E₂ u ≤ alphaE E₁ u := by
  by_cases h₁ : E₁.Nonempty
  · have h₂ : E₂.Nonempty := h₁.mono h
    simp only [alphaE, h₁, h₂, dite_true]
    exact Finset.inf'_mono _ h h₁
  · simp only [alphaE, h₁, dite_false]
    exact alphaE_le_pi E₂ u

/-! ### Kernel by parts and the Lévy comparison -/

private lemma aux_highar_measurable_chi (d : ℕ) (h : ℝ) : Measurable (chi d h) := by
  have hcsc : Measurable cscOne :=
    Measurable.ite (measurableSet_lt measurable_id measurable_const)
      (measurable_const.div Real.continuous_sin.measurable) measurable_const
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
    (((measurable_const.min (hcsc.max measurable_const)).pow_const d).sub_const _)
    measurable_const

/-- `|χ_{h,d}(β)| ≤ √2^d + T_d` for `β ≤ π`. -/
private lemma aux_highar_chi_bound (d : ℕ) (h : ℝ) {β : ℝ} (hβ : β ≤ π) :
    ‖chi d h β‖ ≤ Real.sqrt 2 ^ d + T d := by
  have hT := T_pos d
  have h2 : 0 ≤ Real.sqrt 2 ^ d := pow_nonneg (Real.sqrt_nonneg 2) d
  unfold chi
  split_ifs with h1
  · have hcsc : 0 ≤ cscOne β := by
      unfold cscOne
      split_ifs with h3
      · exact div_nonneg zero_le_one (Real.sin_nonneg_of_nonneg_of_le_pi
          (by linarith [Real.pi_pos]) hβ)
      · exact zero_le_one
    have hM0 : 0 ≤ min (Real.sqrt 2) (max (cscOne β) h) :=
      le_min (Real.sqrt_nonneg 2) (hcsc.trans (le_max_left _ _))
    have hM : min (Real.sqrt 2) (max (cscOne β) h) ^ d ≤ Real.sqrt 2 ^ d :=
      pow_le_pow_left₀ hM0 (min_le_left _ _) d
    have hM0' := pow_nonneg hM0 d
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  · rw [norm_zero]; linarith

/-- `χ` composed with `α_X` is integrable against `ω` (bounded, measurable). -/
theorem integrable_chi {d : ℕ} (h : ℝ) (X : Finset (E d)) :
    Integrable (fun u : sphere (0 : E d) 1 => chi d h (alphaE X (u : E d))) (omega d) := by
  refine Integrable.of_bound ((aux_highar_measurable_chi d h).comp
    (measurable_alphaE X)).aestronglyMeasurable (Real.sqrt 2 ^ d + T d)
    (Filter.Eventually.of_forall fun u => ?_)
  exact aux_highar_chi_bound d h (alphaE_le_pi X _)

/-- `w` is continuous on `[45°, c]` for `c ≤ 90°` (`sin > 0` there). -/
private lemma aux_highar_sin_ne {c t : ℝ} (hc : c ≤ π / 2) (ht : t ∈ Icc (π / 4) c) :
    Real.sin t ≠ 0 :=
  (Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1, Real.pi_pos])
    (by linarith [ht.2, Real.pi_pos])).ne'

private lemma aux_highar_wpart_continuousOn (d : ℕ) {c : ℝ} (hc : c ≤ π / 2) :
    ContinuousOn (wpart d) (Icc (π / 4) c) := by
  have hs : ∀ t ∈ Icc (π / 4) c, Real.sin t ≠ 0 := fun t ht => aux_highar_sin_ne hc ht
  unfold wpart
  exact (continuousOn_const.mul ((continuousOn_const.div Real.continuous_sin.continuousOn
    hs).pow d)).mul (Real.continuous_cos.continuousOn.div Real.continuous_sin.continuousOn hs)

/-- `w = −(d/dt) csc^d`. -/
private lemma aux_highar_hasDerivAt {d : ℕ} (hd : 1 ≤ d) {t : ℝ} (hs : Real.sin t ≠ 0) :
    HasDerivAt (fun x => -(1 / Real.sin x) ^ d) (wpart d t) t := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  have h := (((Real.hasDerivAt_sin t).inv hs).pow (k + 1)).neg
  convert h using 1
  · funext x; simp [one_div]
  · unfold wpart
    simp only [Nat.add_sub_cancel, Pi.inv_apply, one_div, pow_succ]
    field_simp

/-- `∫_{45°}^{c} w = √2^d − csc^d c` for `c ∈ [45°, 90°]`. -/
private lemma aux_highar_int_wpart {d : ℕ} (hd : 1 ≤ d) {c : ℝ} (h1 : π / 4 ≤ c)
    (h2 : c ≤ π / 2) : ∫ t in (π / 4)..c, wpart d t = Real.sqrt 2 ^ d - (1 / Real.sin c) ^ d := by
  have hs : ∀ t ∈ uIcc (π / 4) c, Real.sin t ≠ 0 := fun t ht => by
    rw [uIcc_of_le h1] at ht; exact aux_highar_sin_ne h2 ht
  have hcont : ContinuousOn (wpart d) (uIcc (π / 4) c) := by
    rw [uIcc_of_le h1]; exact aux_highar_wpart_continuousOn d h2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => aux_highar_hasDerivAt hd (hs t ht)) hcont.intervalIntegrable,
    Real.sin_pi_div_four]
  have : 1 / (Real.sqrt 2 / 2) = Real.sqrt 2 := by
    rw [one_div_div, Real.div_sqrt]
  rw [this]; ring

/-- The pointwise layer cake:
`χ_{1,d}(c) = (√2^d − T)·1[c > 45°] − ∫_{45°}^{90°} w(t) 1[t < c] dt`. -/
private lemma aux_highar_chi_layer {d : ℕ} (hd : 1 ≤ d) (c : ℝ) :
    chi d 1 c = (Real.sqrt 2 ^ d - T d) * (if π / 4 < c then 1 else 0) -
      ∫ t in (π / 4)..(π / 2), wpart d t * (if t < c then 1 else 0) := by
  have hab : π / 4 ≤ π / 2 := by linarith [Real.pi_pos]
  have hI : ∫ t in (π / 4)..(π / 2), wpart d t * (if t < c then 1 else 0) =
      ∫ t in Ioc (π / 4) (π / 2) ∩ Iio c, wpart d t := by
    rw [intervalIntegral.integral_of_le hab, ← setIntegral_indicator measurableSet_Iio]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    simp only [Set.indicator_apply, Set.mem_Iio]
    split_ifs <;> simp
  rw [hI]
  rcases le_or_gt c (π / 4) with h1 | h1
  · have : Ioc (π / 4) (π / 2) ∩ Iio c = ∅ := by
      ext t
      simp only [mem_inter_iff, mem_Ioc, mem_Iio, mem_empty_iff_false, iff_false, not_and]
      intro ht _; linarith
    rw [this, Measure.restrict_empty, integral_zero_measure]
    simp [chi, not_lt.2 h1]
  have hsq1 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  rcases le_or_gt c (π / 2) with h2 | h2
  · have hset : Ioc (π / 4) (π / 2) ∩ Iio c = Ioo (π / 4) c := by
      ext t
      simp only [mem_inter_iff, mem_Ioc, mem_Iio, mem_Ioo]
      constructor
      · rintro ⟨⟨h, -⟩, h'⟩; exact ⟨h, h'⟩
      · rintro ⟨h, h'⟩; exact ⟨⟨h, by linarith⟩, h'⟩
    rw [hset, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h1.le,
      aux_highar_int_wpart hd h1.le h2]
    have hspos : 0 < Real.sin c :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    have hsle : Real.sqrt 2 / 2 ≤ Real.sin c := by
      rw [← Real.sin_pi_div_four]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) h2 h1.le
    have hcsc : cscOne c = 1 / Real.sin c := by
      unfold cscOne
      split_ifs with h3
      · rfl
      · rw [le_antisymm h2 (not_lt.1 h3), Real.sin_pi_div_two, div_one]
    have hge : 1 ≤ 1 / Real.sin c := by
      rw [le_div_iff₀ hspos, one_mul]; exact Real.sin_le_one c
    have hle : 1 / Real.sin c ≤ Real.sqrt 2 := by
      rw [div_le_iff₀ hspos]
      have h22 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      nlinarith
    have hM : min (Real.sqrt 2) (max (cscOne c) 1) = 1 / Real.sin c := by
      rw [hcsc, max_eq_left hge, min_eq_right hle]
    simp only [chi, h1, ↓reduceIte, hM, mul_one]
    ring
  · have hset : Ioc (π / 4) (π / 2) ∩ Iio c = Ioc (π / 4) (π / 2) := by
      ext t
      simp only [mem_inter_iff, mem_Ioc, mem_Iio]
      constructor
      · exact fun h => h.1
      · exact fun h => ⟨h, by linarith [h.2]⟩
    rw [hset, ← intervalIntegral.integral_of_le hab, aux_highar_int_wpart hd hab le_rfl,
      Real.sin_pi_div_two]
    have hcsc : cscOne c = 1 := by
      simp [cscOne, not_lt.2 h2.le]
    simp only [chi, h1, ↓reduceIte, hcsc, max_self, min_eq_right hsq1, mul_one, div_one, one_pow]
    ring

/-- `∫ 1[c < p] dω = ω{c < p}`. -/
private lemma aux_highar_integral_ite {d : ℕ} {p : sphere (0 : E d) 1 → ℝ} (hp : Measurable p)
    (c : ℝ) : ∫ u, (if c < p u then (1 : ℝ) else 0) ∂(omega d) =
      (omega d).real {u | c < p u} := by
  rw [← integral_indicator_one (measurableSet_lt measurable_const hp)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]

/-- **Kernel by parts** (hypothesis: `β`
measurable with values in `[0°, 180°]`, nothing else): layer cake for `χ_{1,d}` and Tonelli
(`w ≥ 0` on `(45°, 90°)`). -/
theorem kernel_by_parts {d : ℕ} (hd : 2 ≤ d) {β : sphere (0 : E d) 1 → ℝ} (hβ : Measurable β)
    (hβ0 : ∀ u, 0 ≤ β u) (hβπ : ∀ u, β u ≤ π) :
    ∫ u, chi d 1 (β u) ∂(omega d) =
      (Real.sqrt 2 ^ d - T d) * (omega d).real {u | π / 4 < β u} -
        ∫ t in (π / 4)..(π / 2), wpart d t * (omega d).real {u | t < β u} := by
  have hd1 : 1 ≤ d := by omega
  have hab : π / 4 ≤ π / 2 := by linarith [Real.pi_pos]
  set A := Real.sqrt 2 ^ d - T d with hA
  set ν := (volume : Measure ℝ).restrict (Ioc (π / 4) (π / 2)) with hν
  set F : sphere (0 : E d) 1 → ℝ → ℝ := fun u t => wpart d t * (if t < β u then 1 else 0)
    with hFdef
  have hpt : ∀ u, chi d 1 (β u) = A * (if π / 4 < β u then 1 else 0) - ∫ t, F u t ∂ν := by
    intro u
    rw [aux_highar_chi_layer hd1 (β u), intervalIntegral.integral_of_le hab]
  have hwI : IntegrableOn (wpart d) (Ioc (π / 4) (π / 2)) :=
    ((aux_highar_wpart_continuousOn d le_rfl).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hFint : Integrable (Function.uncurry F) ((omega d).prod ν) := by
    have h1 : Integrable (fun z : sphere (0 : E d) 1 × ℝ => (1 : ℝ) * wpart d z.2)
        ((omega d).prod ν) := (integrable_const (1 : ℝ)).mul_prod hwI
    have hm : Measurable fun z : sphere (0 : E d) 1 × ℝ => if z.2 < β z.1 then (1 : ℝ) else 0 :=
      Measurable.ite (measurableSet_lt measurable_snd (hβ.comp measurable_fst)) measurable_const
        measurable_const
    have h2 := h1.mul_bdd hm.aestronglyMeasurable (c := 1)
      (Filter.Eventually.of_forall fun z => by split_ifs <;> simp)
    refine h2.congr (Filter.Eventually.of_forall fun z => ?_)
    simp [hFdef, Function.uncurry]
  have hint1 : Integrable (fun u => A * (if π / 4 < β u then (1 : ℝ) else 0)) (omega d) := by
    have hm : Measurable fun u => if π / 4 < β u then (1 : ℝ) else 0 :=
      Measurable.ite (measurableSet_lt measurable_const hβ) measurable_const measurable_const
    exact (integrable_const A).mul_bdd hm.aestronglyMeasurable (c := 1)
      (Filter.Eventually.of_forall fun z => by split_ifs <;> simp)
  have hint2 : Integrable (fun u => ∫ t, F u t ∂ν) (omega d) := hFint.integral_prod_left
  calc ∫ u, chi d 1 (β u) ∂(omega d)
      = ∫ u, (A * (if π / 4 < β u then 1 else 0) - ∫ t, F u t ∂ν) ∂(omega d) :=
        integral_congr_ae (Filter.Eventually.of_forall hpt)
    _ = ∫ u, A * (if π / 4 < β u then 1 else 0) ∂(omega d) - ∫ u, ∫ t, F u t ∂ν ∂(omega d) :=
        integral_sub hint1 hint2
    _ = A * (omega d).real {u | π / 4 < β u} - ∫ t, ∫ u, F u t ∂(omega d) ∂ν := by
        rw [integral_integral_swap hFint, integral_const_mul, aux_highar_integral_ite hβ]
    _ = _ := by
        rw [intervalIntegral.integral_of_le hab]
        congr 1
        refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
        change ∫ u, wpart d t * (if t < β u then 1 else 0) ∂(omega d) = _
        rw [integral_const_mul, aux_highar_integral_ite hβ]

/-- `capClamp` agrees with `C_d` on `[0, π]`. -/
private lemma aux_highar_capClamp_of_mem (d : ℕ) {r : ℝ} (h0 : 0 ≤ r) (hπ : r ≤ π) :
    capClamp d r = capMeasure d r := by
  unfold capClamp; rw [min_eq_right hπ, max_eq_right h0]

private lemma aux_highar_capClamp_of_neg (d : ℕ) {r : ℝ} (h : r < 0) : capClamp d r = 0 := by
  unfold capClamp
  rw [min_eq_right (h.le.trans Real.pi_pos.le), max_eq_left h.le, capMeasure_zero]

/-- `p(t) = 1 − G_X(t)` (complement in a probability space). -/
private lemma aux_highar_uncovered_eq {d : ℕ} (hd : 1 ≤ d) (X : Finset (E d)) (t : ℝ) :
    uncovered d X t = 1 - G X t := by
  have hm : MeasurableSet {u : sphere (0 : E d) 1 | alphaE X (u : E d) ≤ t} :=
    (isClosed_sublevel_alphaE X t).measurableSet
  have hc : {u : sphere (0 : E d) 1 | t < alphaE X (u : E d)} =
      {u : sphere (0 : E d) 1 | alphaE X (u : E d) ≤ t}ᶜ := by
    ext u; simp
  rw [uncovered, hc, measureReal_compl hm, measureReal_def, omega_univ hd, ENNReal.toReal_one,
    G]

private lemma aux_highar_G_le_one {d : ℕ} (hd : 1 ≤ d) (X : Finset (E d)) (t : ℝ) :
    G X t ≤ 1 := by
  unfold G
  calc (omega d).real {u : sphere (0 : E d) 1 | alphaE X (u : E d) ≤ t}
      ≤ (omega d).real univ := measureReal_mono (subset_univ _)
    _ = 1 := by rw [measureReal_def, omega_univ hd, ENNReal.toReal_one]

private lemma aux_highar_uncovered_mem {d : ℕ} (hd : 1 ≤ d) (X : Finset (E d)) (t : ℝ) :
    0 ≤ uncovered d X t ∧ uncovered d X t ≤ 1 := by
  refine ⟨measureReal_nonneg, ?_⟩
  rw [aux_highar_uncovered_eq hd]
  have : 0 ≤ G X t := measureReal_nonneg
  linarith

/-- `w ≥ 0` on `[45°, 90°]`. -/
private lemma aux_highar_wpart_nonneg (d : ℕ) {t : ℝ} (ht : t ∈ Icc (π / 4) (π / 2)) :
    0 ≤ wpart d t := by
  have hs : 0 < Real.sin t :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1, Real.pi_pos]) (by linarith [ht.2, Real.pi_pos])
  have hc : 0 ≤ Real.cos t :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
  unfold wpart
  positivity

/-- **The Lévy step of the comparison**: `p(t) ≤ C_d(R(X) − t)` (clamped) for `t ∈ [45°, 90°]`. -/
private lemma aux_highar_uncovered_le {d : ℕ} (hd : 2 ≤ d) (X : Finset (E d)) (hne : X.Nonempty)
    (hX : ∀ η ∈ X, ‖η‖ = 1) {t : ℝ} (ht : t ∈ Icc (π / 4) (π / 2)) :
    uncovered d X t ≤ capClamp d (Rlevy d X - t) := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨e, he⟩ := hne
  have heu := hX e he
  obtain ⟨hq0, hq1⟩ := aux_highar_uncovered_mem hd1 X (π / 4)
  set q := uncovered d X (π / 4) with hq
  set ρ₁ := capInv d q with hρ₁
  have hρ₁0 : 0 ≤ ρ₁ := aux_highar_capInv_nonneg d q
  have hρ₁π : ρ₁ ≤ π := aux_highar_capInv_le_pi d q
  have hCρ₁ : capMeasure d ρ₁ = q := aux_highar_capMeasure_capInv hd hq0 hq1
  have hR : Rlevy d X - t = π / 4 + ρ₁ - t := rfl
  rw [hR]
  -- `ρ₀ = π − ρ₁` has `C_d(ρ₀) = G_X(45°)`
  have hCρ₀ : capMeasure d (π - ρ₁) = G X (π / 4) := by
    rw [capMeasure_pi_sub hd hρ₁0 hρ₁π, hCρ₁, hq, aux_highar_uncovered_eq hd1]; ring
  rcases eq_or_lt_of_le ht.1 with h | h
  · rw [← h, show π / 4 + ρ₁ - π / 4 = ρ₁ by ring,
      aux_highar_capClamp_of_mem d hρ₁0 hρ₁π, hCρ₁]
  set ε := t - π / 4 with hε
  have hεpos : 0 < ε := by linarith
  rcases le_or_gt (π - ρ₁ + ε) π with hle | hgt
  · have hlevy := levy_code hd X ⟨e, he⟩ hX (x := π / 4) (by positivity) heu
      (by linarith) (by linarith) hCρ₀ hεpos hle
    rw [show π / 4 + ε = t by ring] at hlevy
    have hr0 : 0 ≤ π - ρ₁ + ε := by linarith
    have hsym := capMeasure_pi_sub hd hr0 hle
    rw [show π - (π - ρ₁ + ε) = π / 4 + ρ₁ - t by ring] at hsym
    rw [aux_highar_capClamp_of_mem d (by linarith) (by linarith), hsym,
      aux_highar_uncovered_eq hd1]
    linarith
  · rw [aux_highar_capClamp_of_neg d (by linarith), aux_highar_uncovered_eq hd1]
    suffices hG : 1 ≤ G X t by linarith
    rcases eq_or_lt_of_le hρ₁0 with h0 | h0
    · rw [← h0, sub_zero, capMeasure_pi hd] at hCρ₀
      rw [hCρ₀]; exact G_mono X (by linarith)
    · have hlevy := levy_code hd X ⟨e, he⟩ hX (x := π / 4) (by positivity) heu
        (by linarith) (by linarith) hCρ₀ h0 (by linarith)
      rw [show π - ρ₁ + ρ₁ = π by ring, capMeasure_pi hd] at hlevy
      exact hlevy.trans (G_mono X (by linarith))

/-- **Lévy comparison**: for every finite nonempty code `X ⊂ S^{d−1}`,
`E_u[χ_{1,d}(α_X(u))] ≥ Φ_d(R(X))`. The paper's hypothesis `0 < p_X(45°) < 1` makes `R(X)`
defined; here `R(X)` is total and the theorem needs only a nonempty code. Modulo
`levy_isoperimetric` (through `levy_code`): `ω(X ⊕ t) ≥ C_d(r_A + t − 45°)` for
`t ∈ [45°, 90°]`, where `C_d(r_A) = ω(X ⊕ 45°)`, so `p(t) ≤ C_d(R(X) − t)` and `w ≥ 0` keeps the
direction. -/
theorem levy_comparison {d : ℕ} (hd : 2 ≤ d) (X : Finset (E d)) (hne : X.Nonempty)
    (hX : ∀ η ∈ X, ‖η‖ = 1) :
    Phi d (Rlevy d X) ≤ ∫ u, chi d 1 (alphaE X (u : E d)) ∂(omega d) := by
  have hd1 : 1 ≤ d := by omega
  have hab : π / 4 ≤ π / 2 := by linarith [Real.pi_pos]
  rw [kernel_by_parts hd (measurable_alphaE X) (fun u => alphaE_nonneg X _)
    (fun u => alphaE_le_pi X _)]
  change _ ≤ (Real.sqrt 2 ^ d - T d) * uncovered d X (π / 4) -
    ∫ t in (π / 4)..(π / 2), wpart d t * uncovered d X t
  obtain ⟨hq0, hq1⟩ := aux_highar_uncovered_mem hd1 X (π / 4)
  have hfirst : capClamp d (Rlevy d X - π / 4) = uncovered d X (π / 4) := by
    rw [show Rlevy d X - π / 4 = capInv d (uncovered d X (π / 4)) by unfold Rlevy; ring,
      aux_highar_capClamp_of_mem d (aux_highar_capInv_nonneg d _)
        (aux_highar_capInv_le_pi d _), aux_highar_capMeasure_capInv hd hq0 hq1]
  unfold Phi
  rw [hfirst]
  have hw : ContinuousOn (wpart d) (uIcc (π / 4) (π / 2)) := by
    rw [uIcc_of_le hab]; exact aux_highar_wpart_continuousOn d le_rfl
  have hanti : Antitone (uncovered d X) := fun t t' htt' =>
    measureReal_mono fun u hu => lt_of_le_of_lt htt' hu
  have hint1 : IntervalIntegrable (fun t => wpart d t * uncovered d X t) volume (π / 4) (π / 2) :=
    hanti.intervalIntegrable.continuousOn_mul hw
  have hcl : Continuous fun t => capClamp d (Rlevy d X - t) := by
    unfold capClamp
    exact (capMeasure_continuous hd).comp (continuous_const.max (continuous_const.min
      (continuous_const.sub continuous_id)))
  have hint2 : IntervalIntegrable (fun t => wpart d t * capClamp d (Rlevy d X - t)) volume
      (π / 4) (π / 2) :=
    hcl.intervalIntegrable _ _ |>.continuousOn_mul hw
  have hmono := intervalIntegral.integral_mono_on hab hint1 hint2 fun t ht =>
    mul_le_mul_of_nonneg_left (aux_highar_uncovered_le hd X hne hX ht)
      (aux_highar_wpart_nonneg d ht)
  linarith

/-! ### Bounds on the Lévy radius `R` -/

/-- `C_d⁻¹` is monotone. -/
theorem capInv_mono (d : ℕ) {s s' : ℝ} (h : s ≤ s') : capInv d s ≤ capInv d s' := by
  unfold capInv
  rcases Set.eq_empty_or_nonempty {r : ℝ | 0 ≤ r ∧ r ≤ π ∧ capMeasure d r ≤ s} with he | he
  · rw [he, Real.sSup_empty]; exact aux_highar_capInv_nonneg d s'
  · exact csSup_le_csSup (aux_highar_bdd d s') he fun r hr => ⟨hr.1, hr.2.1, hr.2.2.trans h⟩

/-- **`R`-bounds (b)**, monotonicity: `X ⊇ X′ ⟹ R(X) ≤ R(X′)` (`β_X ≤ β_{X′}`
pointwise). -/
theorem Rlevy_anti {d : ℕ} {X X' : Finset (E d)} (h : X' ⊆ X) : Rlevy d X ≤ Rlevy d X' := by
  unfold Rlevy
  refine add_le_add le_rfl (capInv_mono d ?_)
  exact measureReal_mono fun u hu => lt_of_lt_of_le hu (aux_highar_alphaE_anti h _)

/-- Two closed `r`-caps about unit points at angle `≥ 2r` meet in an `ω`-null set (the meet lies on
the bisecting hyperplane `⟪v, η − η'⟫ = 0`). -/
private lemma aux_highar_cap_aedisjoint {d : ℕ} {η η' : E d} (hη : ‖η‖ = 1) (hη' : ‖η'‖ = 1)
    (hne : η ≠ η') {r : ℝ} (hsep : 2 * r ≤ angle η η') :
    AEDisjoint (omega d) (cap η r) (cap η' r) := by
  refine measure_mono_null ?_ (omega_hyperplane_null (sub_ne_zero.2 hne))
  rintro v ⟨hv, hv'⟩
  change angle (v : E d) η ≤ r at hv
  change angle (v : E d) η' ≤ r at hv'
  change ⟪(v : E d), η - η'⟫ = 0
  have htri := angle_le_angle_add_angle η (v : E d) η'
  rw [angle_comm η (v : E d)] at htri
  have heq : angle (v : E d) η = angle (v : E d) η' := by linarith
  have hvn : ‖(v : E d)‖ = 1 := by simp
  have hc := congrArg Real.cos heq
  rw [cos_angle, cos_angle, hvn, hη, hη'] at hc
  rw [inner_sub_right]
  simpa using sub_eq_zero.2 hc

/-- `G_X(γ/2) = |X|·C_d(γ/2)` for a `γ`-separated unit code (`γ ≤ 2π`): the closed `γ/2`-caps are
pairwise `ω`-a.e. disjoint. -/
private lemma aux_highar_G_half_gamma {d : ℕ} (hd : 2 ≤ d) (X : Finset (E d)) (hne : X.Nonempty)
    (hX : ∀ η ∈ X, ‖η‖ = 1) {γ : ℝ} (hγ : 0 ≤ γ) (hγ' : γ ≤ 2 * π) (hsep : Separated X γ) :
    G X (γ / 2) = X.card * capMeasure d (γ / 2) := by
  unfold G
  rw [sublevel_alphaE_eq_biUnion_cap X hne, measureReal_biUnion_finset₀]
  · rw [Finset.sum_congr rfl fun η hη => omega_cap hd (hX η hη) (by linarith) (by linarith),
      Finset.sum_const, nsmul_eq_mul]
  · intro η hη η' hη' hne'
    exact aux_highar_cap_aedisjoint (hX η hη) (hX η' hη') hne'
      (by linarith [hsep η hη η' hη' hne'])
  · exact fun η _ => (isClosed_cap η _).measurableSet.nullMeasurableSet

/-- `C_d⁻¹(0) = 0`. -/
private lemma aux_highar_capInv_zero {d : ℕ} (hd : 2 ≤ d) : capInv d 0 = 0 := by
  have := aux_highar_capInv_capMeasure hd le_rfl Real.pi_pos.le
  rwa [capMeasure_zero] at this

/-- **`Rlevy_le_Rmax`, with the hypotheses it needs**: the arity cap holds for a nonempty code
whose `45°`-uncovered set is not null, `R(X) > 45°` — the hole clause supplies this in every use
(`R(X) ≥ R(𝒴_i) ≥ arccos t(2) > 45°`). Both hypotheses are needed: see
`aux_highar_Rlevy_le_Rmax_counterexample` (`X = ∅`) and
`aux_highar_Rlevy_le_Rmax_hexagon_counterexample` (`d = 2`, the regular hexagon, `R(X) = 45°`). -/
theorem aux_highar_Rlevy_le_Rmax_repaired {d : ℕ} (hd : 2 ≤ d) (X : Finset (E d))
    (hne : X.Nonempty) (hX : ∀ η ∈ X, ‖η‖ = 1) {γ : ℝ} (hγ : 0 < γ) (hγ' : γ ≤ π / 2)
    (hsep : Separated X γ) (hR : π / 4 < Rlevy d X) : Rlevy d X ≤ Rmax d X.card γ := by
  have hd1 : 1 ≤ d := by omega
  have hpi := Real.pi_pos
  obtain ⟨e, he⟩ := hne
  have heu := hX e he
  -- step 1: `G_X(γ/2) = m C_d(γ/2)`
  have hG := aux_highar_G_half_gamma hd X ⟨e, he⟩ hX hγ.le (by linarith) hsep
  have hs0 : 0 ≤ G X (γ / 2) := measureReal_nonneg
  have hs1 := aux_highar_G_le_one hd1 X (γ / 2)
  set ρ := capInv d (G X (γ / 2)) with hρ
  have hρ0 : 0 ≤ ρ := aux_highar_capInv_nonneg d _
  have hρπ : ρ ≤ π := aux_highar_capInv_le_pi d _
  have hCρ : capMeasure d ρ = G X (γ / 2) := aux_highar_capMeasure_capInv hd hs0 hs1
  -- `R(X) > 45°` forces `G_X(45°) < 1`
  have hG45 : G X (π / 4) < 1 := by
    by_contra hc
    have hp : uncovered d X (π / 4) ≤ 0 := by
      rw [aux_highar_uncovered_eq hd1]; linarith
    have := capInv_mono d hp
    rw [aux_highar_capInv_zero hd] at this
    unfold Rlevy at hR
    linarith
  -- step 2: Lévy from `γ/2` to `45°`: `C_d(ρ + 45° − γ/2) ≤ G_X(45°)`, with `ρ + 45° − γ/2 ≤ π`
  set ε := π / 4 - γ / 2 with hε
  have hε0 : 0 ≤ ε := by linarith
  have hstep : ρ + ε ≤ π ∧ capMeasure d (ρ + ε) ≤ G X (π / 4) := by
    rcases eq_or_lt_of_le hε0 with h0 | h0
    · rw [← h0, add_zero, hCρ]
      exact ⟨hρπ, G_mono X (by linarith)⟩
    rcases le_or_gt (ρ + ε) π with hle | hgt
    · refine ⟨hle, ?_⟩
      have := levy_code hd X ⟨e, he⟩ hX (x := γ / 2) (by linarith) heu hρ0 hρπ hCρ h0 hle
      rwa [show γ / 2 + ε = π / 4 by ring] at this
    · exfalso
      rcases eq_or_lt_of_le hρπ with hρeq | hρlt
      · rw [hρeq, capMeasure_pi hd] at hCρ
        have := G_mono X (show γ / 2 ≤ π / 4 by linarith)
        linarith
      · have := levy_code hd X ⟨e, he⟩ hX (x := γ / 2) (by linarith) heu hρ0 hρπ hCρ
          (sub_pos.2 hρlt) (by linarith)
        rw [show ρ + (π - ρ) = π by ring, capMeasure_pi hd] at this
        have := this.trans (G_mono X (show γ / 2 + (π - ρ) ≤ π / 4 by linarith))
        linarith
  obtain ⟨hrπ, hCr⟩ := hstep
  have hr0 : 0 ≤ ρ + ε := by linarith
  -- `p(45°) ≤ C_d(π − ρ − ε)`, so `C_d⁻¹(p(45°)) ≤ π − ρ − ε`
  have hp : uncovered d X (π / 4) ≤ capMeasure d (π - (ρ + ε)) := by
    rw [capMeasure_pi_sub hd hr0 hrπ, aux_highar_uncovered_eq hd1]; linarith
  have hinv := capInv_mono d hp
  rw [aux_highar_capInv_capMeasure hd (by linarith) (by linarith)] at hinv
  -- `ρ ≥ C_d⁻¹(m C_d(γ/2))`
  have hρm : capInv d (X.card * capMeasure d (γ / 2)) ≤ ρ := by rw [hρ, hG]
  unfold Rlevy Rmax
  linarith

/-- **`Rlevy_le_Rmax` is false for the empty code** (any `d ≥ 2`, any `γ ∈ (0, 90°)`):
`R(∅) = 45° + C_d⁻¹(1) = 225°`, while `R_max(0, γ) = 180° + γ/2 − C_d⁻¹(0) ≤ 180° + γ/2 < 225°`. -/
lemma aux_highar_Rlevy_le_Rmax_counterexample :
    ¬ (∀ (d : ℕ), 2 ≤ d → ∀ (X : Finset (E d)), (∀ η ∈ X, ‖η‖ = 1) → ∀ (γ : ℝ), 0 < γ →
      γ ≤ π / 2 → Separated X γ → Rlevy d X ≤ Rmax d X.card γ) := by
  intro h
  have hpi := Real.pi_pos
  have h2 := h 2 le_rfl ∅ (by simp) (π / 4) (by positivity) (by linarith)
    (fun η hη => by simp at hη)
  have hunc : uncovered 2 (∅ : Finset (E 2)) (π / 4) = 1 := by
    have : {u : sphere (0 : E 2) 1 | π / 4 < alphaE (∅ : Finset (E 2)) (u : E 2)} = univ := by
      ext u; simp [alphaE]; linarith
    rw [uncovered, this, measureReal_def, omega_univ (by norm_num), ENNReal.toReal_one]
  have hinv1 : capInv 2 1 = π :=
    le_antisymm (aux_highar_capInv_le_pi 2 1)
      (aux_highar_le_capInv hpi.le le_rfl (by rw [capMeasure_pi le_rfl]))
  unfold Rlevy Rmax at h2
  rw [hunc, hinv1, Finset.card_empty] at h2
  have := aux_highar_capInv_nonneg 2 ((0 : ℕ) * capMeasure 2 (π / 4 / 2))
  linarith

/-- The regular hexagon in `E 2`: `(cos(kπ/3), sin(kπ/3))`. -/
private def aux_highar_hexpt (k : ℕ) : E 2 := !₂[Real.cos (k * π / 3), Real.sin (k * π / 3)]

private lemma aux_highar_hexpt_inner (j k : ℕ) :
    ⟪aux_highar_hexpt j, aux_highar_hexpt k⟫ = Real.cos (((j : ℝ) - k) * π / 3) := by
  simp [aux_highar_hexpt, PiLp.inner_apply, Fin.sum_univ_two]
  rw [show ((j : ℝ) - k) * π / 3 = j * π / 3 - k * π / 3 by ring, Real.cos_sub]
  ring

private lemma aux_highar_hexpt_norm (k : ℕ) : ‖aux_highar_hexpt k‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [aux_highar_hexpt]

private lemma aux_highar_cos_le_half {x : ℝ} (h1 : π / 3 ≤ x) (h2 : x ≤ 5 * π / 3) :
    Real.cos x ≤ 1 / 2 := by
  have hpi := Real.pi_pos
  rcases le_total x π with h | h
  · rw [← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) h h1
  · rw [← Real.cos_pi_div_three, ← Real.cos_two_pi_sub]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)

private lemma aux_highar_hexpt_inner_le {j k : ℕ} (hj : j < 6) (hk : k < 6) (hjk : j ≠ k) :
    ⟪aux_highar_hexpt j, aux_highar_hexpt k⟫ ≤ 1 / 2 := by
  have hpi := Real.pi_pos
  rw [aux_highar_hexpt_inner]
  rcases lt_or_gt_of_ne hjk with h | h
  · have h1 : (j : ℝ) + 1 ≤ k := by exact_mod_cast h
    have h2 : (k : ℝ) ≤ 5 := by exact_mod_cast (by omega : k ≤ 5)
    have h3 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    rw [← Real.cos_neg, show -(((j : ℝ) - k) * π / 3) = ((k : ℝ) - j) * π / 3 by ring]
    exact aux_highar_cos_le_half (by nlinarith) (by nlinarith)
  · have h1 : (k : ℝ) + 1 ≤ j := by exact_mod_cast h
    have h2 : (j : ℝ) ≤ 5 := by exact_mod_cast (by omega : j ≤ 5)
    have h3 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    exact aux_highar_cos_le_half (by nlinarith) (by nlinarith)

/-- **`Rlevy_le_Rmax` is false for nonempty codes too** (`d = 2`, `γ = 60°`, `X` the regular
hexagon): the six closed `30°`-arcs tile the circle, `6·C_2(30°) = 1`, so
`R_max(6, 60°) = 180° + 30° − C_2⁻¹(1) = 30°`, while `R(X) ≥ 45°` always. The arity-cap
proof needs `X ⊕ (γ/2 + (45° − γ/2))` not to exhaust the sphere, i.e. `R(X) > 45°`
(`aux_highar_Rlevy_le_Rmax_repaired`). -/
lemma aux_highar_Rlevy_le_Rmax_hexagon_counterexample :
    ¬ (∀ (d : ℕ), 2 ≤ d → ∀ (X : Finset (E d)), X.Nonempty → (∀ η ∈ X, ‖η‖ = 1) → ∀ (γ : ℝ),
      0 < γ → γ ≤ π / 2 → Separated X γ → Rlevy d X ≤ Rmax d X.card γ) := by
  intro h
  have hpi := Real.pi_pos
  set X : Finset (E 2) := (Finset.range 6).image aux_highar_hexpt with hXdef
  have hinj : Set.InjOn aux_highar_hexpt (Finset.range 6 : Set ℕ) := by
    intro j hj k hk hjk
    by_contra hne
    have hj' : j < 6 := Finset.mem_range.1 hj
    have hk' : k < 6 := Finset.mem_range.1 hk
    have hle := aux_highar_hexpt_inner_le hj' hk' hne
    rw [← hjk, real_inner_self_eq_norm_sq, aux_highar_hexpt_norm] at hle
    norm_num at hle
  have hcard : X.card = 6 := by
    rw [hXdef, Finset.card_image_of_injOn hinj, Finset.card_range]
  have hunit : ∀ η ∈ X, ‖η‖ = 1 := by
    intro η hη
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hη
    exact aux_highar_hexpt_norm k
  have hsep : Separated X (π / 3) := by
    intro η hη η' hη' hne
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hη
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hη'
    have hjk : j ≠ k := fun h => hne (by rw [h])
    have hle := aux_highar_hexpt_inner_le (Finset.mem_range.1 hj) (Finset.mem_range.1 hk) hjk
    unfold angle
    rw [aux_highar_hexpt_norm, aux_highar_hexpt_norm, mul_one, div_one]
    calc π / 3 = Real.arccos (1 / 2) := by
          rw [← Real.cos_pi_div_three, Real.arccos_cos (by positivity) (by linarith)]
      _ ≤ _ := Real.arccos_le_arccos hle
  have h2 := h 2 le_rfl X ⟨aux_highar_hexpt 0, Finset.mem_image_of_mem _ (by simp)⟩ hunit
    (π / 3) (by positivity) (by linarith) hsep
  have hC2 : ∀ x, capMeasure 2 x = x / π := fun x => by unfold capMeasure; simp
  have hinv1 : capInv 2 1 = π :=
    le_antisymm (aux_highar_capInv_le_pi 2 1)
      (aux_highar_le_capInv hpi.le le_rfl (by rw [capMeasure_pi le_rfl]))
  have h61 : ((6 : ℕ) : ℝ) * capMeasure 2 (π / 3 / 2) = 1 := by
    rw [hC2]; field_simp; norm_num
  unfold Rlevy Rmax at h2
  rw [hcard, h61, hinv1] at h2
  have := aux_highar_capInv_nonneg 2 (uncovered 2 X (π / 4))
  linarith

/-- **`R`-bounds (c)**, the arity cap: a code of `m` points pairwise `≥ γ`,
`0 < γ ≤ 90°`, has `R(X) ≤ R_max(m, γ)` (the open `γ/2`-caps are disjoint, so
`ω(X ⊕ γ/2) ≥ m C_d(γ/2)`; then Lévy on `X ⊕ 45° = (X ⊕ γ/2) ⊕ (45° − γ/2)`). Modulo
`levy_isoperimetric`. -/
theorem Rlevy_le_Rmax {d : ℕ} (hd : 2 ≤ d) (X : Finset (E d)) (hne : X.Nonempty)
    (hX : ∀ η ∈ X, ‖η‖ = 1) {γ : ℝ} (hγ : 0 < γ) (hγ' : γ ≤ π / 2) (hsep : Separated X γ)
    (hR : π / 4 < Rlevy d X) : Rlevy d X ≤ Rmax d X.card γ :=
  -- Without the `R(X) > 45°` clause the arity cap
  -- is false when `X ⊕ 45°` is the whole sphere — `X = ∅`
  -- (`aux_highar_Rlevy_le_Rmax_counterexample`) and the hexagon at `d = 2`, `γ = 60°`
  -- (`aux_highar_Rlevy_le_Rmax_hexagon_counterexample`): then `R(X) = 45°` while `R_max` can be
  -- smaller, because Lévy cannot push a cap past radius `π`. The high-arity theorem has `R(X) ≥ arccos t(2)
  -- > 45°` from the hole clause, so nothing downstream changes. The paper's statement
  -- carries the clause ("`R(X′)` is defined (so that `R(X′) > π/4`)").
  aux_highar_Rlevy_le_Rmax_repaired hd X hne hX hγ hγ' hsep hR

/-- `R_max` is non-increasing in the arity (more points, larger footprint). -/
theorem Rmax_anti (d : ℕ) {m m' : ℕ} (h : m ≤ m') {γ : ℝ} (hγ : 0 ≤ γ) :
    Rmax d m' γ ≤ Rmax d m γ := by
  unfold Rmax
  have hC := aux_highar_capMeasure_nonneg d (by linarith : (0 : ℝ) ≤ γ / 2)
  have hmm : (m : ℝ) ≤ m' := by exact_mod_cast h
  linarith [capInv_mono d (mul_le_mul_of_nonneg_right hmm hC)]

/-- **`R`-bounds (a)**, the hole clause: if some unit `u` is at angle `≥ R_h`
from every point of `X`, with `45° ≤ R_h ≤ 180°`, then `R(X) ≥ R_h` (`β_X ≥ R_h − ∠(u, ·) > 45°`
on the cap of radius `R_h − 45°` about `u`). Here `R(X)` is total (`capInv` is an `sSup`), so the
paper's "if `R(X)` is defined" is vacuous; its first clause, `p_X(45°) ≥ C_d(R_h − 45°)`, is
the measure step of the proof. -/
theorem Rlevy_ge_of_hole {d : ℕ} (hd : 2 ≤ d) (X : Finset (E d)) {u : E d} (hu : ‖u‖ = 1)
    {R : ℝ} (hR : π / 4 ≤ R) (hR' : R ≤ π) (h : ∀ η ∈ X, R ≤ angle u η) : R ≤ Rlevy d X := by
  unfold Rlevy
  suffices hs : R - π / 4 ≤ capInv d (uncovered d X (π / 4)) by linarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  by_cases hr' : R - π / 4 - ε < 0
  · linarith [aux_highar_capInv_nonneg d (uncovered d X (π / 4))]
  have hr := not_lt.1 hr'
  suffices hle : R - π / 4 - ε ≤ capInv d (uncovered d X (π / 4)) by linarith
  refine aux_highar_le_capInv hr (by linarith [Real.pi_pos]) ?_
  rw [← omega_cap hd hu hr (by linarith [Real.pi_pos]), uncovered]
  refine measureReal_mono fun v hv => ?_
  change angle (v : E d) u ≤ R - π / 4 - ε at hv
  change π / 4 < alphaE X (v : E d)
  unfold alphaE
  split_ifs with hX
  · refine (Finset.lt_inf'_iff hX).2 fun η hη => ?_
    have := angle_le_angle_add_angle u (v : E d) η
    rw [angle_comm u (v : E d)] at this
    linarith [h η hη]
  · linarith [Real.pi_pos]

/-- **Pointed cells** (from `R`-bounds (a)): `θ(X) > 0 ⟹ R(X) ≥ 90°` (the polar cone has
interior, so some direction is at angle `> 90°` from every code point). Not used by the
assembly (the top rung
always carries the hole from `h_i < τ_d`). Proved: `θ(X) > 0` gives a
direction with `α_X ≥ 90°`, and the hole clause at `R_h = 90°`. -/
theorem Rlevy_ge_half_pi_of_pointed {d : ℕ} (hd : 2 ≤ d) (X : Finset (E d))
    (hX : ∀ η ∈ X, ‖η‖ = 1) (hθ : 0 < thetaCode X) : π / 2 ≤ Rlevy d X := by
  -- `θ(X) > 0` gives a direction `v` with `α_X(v) ≥ 90°`: a hole of radius `90°`.
  have hne : {u : sphere (0 : E d) 1 | π / 2 ≤ alphaE X (u : E d)}.Nonempty := by
    by_contra hc
    rw [Set.not_nonempty_iff_eq_empty] at hc
    unfold thetaCode at hθ
    rw [hc, measureReal_empty] at hθ
    exact lt_irrefl _ hθ
  obtain ⟨v, hv⟩ := hne
  change π / 2 ≤ alphaE X (v : E d) at hv
  refine Rlevy_ge_of_hole hd X (u := (v : E d)) (by simp) (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos]) fun η hη => ?_
  have hXne : X.Nonempty := ⟨η, hη⟩
  simp only [alphaE, hXne, dite_true] at hv
  exact hv.trans (Finset.inf'_le _ hη)

/-- `arccos t(2) > 45°` (`t(2) = (2/√3 − 1)/2 < 0.08 < cos 45°`). -/
theorem arccos_tHole_two_gt : π / 4 < Real.arccos (tHole 2) := by
  have h3 : (1.7 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : (0.7 : ℝ) < Real.sqrt 2 / 2 := by
    have : (1.4 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  have ht : tHole 2 < Real.sqrt 2 / 2 := by
    unfold tHole
    have : 2 / Real.sqrt 3 < 1.18 := by
      rw [div_lt_iff₀ (by linarith)]; linarith
    linarith
  have hlo : -1 ≤ tHole 2 := by
    unfold tHole
    have : 0 < 2 / Real.sqrt 3 := by positivity
    linarith
  calc π / 4 = Real.arccos (Real.sqrt 2 / 2) := by
        rw [← Real.cos_pi_div_four, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
    _ < Real.arccos (tHole 2) := Real.arccos_lt_arccos hlo ht (by
        have : Real.sqrt 2 / 2 < 1 := by
          have : Real.sqrt 2 < 2 := by
            rw [Real.sqrt_lt' (by norm_num)]; norm_num
          linarith
        linarith)

end Sausage
