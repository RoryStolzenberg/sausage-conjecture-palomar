module

public import SausageLean.Simplex.CapForms

@[expose] public section

/-!
# Bracketing an integral against the cap density by Riemann sums

The panel enclosure of the simplex recursion: for a bounded integrand `Φ` with per-panel bounds
`l_m ≤ Φ ≤ u_m` on `(x_m, x_{m+1})`, and `μ_m = C_n(x_{m+1}) − C_n(x_m) = ∫_{x_m}^{x_{m+1}} C_n′`,

  `Σ_{m<Q} l_m μ_m ≤ ∫_0^{x_Q} Φ(x) C_n′(x) dx ≤ Σ_{m<Q} u_m μ_m`.

The paper states it in the variable `s = cos x` with `λ_n`-masses; this is the same inequality in
the angle variable, with the panel bounds as hypotheses (the checker supplies them from the
monotone lookup tables).
-/

namespace Sausage.Simplex

open MeasureTheory Set Real intervalIntegral

/-- A measurable function bounded by `1` in absolute value is interval integrable against
`C_n′`. -/
theorem intervalIntegrable_mul_capDensity {n : ℕ} {Φ : ℝ → ℝ} (hΦm : Measurable Φ)
    (hΦb : ∀ x, |Φ x| ≤ 1) (a b : ℝ) :
    IntervalIntegrable (fun x => Φ x * capDensity n x) volume a b := by
  have hd : Continuous (capDensity n) := (Real.continuous_sin.pow _).div_const _
  rw [intervalIntegrable_iff]
  haveI : IsFiniteMeasure ((volume : Measure ℝ).restrict (Set.uIoc a b)) :=
    isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  refine Integrable.of_bound (C := 1 / |∫ t in (0 : ℝ)..π, Real.sin t ^ (n - 2)|)
    (hΦm.mul hd.measurable).aestronglyMeasurable ?_
  · refine Filter.Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_mul]
    unfold capDensity
    rw [abs_div, abs_pow]
    calc |Φ x| * (|Real.sin x| ^ (n - 2) / |∫ t in (0 : ℝ)..π, Real.sin t ^ (n - 2)|)
        ≤ 1 * (1 / |∫ t in (0 : ℝ)..π, Real.sin t ^ (n - 2)|) := by
          gcongr
          · exact hΦb x
          · exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one x)
      _ = _ := one_mul _

/-- **One panel** inside `[0, π]`: `l · μ ≤ ∫_a^b Φ C_n′ ≤ u · μ` from `l ≤ Φ ≤ u` on `(a, b)`. -/
theorem panel_bracket {n : ℕ} {Φ : ℝ → ℝ} (hΦm : Measurable Φ) (hΦb : ∀ x, |Φ x| ≤ 1)
    {a b l u : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ π) (hl : ∀ x ∈ Ioo a b, l ≤ Φ x)
    (hu : ∀ x ∈ Ioo a b, Φ x ≤ u) :
    l * (capMeasure n b - capMeasure n a) ≤ ∫ x in a..b, Φ x * capDensity n x ∧
      ∫ x in a..b, Φ x * capDensity n x ≤ u * (capMeasure n b - capMeasure n a) := by
  have hd : Continuous (capDensity n) := (Real.continuous_sin.pow _).div_const _
  have hd0 : ∀ x ∈ Ioo a b, 0 ≤ capDensity n x := fun x hx => by
    unfold capDensity
    exact div_nonneg (pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (ha.trans hx.1.le)
      (hx.2.le.trans hb)) _) (integral_sin_pow_pos n).le
  rw [capMeasure_sub_eq_integral, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  constructor
  · refine integral_mono_on_of_le_Ioo hab ?_ (intervalIntegrable_mul_capDensity hΦm hΦb a b)
      fun x hx => mul_le_mul_of_nonneg_right (hl x hx) (hd0 x hx)
    exact (continuous_const.mul hd).intervalIntegrable _ _
  · refine integral_mono_on_of_le_Ioo hab (intervalIntegrable_mul_capDensity hΦm hΦb a b) ?_
      fun x hx => mul_le_mul_of_nonneg_right (hu x hx) (hd0 x hx)
    exact (continuous_const.mul hd).intervalIntegrable _ _

/-- **The sum over the panels `0 ≤ m < Q`** of a partition `0 = x_0 ≤ x_1 ≤ … ≤ x_Q ≤ π`:
`Σ l_m μ_m ≤ ∫_0^{x_Q} Φ C_n′ ≤ Σ u_m μ_m` (the panel enclosure). -/
theorem integral_bracket {n : ℕ} {Φ : ℝ → ℝ} (hΦm : Measurable Φ) (hΦb : ∀ x, |Φ x| ≤ 1)
    {x : ℕ → ℝ} (Q : ℕ) (hx0 : x 0 = 0) (hmono : ∀ m < Q, x m ≤ x (m + 1)) (hxπ : x Q ≤ π)
    {l u : ℕ → ℝ} (hl : ∀ m < Q, ∀ y ∈ Ioo (x m) (x (m + 1)), l m ≤ Φ y)
    (hu : ∀ m < Q, ∀ y ∈ Ioo (x m) (x (m + 1)), Φ y ≤ u m) :
    (∑ m ∈ Finset.range Q, l m * (capMeasure n (x (m + 1)) - capMeasure n (x m)) ≤
        ∫ y in (0 : ℝ)..x Q, Φ y * capDensity n y) ∧
      ∫ y in (0 : ℝ)..x Q, Φ y * capDensity n y ≤
        ∑ m ∈ Finset.range Q, u m * (capMeasure n (x (m + 1)) - capMeasure n (x m)) := by
  -- `x` is monotone up to `Q`, so every node lies in `[0, π]`
  have hle : ∀ i j, i ≤ j → j ≤ Q → x i ≤ x j := by
    intro i j hij hjQ
    induction j with
    | zero => have : i = 0 := by omega
              rw [this]
    | succ j ih =>
      rcases Nat.eq_or_lt_of_le hij with h | h
      · rw [h]
      · exact (ih (by omega) (by omega)).trans (hmono j (by omega))
  have hnn : ∀ m ≤ Q, 0 ≤ x m := fun m hm => hx0 ▸ hle 0 m (Nat.zero_le _) hm
  have hπ : ∀ m ≤ Q, x m ≤ π := fun m hm => (hle m Q hm le_rfl).trans hxπ
  have hsum : ∑ m ∈ Finset.range Q, ∫ y in x m..x (m + 1), Φ y * capDensity n y =
      ∫ y in (0 : ℝ)..x Q, Φ y * capDensity n y := by
    rw [← hx0]
    exact sum_integral_adjacent_intervals fun m _ => intervalIntegrable_mul_capDensity hΦm hΦb _ _
  rw [← hsum]
  constructor
  · refine Finset.sum_le_sum fun m hm => ?_
    have hmQ := Finset.mem_range.1 hm
    exact (panel_bracket hΦm hΦb (hnn m hmQ.le) (hmono m hmQ) (hπ (m + 1) hmQ) (hl m hmQ)
      (hu m hmQ)).1
  · refine Finset.sum_le_sum fun m hm => ?_
    have hmQ := Finset.mem_range.1 hm
    exact (panel_bracket hΦm hΦb (hnn m hmQ.le) (hmono m hmQ) (hπ (m + 1) hmQ) (hl m hmQ)
      (hu m hmQ)).2

end Sausage.Simplex
