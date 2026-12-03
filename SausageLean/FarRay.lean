module

public import SausageLean.KeyProp
public import SausageLean.GeodesicPolar

@[expose] public section

/-!
# The per-ray objects of the far-claimant theorem: `Ψ₁`, the cut, the gain along a ray

The kernels `fcap`, `gcap`, `Psi1`, `aConst` are defined here (and used by `Peel.lean`).
Everything else is
the pointwise analysis of one geodesic ray from the far direction `η_f = dir c f`:

* `capIntegrand d c Q u` — the integrand of `M_cap(Q)` as a function on the sphere (`0` off the
  served set), so that `M_cap(Q) = ∫ capIntegrand dω` and polar coordinates about `η_f` apply.
* the algebra of `insert f Q` under the `√2` cap: a far wall is inert,
  the nearest angle becomes `min(∠(u, η_f), φ_Q(u))`, the served set gains `{⟨u, η_f⟩ > 0}`.
* `rayAngle c Q η w x = φ_Q(u(x))`, the nearest-base angle along `u(x) = geod η w x`, 1-Lipschitz
  in `x` (R2); `rayCut c Q η w = {x ∈ [0, π/2) : φ_Q(u(x)) ≥ 90°}`, the cut — an interval (R1), its
  infimum attained.
* `rayDelta` — the difference of the two integrands along the ray: `0` beyond `90°`, `f_cap(x)` on
  the cut, `≥ 0` off it, and `≥ g_cap(x, φ_Q(u(x)))` where `x < φ_Q(u(x))` (by
  monotonicity in `w_B`).
* the kernel facts those bounds rest on: `cscCap` and `f_cap` are non-increasing on `[0, π/2]`,
  `g_cap(x, ·)` is `≥ 0` and non-decreasing on `[x, π/2]`.
-/

open MeasureTheory Metric Set InnerProductGeometry
open scoped RealInnerProductSpace Real

noncomputable section

namespace Sausage

/-! ### `Ψ₁`, the per-ray gain -/

/-- `f_cap(x) = K_d min(csc x, √2)^d − 2`, the kernel on the cut. -/
def fcap (d : ℕ) (x : ℝ) : ℝ := K d * cscCap x ^ d - 2

/-- `g_cap(x, p) = K_d [min(sec p, csc x, √2)^d − h(p)^d] ≥ 0` for `x < p`, the served-side gain
(`g_cap(x, 90°) = K_d[min(csc x, √2)^d − 1]`). -/
def gcap (d : ℕ) (x p : ℝ) : ℝ := K d * (min (secCap p) (cscCap x) ^ d - hRad p ^ d)

/-- **`Ψ₁^{(d)}(x₁)`** (the one-parameter reduction of the per-ray balance):
`∫_0^{x₁} g_cap(x, π/2 − x₁ + x) sin^{d−2}x dx + ∫_{x₁}^{π/2} f_cap(x) sin^{d−2}x dx`. -/
def Psi1 (d : ℕ) (x₁ : ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..x₁, gcap d x (π / 2 - x₁ + x) * Real.sin x ^ (d - 2)) +
    ∫ x in x₁..(π / 2), fcap d x * Real.sin x ^ (d - 2)

/-- `a_d = Γ(d/2)/(√π Γ((d−1)/2))`, the ray constant `c_d`. -/
def aConst (d : ℕ) : ℝ := Real.Gamma (d / 2) / (Real.sqrt π * Real.Gamma ((d - 1) / 2))

/-- `g_cap(x, x) = 0` on `[0, π/2]`: `min(sec x, csc x, √2) = h(x)` there (at `x = π/2` both
sides are `1`). -/
private lemma aux_ray_gcap_diag {d : ℕ} {x : ℝ} (hx : x ≤ π / 2) : gcap d x x = 0 := by
  unfold gcap hRad wRad secCap
  rcases hx.lt_or_eq with hlt | rfl
  · simp only [hlt, ite_true]
    rw [show (2 : ℝ) / 2 = 1 by norm_num, sub_self, mul_zero]
  · have hcsc : cscCap (π / 2) = 1 := by
      unfold cscCap
      rw [Real.sin_pi_div_two]
      simp only [one_ne_zero, ite_false, div_one]
      exact min_eq_left (by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num)
    simp only [lt_irrefl, ite_false, hcsc]
    rw [min_eq_right (by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num), sub_self,
      mul_zero]

/-- `Ψ₁(π/2) = 0` exactly (`g_cap(x, x) = 0`, and the cut is empty). -/
theorem Psi1_half_pi (d : ℕ) : Psi1 d (π / 2) = 0 := by
  unfold Psi1
  rw [intervalIntegral.integral_same, add_zero]
  have h : EqOn (fun x => gcap d x (π / 2 - π / 2 + x) * Real.sin x ^ (d - 2)) (fun _ => 0)
      (uIcc 0 (π / 2)) := by
    intro x hx
    rw [uIcc_of_le (by positivity)] at hx
    simp only [sub_self, zero_add]
    rw [aux_ray_gcap_diag hx.2, zero_mul]
  rw [intervalIntegral.integral_congr h, intervalIntegral.integral_zero]

/-! ### The integrand of `M_cap` as a function on the sphere -/

section Ray

variable {d : ℕ}

/-- The integrand of `M_cap(Q)`: `K_d Φ_cap(u)^d − 2` on the served set `{A_Q > 0}`, `0` off it. -/
def capIntegrand (d : ℕ) (c : E d) (Q : Finset (E d)) (u : sphere (0 : E d) 1) : ℝ :=
  if 0 < maxCos (dirs c Q) (u : E d) then K d * routeRad c Q (u : E d) ^ d - 2 else 0

theorem Mcap_eq_integral_capIntegrand (c : E d) (Q : Finset (E d)) :
    Mcap d c Q = ∫ u, capIntegrand d c Q u ∂(omega d) := by
  unfold Mcap
  rw [← integral_indicator (measurableSet_served _)]
  rfl

theorem measurable_capIntegrand (c : E d) (Q : Finset (E d)) :
    Measurable (capIntegrand d c Q) :=
  Measurable.ite (measurableSet_served _)
    ((measurable_const.mul ((measurable_routeRad c Q).pow_const d)).sub measurable_const)
    measurable_const

theorem abs_capIntegrand_le (c : E d) (Q : Finset (E d)) (u : sphere (0 : E d) 1) :
    |capIntegrand d c Q u| ≤ K d * Real.sqrt 2 ^ d + 2 := by
  have hK := K_pos d
  have h0 := routeRad_nonneg c Q (u : E d)
  have hp : routeRad c Q (u : E d) ^ d ≤ Real.sqrt 2 ^ d :=
    pow_le_pow_left₀ h0 (routeRad_le_sqrt_two c Q u) d
  have hp0 : 0 ≤ routeRad c Q (u : E d) ^ d := pow_nonneg h0 d
  have hs : 0 ≤ K d * Real.sqrt 2 ^ d := mul_nonneg hK.le (pow_nonneg (Real.sqrt_nonneg 2) d)
  unfold capIntegrand
  split_ifs
  · rw [abs_le]
    constructor
    · nlinarith [mul_nonneg hK.le hp0]
    · nlinarith [mul_le_mul_of_nonneg_left hp hK.le]
  · rw [abs_zero]; linarith

/-! ### The algebra of `insert f Q` under the cap -/

/-- `α_{E ∪ {η}}(u) = min(∠(u, η), α_E(u))` (for `E = ∅`, `α_∅ = π ≥ ∠(u, η)`). -/
theorem alphaE_insert (η : E d) (Ecode : Finset (E d)) (u : E d) :
    alphaE (insert η Ecode) u = min (angle u η) (alphaE Ecode u) := by
  unfold alphaE
  by_cases h : Ecode.Nonempty
  · simp only [Finset.insert_nonempty, dite_true, h]
    rw [Finset.inf'_insert (H := h)]
  · rw [Finset.not_nonempty_iff_eq_empty] at h
    subst h
    simp only [insert_empty_eq, Finset.singleton_nonempty, dite_true, Finset.inf'_singleton,
      Finset.not_nonempty_empty, dite_false]
    exact (min_eq_left (angle_le_pi _ _)).symm

theorem maxCos_insert_pos_iff (η : E d) (Ecode : Finset (E d)) (u : E d) :
    0 < maxCos (insert η Ecode) u ↔ 0 < ⟪u, η⟫ ∨ 0 < maxCos Ecode u := by
  unfold maxCos
  by_cases h : Ecode.Nonempty
  · simp only [Finset.insert_nonempty, dite_true, h]
    rw [Finset.sup'_insert (H := h)]
    exact lt_sup_iff
  · rw [Finset.not_nonempty_iff_eq_empty] at h
    subst h
    simp only [insert_empty_eq, Finset.singleton_nonempty, dite_true, Finset.sup'_singleton,
      Finset.not_nonempty_empty, dite_false]
    constructor
    · exact Or.inl
    · rintro (h | h)
      · exact h
      · norm_num at h

/-- `α_E(u) ≥ 90° ⟺ A_E(u) ≤ 0` (the empty code included: `π ≥ π/2`, `−1 ≤ 0`). -/
theorem half_pi_le_alphaE_iff (Ecode : Finset (E d)) (u : E d) :
    π / 2 ≤ alphaE Ecode u ↔ maxCos Ecode u ≤ 0 := by
  unfold maxCos alphaE
  split_ifs with hne
  · rw [Finset.sup'_le_iff, Finset.le_inf'_iff]
    exact forall₂_congr fun η _ => inner_nonpos_iff_pi_div_two_le_angle.symm
  · constructor
    · intro _; norm_num
    · intro _; linarith [Real.pi_pos]

/-- `∠(u, ŷ_b) = ∠(u, b − c)` for every `b` (for `b = c` both are `∠(u, 0) = π/2`). -/
private lemma aux_ray_angle_dir (u c b : E d) : angle u (dir c b) = angle u (b - c) := by
  by_cases h : b = c
  · subst h
    simp [dir]
  · exact angle_smul_right_of_pos u (b - c) (inv_pos.2 (norm_pos_iff.2 (sub_ne_zero.2 h)))

/-- `min(min(t, W), s) = min(W, s)` when `s ≤ t`. -/
private lemma aux_ray_min_min_of_le {t W s : ℝ} (h : s ≤ t) : min (min t W) s = min W s := by
  rw [min_comm t W, min_assoc, min_eq_right h]

/-- A far wall (`L_f ≥ 2√2`) is inert under the `√2` cap: `(L_f/2) sec x_f ≥ √2` wherever it
binds. -/
theorem wallRad_insert_far {c f : E d} (hf : 2 * Real.sqrt 2 ≤ dist f c) (Q : Finset (E d))
    (u : E d) :
    min (wallRad c (insert f Q) u) (Real.sqrt 2) = min (wallRad c Q u) (Real.sqrt 2) := by
  have hs2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hterm : Real.sqrt 2 ≤ (if 0 < Real.cos (angle u (f - c)) then
      dist f c / 2 / Real.cos (angle u (f - c)) else Real.sqrt 2) := by
    split_ifs with hcos
    · rw [le_div_iff₀ hcos]
      nlinarith [Real.cos_le_one (angle u (f - c))]
    · exact le_rfl
  unfold wallRad
  by_cases hQ : Q.Nonempty
  · simp only [Finset.insert_nonempty, hQ, dite_true]
    rw [Finset.inf'_insert (H := hQ)]
    exact aux_ray_min_min_of_le hterm
  · rw [Finset.not_nonempty_iff_eq_empty] at hQ
    subst hQ
    simp only [insert_empty_eq, Finset.singleton_nonempty, dite_true, Finset.inf'_singleton,
      Finset.not_nonempty_empty, dite_false, min_self]
    exact min_eq_right hterm

/-- In the polar cone of `Q` every wall is beyond `90°`, so the wall term is the cap `√2`. -/
theorem wallRad_eq_sqrt_two_of_half_pi_le (c : E d) (Q : Finset (E d)) {u : E d}
    (h : π / 2 ≤ alphaE (dirs c Q) u) : wallRad c Q u = Real.sqrt 2 := by
  unfold wallRad
  split_ifs with hQ
  · refine le_antisymm ?_ (Finset.le_inf' _ _ fun b hb => ?_)
    · obtain ⟨b, hb⟩ := hQ
      refine (Finset.inf'_le _ hb).trans ?_
      split_ifs with hcos
      · exfalso
        have hle : alphaE (dirs c Q) u ≤ angle u (dir c b) := by
          have hne : (dirs c Q).Nonempty := Finset.image_nonempty.2 ⟨b, hb⟩
          simp only [alphaE, hne, dite_true]
          exact Finset.inf'_le _ (Finset.mem_image_of_mem _ hb)
        rw [aux_ray_angle_dir] at hle
        have := Real.cos_nonpos_of_pi_div_two_le_of_le (h.trans hle)
          (by linarith [angle_le_pi u (b - c), Real.pi_pos])
        linarith
      · exact le_rfl
    · split_ifs
      · exfalso
        rename_i hcos
        have hle : alphaE (dirs c Q) u ≤ angle u (dir c b) := by
          simp only [alphaE, hQ.image (dir c), dite_true]
          exact Finset.inf'_le _ (Finset.mem_image_of_mem _ hb)
        rw [aux_ray_angle_dir] at hle
        have := Real.cos_nonpos_of_pi_div_two_le_of_le (h.trans hle)
          (by linarith [angle_le_pi u (b - c), Real.pi_pos])
        linarith
      · exact le_rfl
  · rfl

/-- `secCap p ≤ √2` always. -/
private lemma aux_ray_secCap_le_sqrt_two (p : ℝ) : secCap p ≤ Real.sqrt 2 := by
  unfold secCap
  split_ifs
  · exact min_le_right _ _
  · exact le_rfl

/-- `w_Q(u) ≥ min(sec φ_Q(u), √2)` (every `L_b ≥ 2` and the nearest
claimant has the smallest `sec`). -/
theorem secCap_le_wallRad (c : E d) (Q : Finset (E d)) (hQ : ∀ b ∈ Q, 2 ≤ dist b c) (u : E d) :
    secCap (alphaE (dirs c Q) u) ≤ wallRad c Q u := by
  unfold wallRad
  split_ifs with hne
  · refine Finset.le_inf' _ _ fun b hb => ?_
    split_ifs with hcos
    · set θ := angle u (b - c) with hθ
      have hle : alphaE (dirs c Q) u ≤ θ := by
        simp only [alphaE, hne.image (dir c), dite_true]
        rw [hθ, ← aux_ray_angle_dir]
        exact Finset.inf'_le _ (Finset.mem_image_of_mem _ hb)
      have hθπ : θ ≤ π := angle_le_pi _ _
      have hθ2 : θ < π / 2 := by
        by_contra hc
        push Not at hc
        have := Real.cos_nonpos_of_pi_div_two_le_of_le hc (by linarith [Real.pi_pos])
        linarith
      have hα0 := alphaE_nonneg (dirs c Q) u
      have hαlt : alphaE (dirs c Q) u < π / 2 := lt_of_le_of_lt hle hθ2
      have hcc : Real.cos θ ≤ Real.cos (alphaE (dirs c Q) u) :=
        Real.cos_le_cos_of_nonneg_of_le_pi hα0 hθπ hle
      have hsec : secCap (alphaE (dirs c Q) u) ≤ 1 / Real.cos θ := by
        simp only [secCap, hαlt, ite_true]
        exact (min_le_left _ _).trans (one_div_le_one_div_of_le hcos hcc)
      refine hsec.trans ?_
      exact div_le_div_of_nonneg_right (by linarith [hQ b hb]) hcos.le
    · exact aux_ray_secCap_le_sqrt_two _
  · exact aux_ray_secCap_le_sqrt_two _

/-- The capped route of `Q ∪ {f}` for a far `f`: the base walls, the cap, and the cosecant of
`min(∠(u, η_f), φ_Q(u))`. -/
theorem routeRad_insert_far {c f : E d} (hf : 2 * Real.sqrt 2 ≤ dist f c) (Q : Finset (E d))
    (u : E d) :
    routeRad c (insert f Q) u = min (min (wallRad c Q u) (Real.sqrt 2))
      (cscCap (min (angle u (dir c f)) (alphaE (dirs c Q) u))) := by
  unfold routeRad
  rw [wallRad_insert_far hf Q u, dirs, Finset.image_insert, alphaE_insert]

/-! ### Kernel monotonicity -/

/-- `√2 · (√2/2) = 1`, the arithmetic of `sin 45° = cos 45° = √2/2`. -/
private lemma aux_ray_sqrt_two_mul_half : Real.sqrt 2 * (Real.sqrt 2 / 2) = 1 := by
  have h := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  linarith

/-- On `[0, π/4]` the capped cosecant is the cap: `cscCap x = √2`. -/
private lemma aux_ray_cscCap_eq_sqrt_two {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ π / 4) :
    cscCap x = Real.sqrt 2 := by
  unfold cscCap
  split_ifs with hs
  · rfl
  · have hs0 : 0 < Real.sin x := lt_of_le_of_ne (Real.sin_nonneg_of_nonneg_of_le_pi h0
      (by linarith [Real.pi_pos])) (Ne.symm hs)
    have hs4 : Real.sin x ≤ Real.sqrt 2 / 2 := by
      rw [← Real.sin_pi_div_four]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos]) h1
    refine min_eq_right ?_
    rw [le_div_iff₀ hs0]
    have := mul_le_mul_of_nonneg_left hs4 (Real.sqrt_nonneg 2)
    linarith [aux_ray_sqrt_two_mul_half]

/-- On `[π/4, π/2]` the capped cosecant is the cosecant: `cscCap x = 1/sin x`. -/
private lemma aux_ray_cscCap_eq_inv_sin {x : ℝ} (h0 : π / 4 ≤ x) (h1 : x ≤ π / 2) :
    cscCap x = 1 / Real.sin x ∧ Real.sqrt 2 / 2 ≤ Real.sin x := by
  have hs4 : Real.sqrt 2 / 2 ≤ Real.sin x := by
    rw [← Real.sin_pi_div_four]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) h1 h0
  have hs0 : 0 < Real.sin x := lt_of_lt_of_le (by positivity) hs4
  refine ⟨?_, hs4⟩
  unfold cscCap
  simp only [hs0.ne', ↓reduceIte]
  refine min_eq_left ?_
  rw [div_le_iff₀ hs0]
  have := mul_le_mul_of_nonneg_left hs4 (Real.sqrt_nonneg 2)
  linarith [aux_ray_sqrt_two_mul_half]

/-- `1 ≤ cscCap` on `[0, π/2]` (the range form used below). -/
private lemma aux_ray_one_le_cscCap {x : ℝ} (hx : x ∈ Icc 0 (π / 2)) : 1 ≤ cscCap x :=
  one_le_cscCap hx.1 (by linarith [hx.2, Real.pi_pos])

theorem cscCap_antitoneOn : AntitoneOn cscCap (Icc 0 (π / 2)) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hx.1 with h0 | h0
  · subst h0
    have : cscCap 0 = Real.sqrt 2 := by simp [cscCap]
    rw [this]
    exact cscCap_le_sqrt_two y
  · have hsx : 0 < Real.sin x :=
      Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [hx.2, Real.pi_pos])
    have hsxy : Real.sin x ≤ Real.sin y :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hy.2 hxy
    have hsy : Real.sin y ≠ 0 := by linarith
    unfold cscCap
    simp only [hsx.ne', hsy, ↓reduceIte]
    exact min_le_min_right _ (one_div_le_one_div_of_le hsx hsxy)

theorem fcap_antitoneOn (d : ℕ) : AntitoneOn (fcap d) (Icc 0 (π / 2)) := by
  intro x hx y hy hxy
  unfold fcap
  have h := cscCap_antitoneOn hx hy hxy
  have h1 := aux_ray_one_le_cscCap hy
  exact sub_le_sub_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) h d)
    (K_pos d).le) 2

/-- `f_cap = K_d 2^{d/2} − 2 > 0` on `[0, π/4]` (`T_d < √2^d`, `T_lt_sqrt_two_pow`). -/
theorem fcap_pos_of_le_pi_div_four (hd : 1 ≤ d) {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ π / 4) :
    0 < fcap d x := by
  unfold fcap
  rw [aux_ray_cscCap_eq_sqrt_two hx0 hx]
  have hT := T_lt_sqrt_two_pow hd
  unfold T at hT
  rw [div_lt_iff₀ (K_pos d)] at hT
  linarith

/-- `f_cap = K_d csc^d x − 2` is strictly decreasing on `[π/4, π/2]`. -/
theorem fcap_strictAntiOn (hd : 1 ≤ d) : StrictAntiOn (fcap d) (Icc (π / 4) (π / 2)) := by
  intro x hx y hy hxy
  unfold fcap
  obtain ⟨hcx, hsx⟩ := aux_ray_cscCap_eq_inv_sin hx.1 hx.2
  obtain ⟨hcy, -⟩ := aux_ray_cscCap_eq_inv_sin hy.1 hy.2
  have hsx0 : 0 < Real.sin x := lt_of_lt_of_le (by positivity) hsx
  have hs : Real.sin x < Real.sin y :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos, hx.1]) hy.2 hxy
  have hlt : 1 / Real.sin y < 1 / Real.sin x := one_div_lt_one_div_of_lt hsx0 hs
  have hy0 : 0 ≤ 1 / Real.sin y := one_div_nonneg.2 (by linarith)
  rw [hcx, hcy]
  exact sub_lt_sub_right (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hlt hy0 (by omega))
    (K_pos d)) 2

/-- `h(p) = min(sec p, csc p)` below `90°`, with both capped at `√2`. -/
theorem hRad_eq_min_secCap_cscCap {p : ℝ} (hp : p < π / 2) :
    hRad p = min (secCap p) (cscCap p) := by
  simp only [hRad, wRad, secCap, hp, ite_true]
  rw [show (2 : ℝ) / 2 / Real.cos p = 1 / Real.cos p by ring]

/-- On `[0, π/4]`, `secCap p = h(p) = sec p ≤ √2`. -/
private lemma aux_ray_sec_regime {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ π / 4) :
    secCap p = 1 / Real.cos p ∧ hRad p = 1 / Real.cos p ∧ 1 / Real.cos p ≤ Real.sqrt 2 := by
  have hp : p < π / 2 := by linarith [Real.pi_pos]
  have hc : 0 < Real.cos p := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hp⟩
  have hc4 : Real.sqrt 2 / 2 ≤ Real.cos p := by
    rw [← Real.cos_pi_div_four]
    exact Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos]) h1
  have hsec : 1 / Real.cos p ≤ Real.sqrt 2 := by
    rw [div_le_iff₀ hc]
    have := mul_le_mul_of_nonneg_left hc4 (Real.sqrt_nonneg 2)
    linarith [aux_ray_sqrt_two_mul_half]
  have hs : secCap p = 1 / Real.cos p := by simp only [secCap, hp, ite_true, min_eq_left hsec]
  refine ⟨hs, ?_, hsec⟩
  rw [hRad_eq_min_secCap_cscCap hp, hs, aux_ray_cscCap_eq_sqrt_two h0 h1, min_eq_left hsec]

/-- On `[π/4, π/2]`, `secCap p = √2` and `h(p) = cscCap p`. -/
private lemma aux_ray_csc_regime {p : ℝ} (h0 : π / 4 ≤ p) (h1 : p ≤ π / 2) :
    secCap p = Real.sqrt 2 ∧ hRad p = cscCap p := by
  rcases h1.lt_or_eq with hp | rfl
  · have hc : 0 < Real.cos p := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hp⟩
    have hc4 : Real.cos p ≤ Real.sqrt 2 / 2 := by
      rw [← Real.cos_pi_div_four]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos]) h0
    have hsec : Real.sqrt 2 ≤ 1 / Real.cos p := by
      rw [le_div_iff₀ hc]
      have := mul_le_mul_of_nonneg_left hc4 (Real.sqrt_nonneg 2)
      linarith [aux_ray_sqrt_two_mul_half]
    have hs : secCap p = Real.sqrt 2 := by simp only [secCap, hp, ite_true, min_eq_right hsec]
    refine ⟨hs, ?_⟩
    rw [hRad_eq_min_secCap_cscCap hp, hs]
    exact min_eq_right (cscCap_le_sqrt_two p)
  · refine ⟨by simp [secCap], ?_⟩
    rw [hRad, wRad_of_half_pi_le le_rfl, (aux_ray_cscCap_eq_inv_sin h0 le_rfl).1,
      Real.sin_pi_div_two, div_one]

/-- `0 ≤ h(p) ≤ min(secCap p, cscCap x)` for `0 ≤ x ≤ p ≤ π/2`. -/
private lemma aux_ray_hRad_le {x p : ℝ} (hx0 : 0 ≤ x) (hxp : x ≤ p) (hp : p ≤ π / 2) :
    0 ≤ hRad p ∧ hRad p ≤ min (secCap p) (cscCap x) := by
  have hxI : x ∈ Icc 0 (π / 2) := ⟨hx0, hxp.trans hp⟩
  have hpI : p ∈ Icc 0 (π / 2) := ⟨hx0.trans hxp, hp⟩
  rcases hp.lt_or_eq with hlt | rfl
  · have hc : 0 < Real.cos p := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hlt⟩
    have hsec0 : 0 ≤ secCap p := by
      simp only [secCap, hlt, ite_true]
      exact le_min (by positivity) (Real.sqrt_nonneg 2)
    rw [hRad_eq_min_secCap_cscCap hlt]
    exact ⟨le_min hsec0 (zero_le_one.trans (aux_ray_one_le_cscCap hpI)),
      min_le_min_left _ (cscCap_antitoneOn hxI hpI hxp)⟩
  · rw [hRad, wRad_of_half_pi_le le_rfl]
    refine ⟨zero_le_one, le_min ?_ (aux_ray_one_le_cscCap hxI)⟩
    simp only [secCap, lt_irrefl, ite_false]
    exact Real.one_lt_sqrt_two.le

/-- `g_cap(x, p) ≥ 0` for `0 ≤ x ≤ p ≤ π/2` (`csc x ≥ csc p`). -/
theorem gcap_nonneg (d : ℕ) {x p : ℝ} (hx0 : 0 ≤ x) (hxp : x ≤ p) (hp : p ≤ π / 2) :
    0 ≤ gcap d x p := by
  obtain ⟨h0, hle⟩ := aux_ray_hRad_le hx0 hxp hp
  unfold gcap
  exact mul_nonneg (K_pos d).le (sub_nonneg.2 (pow_le_pow_left₀ h0 hle d))

/-- On `[π/4, π/2]`, `g_cap(x, p) = K_d (cscCap x^d − cscCap p^d)`. -/
private lemma aux_ray_gcap_csc (d : ℕ) (x : ℝ) {p : ℝ} (h0 : π / 4 ≤ p) (h1 : p ≤ π / 2) :
    gcap d x p = K d * (cscCap x ^ d - cscCap p ^ d) := by
  obtain ⟨hs, hh⟩ := aux_ray_csc_regime h0 h1
  unfold gcap
  rw [hs, hh, min_eq_right (cscCap_le_sqrt_two x)]

/-- `g_cap(x, ·)` is non-decreasing on `[x, π/2]` (`0` for `p ≤ 45°`, then
`K[min(csc x, √2)^d − csc^d p]` with `csc p` falling). -/
theorem gcap_mono_p (d : ℕ) {x p p' : ℝ} (hx0 : 0 ≤ x) (hxp : x ≤ p) (hpp' : p ≤ p')
    (hp' : p' ≤ π / 2) : gcap d x p ≤ gcap d x p' := by
  by_cases h4 : p ≤ π / 4
  · obtain ⟨hs, hh, -⟩ := aux_ray_sec_regime (hx0.trans hxp) h4
    have hzero : gcap d x p = 0 := by
      unfold gcap
      rw [hs, hh, aux_ray_cscCap_eq_sqrt_two hx0 (hxp.trans h4),
        min_eq_left (aux_ray_sec_regime (hx0.trans hxp) h4).2.2, sub_self, mul_zero]
    rw [hzero]
    exact gcap_nonneg d hx0 (hxp.trans hpp') hp'
  · push Not at h4
    have hxI : x ∈ Icc 0 (π / 2) := ⟨hx0, hxp.trans (hpp'.trans hp')⟩
    have hpI : p ∈ Icc 0 (π / 2) := ⟨hx0.trans hxp, hpp'.trans hp'⟩
    have hp'I : p' ∈ Icc 0 (π / 2) := ⟨(hx0.trans hxp).trans hpp', hp'⟩
    have h1 := aux_ray_one_le_cscCap hxI
    rw [aux_ray_gcap_csc d x h4.le (hpp'.trans hp'),
      aux_ray_gcap_csc d x (h4.le.trans hpp') hp']
    have hmono := cscCap_antitoneOn hpI hp'I hpp'
    have hp'1 := aux_ray_one_le_cscCap hp'I
    have := pow_le_pow_left₀ (by linarith) hmono d
    exact mul_le_mul_of_nonneg_left (by linarith) (K_pos d).le

/-- `a ↦ min(a, c)^d − min(a, e)^d` is non-decreasing in `a ≥ 0` when `0 ≤ e ≤ c` (`0`, then
rising, then constant). -/
theorem min_pow_sub_mono (d : ℕ) {a₀ a e c : ℝ} (h0 : 0 ≤ a₀) (haa : a₀ ≤ a) (he : 0 ≤ e)
    (hec : e ≤ c) : min a₀ c ^ d - min a₀ e ^ d ≤ min a c ^ d - min a e ^ d := by
  by_cases h : a₀ ≤ e
  · rw [min_eq_left (h.trans hec), min_eq_left h, sub_self]
    exact sub_nonneg.2 (pow_le_pow_left₀ (le_min (h0.trans haa) he) (min_le_min_left _ hec) d)
  · push Not at h
    rw [min_eq_right h.le, min_eq_right (h.le.trans haa)]
    exact sub_le_sub_right (pow_le_pow_left₀ (le_min h0 (he.trans hec))
      (min_le_min_right _ haa) d) _

/-! ### The ray: the nearest-base angle and the cut -/

/-- `φ_Q(u(x))`, the nearest-base angle along the ray `u(x) = geod η w x`. -/
def rayAngle (c : E d) (Q : Finset (E d)) (η w : E d) (x : ℝ) : ℝ :=
  alphaE (dirs c Q) (geod η w x)

/-- `angle (r • η) η ∈ {0, π/2, π}` for a unit `η`. -/
private lemma aux_ray_angle_smul_self {η : E d} (hη : η ≠ 0) (r : ℝ) :
    angle (r • η) η = 0 ∨ angle (r • η) η = π / 2 ∨ angle (r • η) η = π := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · right; right
    rw [angle_smul_left_of_neg _ _ hr, angle_neg_left, angle_self hη, sub_zero]
  · right; left
    rw [zero_smul, angle_zero_left]
  · left
    rw [angle_smul_left_of_pos _ _ hr, angle_self hη]

/-- REFUTATION of `continuous_rayAngle` as stated (no hypothesis on `η`, `w`): in `E 1`, with
`Q = {e}` about `c = 0` (`e ≠ 0`), `η = ŷ_e` and `w = 0`, the "ray" `geod η 0 x = cos x • η`
passes through `0` at `x = π/2`, and `rayAngle x = ∠(cos x • η, η)` takes only the values
`0, π/2, π` while equal to `0` at `x = 0` and `π` at `x = π` — no continuous function does that
(intermediate value theorem at `π/4`). The statement holds for a genuine ray
(`‖η‖ = ‖w‖ = 1`, `⟪η, w⟫ = 0`): `continuous_rayAngle_of_unit`. -/
lemma aux_ray_continuous_rayAngle_counterexample :
    ¬ (∀ (d : ℕ) (c : E d) (Q : Finset (E d)) (η w : E d),
      Continuous (rayAngle c Q η w)) := by
  intro h
  obtain ⟨e, he⟩ := exists_ne (0 : E 1)
  set η : E 1 := dir 0 e with hηdef
  have hη1 : ‖η‖ = 1 := norm_dir he
  have hη0 : η ≠ 0 := by rintro h0; rw [h0, norm_zero] at hη1; norm_num at hη1
  have hF : ∀ x, rayAngle (0 : E 1) {e} η 0 x = angle (Real.cos x • η) η := by
    intro x
    simp only [rayAngle, dirs, Finset.image_singleton, alphaE_singleton, geod, smul_zero,
      add_zero, hηdef]
  have hc := (h 1 0 {e} η 0).continuousOn (s := Icc 0 π)
  have hiv := intermediate_value_Icc Real.pi_pos.le hc
  have h0 : rayAngle (0 : E 1) {e} η 0 0 = 0 := by
    rw [hF, Real.cos_zero, one_smul, angle_self hη0]
  have hπ : rayAngle (0 : E 1) {e} η 0 π = π := by
    rw [hF, Real.cos_pi, neg_one_smul, angle_neg_left, angle_self hη0, sub_zero]
  rw [h0, hπ] at hiv
  obtain ⟨x, -, hx⟩ := hiv ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    (a := π / 4)
  rw [hF] at hx
  rcases aux_ray_angle_smul_self hη0 (Real.cos x) with h' | h' | h' <;> rw [h'] at hx <;>
    linarith [Real.pi_pos]

/-- Repaired form of `continuous_rayAngle`: along a genuine ray (`‖η‖ = ‖w‖ = 1`,
`⟪η, w⟫ = 0`, so `u(x)` never vanishes) the nearest-base angle is continuous. -/
theorem continuous_rayAngle_of_unit (c : E d) (Q : Finset (E d)) {η w : E d} (hη : ‖η‖ = 1)
    (hw : ‖w‖ = 1) (hηw : ⟪η, w⟫ = 0) : Continuous (rayAngle c Q η w) := by
  have hg : Continuous fun x : ℝ => geod η w x := by
    unfold geod
    fun_prop
  have hang : ∀ e : E d, Continuous fun x : ℝ => angle (geod η w x) e := by
    intro e
    have h : (fun x : ℝ => angle (geod η w x) e) =
        fun x : ℝ => Real.arccos (⟪geod η w x, e⟫ / (1 * ‖e‖)) := by
      funext x
      rw [angle, norm_geod hη hw hηw x]
    rw [h]
    exact Real.continuous_arccos.comp ((hg.inner continuous_const).div_const _)
  unfold rayAngle alphaE
  by_cases h : (dirs c Q).Nonempty
  · simp only [h, dite_true]
    exact Continuous.finset_inf'_apply h (fun e _ => hang e)
  · simp only [h, dite_false]
    exact continuous_const

/-- `φ_Q ∘ u` is continuous for a unit `η` and a unit `w ⊥ η`. The hypotheses on
`η`, `w` are needed: without them the statement is false when the
ray passes through `0` (`aux_ray_continuous_rayAngle_counterexample`, `w = 0`); the proof is
`continuous_rayAngle_of_unit`. -/
theorem continuous_rayAngle (c : E d) (Q : Finset (E d)) {η w : E d} (hη : ‖η‖ = 1)
    (hw : ‖w‖ = 1) (hηw : ⟪η, w⟫ = 0) : Continuous (rayAngle c Q η w) :=
  continuous_rayAngle_of_unit c Q hη hw hηw

/-- (R2) the nearest-base angle is 1-Lipschitz along the ray (`alphaE_le_alphaE_add_angle` and
`∠(u(x), u(y)) = |x − y|`). -/
theorem rayAngle_le_add (c : E d) (Q : Finset (E d)) {η w : E d} (hη : ‖η‖ = 1) (hw : ‖w‖ = 1)
    (hηw : ⟪η, w⟫ = 0) {x y : ℝ} (hx : x ∈ Icc 0 π) (hy : y ∈ Icc 0 π) :
    rayAngle c Q η w x ≤ rayAngle c Q η w y + |x - y| := by
  have hne : ∀ t, geod η w t ≠ 0 := fun t h0 => by
    have := norm_geod hη hw hηw t
    rw [h0, norm_zero] at this
    norm_num at this
  have h := alphaE_le_alphaE_add_angle (dirs c Q) (hne x) (hne y)
  rwa [angle_geod_geod hη hw hηw hx.1 hx.2 hy.1 hy.2] at h

/-- The cut of the ray: `{x ∈ [0, π/2) : u(x) ∈ P_Q}`, i.e. `φ_Q(u(x)) ≥ 90°`. -/
def rayCut (c : E d) (Q : Finset (E d)) (η w : E d) : Set ℝ :=
  {x | x ∈ Ico 0 (π / 2) ∧ π / 2 ≤ rayAngle c Q η w x}

/-- `A_E(u) ≤ 0 ⟺ ⟨u, η⟩ ≤ 0` for every `η ∈ E` (the empty code included). -/
private lemma aux_ray_maxCos_nonpos_iff (D : Finset (E d)) (u : E d) :
    maxCos D u ≤ 0 ↔ ∀ e ∈ D, ⟪u, e⟫ ≤ 0 := by
  unfold maxCos
  split_ifs with hne
  · exact Finset.sup'_le_iff _ _
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    simp

/-- The cut in terms of `A_Q`: `{x ∈ [0, π/2) : A_Q(u(x)) ≤ 0}` (no hypothesis on `η`, `w`). -/
private lemma aux_ray_rayCut_eq (c : E d) (Q : Finset (E d)) (η w : E d) :
    rayCut c Q η w = Ico 0 (π / 2) ∩ {x | maxCos (dirs c Q) (geod η w x) ≤ 0} := by
  ext x
  simp only [rayCut, rayAngle, half_pi_le_alphaE_iff, mem_inter_iff, mem_ofPred_eq]

private lemma aux_ray_continuous_maxCos_geod (D : Finset (E d)) (η w : E d) :
    Continuous fun x : ℝ => maxCos D (geod η w x) := by
  have hg : Continuous fun x : ℝ => geod η w x := by
    unfold geod
    fun_prop
  unfold maxCos
  by_cases h : D.Nonempty
  · simp only [h, dite_true]
    exact Continuous.finset_sup'_apply h (fun e _ => hg.inner continuous_const)
  · simp only [h, dite_false]
    exact continuous_const

theorem measurableSet_rayCut (c : E d) (Q : Finset (E d)) (η w : E d) :
    MeasurableSet (rayCut c Q η w) := by
  rw [aux_ray_rayCut_eq]
  exact measurableSet_Ico.inter (measurableSet_le
    (aux_ray_continuous_maxCos_geod _ η w).measurable measurable_const)

/-- `⟨u(x), v⟩ = cos x ⟨η, v⟩ + sin x ⟨w, v⟩`. -/
private lemma aux_ray_inner_geod (η w v : E d) (x : ℝ) :
    ⟪geod η w x, v⟫ = Real.cos x * ⟪η, v⟫ + Real.sin x * ⟪w, v⟫ := by
  simp only [geod, inner_add_left, real_inner_smul_left]

set_option linter.unusedVariables false in
/-- (R1) the cut is an interval: `P_Q` is a convex cone and, for `0 ≤ x₁ ≤ x ≤ x₂ < π/2`,
`sin(x₂ − x₁) u(x) = sin(x₂ − x) u(x₁) + sin(x − x₁) u(x₂)` with non-negative coefficients.
The identity holds for any `η`, `w`, so the hypotheses `hη hw hηw` are not used (they are kept:
the statement is a contract with `Peel.lean`). -/
theorem rayCut_ordConnected (c : E d) (Q : Finset (E d)) {η w : E d} (hη : ‖η‖ = 1) (hw : ‖w‖ = 1)
    (hηw : ⟪η, w⟫ = 0) : (rayCut c Q η w).OrdConnected := by
  rw [aux_ray_rayCut_eq]
  refine ⟨fun x₁ h₁ x₂ h₂ x hx => ⟨⟨h₁.1.1.trans hx.1, lt_of_le_of_lt hx.2 h₂.1.2⟩, ?_⟩⟩
  have h₁' := (aux_ray_maxCos_nonpos_iff _ _).1 h₁.2
  have h₂' := (aux_ray_maxCos_nonpos_iff _ _).1 h₂.2
  show maxCos (dirs c Q) (geod η w x) ≤ 0
  rw [aux_ray_maxCos_nonpos_iff]
  intro v hv
  have g₁ := h₁' v hv
  have g₂ := h₂' v hv
  rcases eq_or_lt_of_le (hx.1.trans hx.2) with heq | hlt
  · have : x = x₁ := le_antisymm (heq ▸ hx.2) hx.1
    rw [this]; exact g₁
  · rw [aux_ray_inner_geod] at g₁ g₂ ⊢
    have hπ := Real.pi_pos
    have hs : 0 < Real.sin (x₂ - x₁) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [h₂.1.2, h₁.1.1])
    have hs1 : 0 ≤ Real.sin (x₂ - x) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hx.2]) (by linarith [h₂.1.2, h₁.1.1, hx.1])
    have hs2 : 0 ≤ Real.sin (x - x₁) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hx.1]) (by linarith [h₂.1.2, h₁.1.1, hx.2])
    have key : Real.sin (x₂ - x₁) * (Real.cos x * ⟪η, v⟫ + Real.sin x * ⟪w, v⟫) =
        Real.sin (x₂ - x) * (Real.cos x₁ * ⟪η, v⟫ + Real.sin x₁ * ⟪w, v⟫) +
          Real.sin (x - x₁) * (Real.cos x₂ * ⟪η, v⟫ + Real.sin x₂ * ⟪w, v⟫) := by
      simp only [Real.sin_sub]
      ring
    have hR : Real.sin (x₂ - x₁) * (Real.cos x * ⟪η, v⟫ + Real.sin x * ⟪w, v⟫) ≤ 0 := by
      rw [key]
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hs1 g₁)
        (mul_nonpos_of_nonneg_of_nonpos hs2 g₂)
    by_contra hc
    push Not at hc
    linarith [mul_pos hs hc]

/-- The infimum of a nonempty cut lies in the cut (`φ_Q ∘ u` is continuous, the cut is bounded
below by `0` and its points are `< π/2`). -/
theorem csInf_mem_rayCut (c : E d) (Q : Finset (E d)) (η w : E d)
    (hne : (rayCut c Q η w).Nonempty) : sInf (rayCut c Q η w) ∈ rayCut c Q η w := by
  rw [aux_ray_rayCut_eq] at hne ⊢
  set S := Ico 0 (π / 2) ∩ {x | maxCos (dirs c Q) (geod η w x) ≤ 0} with hS
  have hbdd : BddBelow S := ⟨0, fun x hx => hx.1.1⟩
  have hcl : closure S ⊆ Icc 0 (π / 2) ∩ {x | maxCos (dirs c Q) (geod η w x) ≤ 0} :=
    closure_minimal (inter_subset_inter_left _ Ico_subset_Icc_self)
      (isClosed_Icc.inter (isClosed_le (aux_ray_continuous_maxCos_geod _ η w)
        continuous_const))
  have hmem := hcl (csInf_mem_closure hne hbdd)
  obtain ⟨s, hs⟩ := hne
  exact ⟨⟨hmem.1.1, lt_of_le_of_lt (csInf_le hbdd hs) hs.1.2⟩, hmem.2⟩

/-! ### The gain along a ray from the far direction `η_f = dir c f` -/

/-- The difference of the two integrands along the ray from `η_f`:
`Δ(x) = capIntegrand(Q ∪ {f})(u(x)) − capIntegrand(Q)(u(x))`. -/
def rayDelta (d : ℕ) (c : E d) (Q : Finset (E d)) {f : E d} (hfc : f ≠ c)
    (w : sphere (0 : (ℝ ∙ dir c f)ᗮ) 1) (x : ℝ) : ℝ :=
  capIntegrand d c (insert f Q) (geodPolar (dir c f) (norm_dir hfc) (w, x)) -
    capIntegrand d c Q (geodPolar (dir c f) (norm_dir hfc) (w, x))

/-- The unit, orthogonal frame of the ray from `η_f`: `‖η_f‖ = ‖w‖ = 1`, `⟪η_f, w⟫ = 0`. -/
private lemma aux_ray_frame {c f : E d} (hfc : f ≠ c) (w : sphere (0 : (ℝ ∙ dir c f)ᗮ) 1) :
    ‖dir c f‖ = 1 ∧ ‖(w : E d)‖ = 1 ∧ ⟪dir c f, (w : E d)⟫ = 0 :=
  ⟨norm_dir hfc, by rw [Submodule.norm_coe]; exact norm_eq_of_mem_sphere w,
    inner_orthogonal_singleton (w : (ℝ ∙ dir c f)ᗮ)⟩

/-- `Δ(x)` unfolded: the served set of `Q ∪ {f}` is `{cos x > 0} ∪ {A_Q > 0}` and its route is
`routeRad_insert_far`. -/
private lemma aux_ray_rayDelta_eq (c : E d) (Q : Finset (E d)) {f : E d}
    (hf : 2 * Real.sqrt 2 ≤ dist f c) (hfc : f ≠ c) (w : sphere (0 : (ℝ ∙ dir c f)ᗮ) 1)
    (x : ℝ) :
    rayDelta d c Q hfc w x =
      (if 0 < Real.cos x ∨ 0 < maxCos (dirs c Q) (geod (dir c f) (w : E d) x) then
        K d * min (min (wallRad c Q (geod (dir c f) (w : E d) x)) (Real.sqrt 2))
          (cscCap (min (angle (geod (dir c f) (w : E d) x) (dir c f))
            (alphaE (dirs c Q) (geod (dir c f) (w : E d) x)))) ^ d - 2 else 0) -
      (if 0 < maxCos (dirs c Q) (geod (dir c f) (w : E d) x) then
        K d * routeRad c Q (geod (dir c f) (w : E d) x) ^ d - 2 else 0) := by
  obtain ⟨hη, -, hηw⟩ := aux_ray_frame hfc w
  unfold rayDelta capIntegrand
  rw [coe_geodPolar, show dirs c (insert f Q) = insert (dir c f) (dirs c Q) from
    Finset.image_insert _ _ _]
  simp only [maxCos_insert_pos_iff, inner_geod_left hη hηw, routeRad_insert_far hf]

/-- Off the polar cone of `Q` the base serves `u`: `φ_Q(u) < 90° ⟹ A_Q(u) > 0`. -/
private lemma aux_ray_maxCos_pos {D : Finset (E d)} {u : E d} (h : alphaE D u < π / 2) :
    0 < maxCos D u :=
  lt_of_not_ge fun h' => absurd ((half_pi_le_alphaE_iff D u).2 h') (not_le.2 h)

/-- Beyond `90°` from `η_f` nothing changes: the far wall is inert, `η_f` is never the nearest
claimant of a served direction, and the served sets agree. -/
theorem rayDelta_eq_zero_of_half_pi_le (c : E d) (Q : Finset (E d)) {f : E d}
    (hf : 2 * Real.sqrt 2 ≤ dist f c) (hfc : f ≠ c) (w : sphere (0 : (ℝ ∙ dir c f)ᗮ) 1) {x : ℝ}
    (hx : π / 2 ≤ x) (hxπ : x ≤ π) : rayDelta d c Q hfc w x = 0 := by
  obtain ⟨hη, hw, hηw⟩ := aux_ray_frame hfc w
  have hcos : ¬ 0 < Real.cos x :=
    not_lt.2 (Real.cos_nonpos_of_pi_div_two_le_of_le hx (by linarith [Real.pi_pos]))
  have hang := angle_geod_left hη hw hηw (by linarith [Real.pi_pos]) hxπ
  rw [aux_ray_rayDelta_eq c Q hf hfc w x]
  simp only [hcos, false_or]
  split_ifs with hs
  · have hα : alphaE (dirs c Q) (geod (dir c f) (w : E d) x) < π / 2 :=
      lt_of_not_ge fun h => absurd ((half_pi_le_alphaE_iff _ _).1 h) (not_le.2 hs)
    rw [hang, min_eq_right (by linarith : alphaE (dirs c Q) (geod (dir c f) (w : E d) x) ≤ x)]
    unfold routeRad
    ring
  · ring

/-- On the cut the base serves nothing and the new kernel is `min(csc x, √2)`: `Δ = f_cap(x)`
(the polar-cone cut). -/
theorem rayDelta_eq_fcap_of_mem_rayCut (c : E d) (Q : Finset (E d)) {f : E d}
    (hf : 2 * Real.sqrt 2 ≤ dist f c) (hfc : f ≠ c) (w : sphere (0 : (ℝ ∙ dir c f)ᗮ) 1) {x : ℝ}
    (hx : x ∈ rayCut c Q (dir c f) (w : E d)) : rayDelta d c Q hfc w x = fcap d x := by
  obtain ⟨hη, hw, hηw⟩ := aux_ray_frame hfc w
  obtain ⟨hxI, hα⟩ := hx
  change π / 2 ≤ alphaE (dirs c Q) (geod (dir c f) (w : E d) x) at hα
  have hm : ¬ 0 < maxCos (dirs c Q) (geod (dir c f) (w : E d) x) :=
    not_lt.2 ((half_pi_le_alphaE_iff _ _).1 hα)
  have hcos : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hxI.1], hxI.2⟩
  have hang := angle_geod_left hη hw hηw hxI.1 (by linarith [Real.pi_pos, hxI.2])
  rw [aux_ray_rayDelta_eq c Q hf hfc w x]
  simp only [hcos, true_or, hm, ↓reduceIte]
  rw [hang, min_eq_left (hxI.2.le.trans hα), wallRad_eq_sqrt_two_of_half_pi_le c Q hα, min_self,
    min_eq_right (cscCap_le_sqrt_two x), sub_zero]
  rfl

set_option linter.unusedVariables false in
/-- Below `90°` and off the cut the gain is never negative (`csc` of a smaller angle is larger).
The hypothesis `hφ` is needed: without it the
statement is false on the cut, where `Δ = f_cap(x)` (`rayDelta_eq_fcap_of_mem_rayCut`)
and `f_cap(x) → K_d − 2 < 0` as `x → 90°`. Off the cut (`φ_Q(u(x)) < 90°`) both lists serve
`u(x)` and only the cosecant term moves. `hx` is not used (kept for the consumer's contract). -/
theorem rayDelta_nonneg (c : E d) (Q : Finset (E d)) {f : E d} (hf : 2 * Real.sqrt 2 ≤ dist f c)
    (hfc : f ≠ c) (w : sphere (0 : (ℝ ∙ dir c f)ᗮ) 1) {x : ℝ} (hx : x ∈ Ico 0 (π / 2))
    (hφ : rayAngle c Q (dir c f) (w : E d) x < π / 2) :
    0 ≤ rayDelta d c Q hfc w x := by
  change alphaE (dirs c Q) (geod (dir c f) (w : E d) x) < π / 2 at hφ
  have hm := aux_ray_maxCos_pos hφ
  rw [aux_ray_rayDelta_eq c Q hf hfc w x]
  simp only [hm, or_true, ↓reduceIte]
  set u := geod (dir c f) (w : E d) x
  set α := alphaE (dirs c Q) u
  have hα0 : 0 ≤ α := alphaE_nonneg _ _
  have hcsc : cscCap α ≤ cscCap (min (angle u (dir c f)) α) :=
    cscCap_antitoneOn ⟨le_min (angle_nonneg _ _) hα0, (min_le_right _ _).trans hφ.le⟩
      ⟨hα0, hφ.le⟩ (min_le_right _ _)
  have h0 : 0 ≤ routeRad c Q u := routeRad_nonneg c Q u
  unfold routeRad at h0 ⊢
  have hp := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 (min_le_min_left _ hcsc) d)
    (K_pos d).le
  linarith

/-- Off the cut, where `η_f` is the nearest claimant (`x < φ_Q(u(x))`), the gain is at least
`g_cap(x, φ_Q(u(x)))` (the true gain is non-decreasing in `w_B ≥
sec φ_B`). -/
theorem gcap_le_rayDelta (c : E d) (Q : Finset (E d)) (hQ : ∀ b ∈ Q, 2 ≤ dist b c) {f : E d}
    (hf : 2 * Real.sqrt 2 ≤ dist f c) (hfc : f ≠ c) (w : sphere (0 : (ℝ ∙ dir c f)ᗮ) 1) {x : ℝ}
    (hx : x ∈ Ico 0 (π / 2)) (hxφ : x < rayAngle c Q (dir c f) (w : E d) x)
    (hφ : rayAngle c Q (dir c f) (w : E d) x < π / 2) :
    gcap d x (rayAngle c Q (dir c f) (w : E d) x) ≤ rayDelta d c Q hfc w x := by
  obtain ⟨hη, hw, hηw⟩ := aux_ray_frame hfc w
  have hang := angle_geod_left hη hw hηw hx.1 (by linarith [Real.pi_pos, hx.2])
  change x < alphaE (dirs c Q) (geod (dir c f) (w : E d) x) at hxφ
  change alphaE (dirs c Q) (geod (dir c f) (w : E d) x) < π / 2 at hφ
  change gcap d x (alphaE (dirs c Q) (geod (dir c f) (w : E d) x)) ≤ _
  have hm := aux_ray_maxCos_pos hφ
  rw [aux_ray_rayDelta_eq c Q hf hfc w x]
  simp only [hm, or_true, ↓reduceIte]
  rw [hang, min_eq_left hxφ.le]
  set u := geod (dir c f) (w : E d) x
  set φ := alphaE (dirs c Q) u
  have hφ0 : 0 ≤ φ := alphaE_nonneg _ _
  have hcos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφ⟩
  have hsec0 : 0 ≤ secCap φ := by
    simp only [secCap, hφ, ite_true]
    exact le_min (by positivity) (Real.sqrt_nonneg 2)
  have hsa : secCap φ ≤ min (wallRad c Q u) (Real.sqrt 2) :=
    le_min (secCap_le_wallRad c Q hQ u) (aux_ray_secCap_le_sqrt_two _)
  have he : 0 ≤ cscCap φ := zero_le_one.trans (aux_ray_one_le_cscCap ⟨hφ0, hφ.le⟩)
  have hec : cscCap φ ≤ cscCap x :=
    cscCap_antitoneOn ⟨hx.1, hx.2.le⟩ ⟨hφ0, hφ.le⟩ hxφ.le
  have key := mul_le_mul_of_nonneg_left (min_pow_sub_mono d hsec0 hsa he hec) (K_pos d).le
  unfold gcap routeRad
  rw [hRad_eq_min_secCap_cscCap hφ]
  linarith

theorem measurable_rayDelta (c : E d) (Q : Finset (E d)) {f : E d} (hfc : f ≠ c)
    (w : sphere (0 : (ℝ ∙ dir c f)ᗮ) 1) : Measurable (rayDelta d c Q hfc w) := by
  have hg : Measurable fun x : ℝ => geodPolar (dir c f) (norm_dir hfc) (w, x) :=
    (measurable_geodPolar _).comp (measurable_const.prodMk measurable_id)
  exact ((measurable_capIntegrand c _).comp hg).sub ((measurable_capIntegrand c Q).comp hg)

theorem abs_rayDelta_le (c : E d) (Q : Finset (E d)) {f : E d} (hfc : f ≠ c)
    (w : sphere (0 : (ℝ ∙ dir c f)ᗮ) 1) (x : ℝ) :
    |rayDelta d c Q hfc w x| ≤ 2 * (K d * Real.sqrt 2 ^ d + 2) := by
  unfold rayDelta
  have h1 := abs_capIntegrand_le c (insert f Q) (geodPolar (dir c f) (norm_dir hfc) (w, x))
  have h2 := abs_capIntegrand_le c Q (geodPolar (dir c f) (norm_dir hfc) (w, x))
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

end Ray

end Sausage
