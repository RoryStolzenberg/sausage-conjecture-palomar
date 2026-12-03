module

public import SausageLean.NearFar

@[expose] public section

/-!
# The near part is non-negative for `d ≥ 8`

`I_b ≥ 0` for every facet claimant `b` of every cell of a packing, `d ≥ 8`. Three cases on the
wall distance `ℓ = ℓ_b` and the foot `f_b`:

* (a) `ℓ ≥ τ_d`: the integrand `1 − T_d (ℓ² + |p|²)^{−d/2} ≥ 1 − T_d ℓ^{−d} ≥ 0` pointwise.
* (b) `ℓ < τ_d` and `f_b ∉ H_i`: some wall `b′` is violated at `f_b`; for `p` in the near base the
  segment `[f_b, f_b + p] ⊂ W_b` crosses `W_{b′}` at `z = f_b + s p`, a point on two walls, so
  `|z − c| ≥ 2/√3` (R2: three centres pairwise `≥ 2` apart at equal distance `r` from `z` force
  `3 · 4 ≤ 9 r²`) and `|p| ≥ |s p| ≥ ρ₂(ℓ) := √(4/3 − ℓ²)`; then `ℓ² + |p|² ≥ 4/3 ≥ τ_d²` and
  the integrand is `≥ 0` pointwise.
* (c) `ℓ < τ_d` and `f_b ∈ H_i`: the facet contains the foot-disc of radius `ρ₂(ℓ)` (a relative
  boundary point of the facet lies on a second wall, hence at distance `≥ ρ₂` from the foot), the
  integrand is `≥ 0` outside that disc (as in (b)), and on the disc polar coordinates in
  `ŷ_b^⊥ ≅ ℝ^{d−1}` give `|S^{d−2}| · N_d(ρ₂(ℓ); ℓ)` with
  `N_d(R; ℓ) = ∫_0^R (1 − T_d (ℓ² + t²)^{−d/2}) t^{d−2} dt ≥ 0` by **(DISC-d)**: the hand bound (HB)
  `∫_0^R t^{d−2}(ℓ² + t²)^{−d/2} dt ≤ R^{d−1}/((d−1) ℓ² (ℓ² + R²)^{(d−2)/2})` (by the
  antiderivative `t^{d−1}(ℓ² + t²)^{−(d−1)/2}`) and `(4/3)^{(d−2)/2} ≥ T_d`
  (`T_le_four_thirds_pow`).
-/

open MeasureTheory Metric Set InnerProductGeometry
open scoped RealInnerProductSpace Real ENNReal

noncomputable section

namespace Sausage

section NearPart

variable {d : ℕ}

/-! ### Walls, bisectors, and the two-wall circumradius (R2) -/

/-! #### Private helpers (re-proved from `NearFar.lean`'s private section) -/

private lemma aux_np_mem_C {C : Finset (E d)} {c b : E d} (hb : b ∈ claimants C c) :
    b ∈ C ∧ b ≠ c := by
  classical
  exact ⟨(Finset.mem_filter.1 hb).1, (Finset.mem_filter.1 hb).2.2.1⟩

/-- `b − c = (2 ℓ_b) ŷ_b`. -/
private lemma aux_np_sub_eq {c b : E d} (hbc : b ≠ c) :
    b - c = (2 * wallDist c b) • dir c b := by
  rw [wallDist, dist_eq_norm, dir, smul_smul,
    show 2 * (‖b - c‖ / 2) * ‖b - c‖⁻¹ = 1 by
      field_simp [norm_ne_zero_iff.2 (sub_ne_zero.2 hbc)],
    one_smul]

private lemma aux_np_wallDist_pos {c b : E d} (hbc : b ≠ c) : 0 < wallDist c b := by
  unfold wallDist; exact div_pos (dist_pos.2 hbc) two_pos

/-- `‖x − b‖² = ‖x − c‖² − 4 ℓ_b ⟨x − c, ŷ_b⟩ + 4 ℓ_b²`. -/
private lemma aux_np_key {c b : E d} (hbc : b ≠ c) (x : E d) :
    ‖x - b‖ ^ 2 = ‖x - c‖ ^ 2 - 4 * wallDist c b * ⟪x - c, dir c b⟫ + 4 * wallDist c b ^ 2 := by
  rw [show x - b = (x - c) - (b - c) by abel, norm_sub_sq_real, aux_np_sub_eq hbc,
    real_inner_smul_right, norm_smul, norm_dir hbc, Real.norm_eq_abs,
    abs_of_pos (by linarith [aux_np_wallDist_pos hbc])]
  ring

/-- The equality version: `dist x c = dist x b ↔ ⟨x − c, ŷ_b⟩ = ℓ_b`. -/
private lemma aux_np_dist_eq_iff {c b : E d} (hbc : b ≠ c) (x : E d) :
    dist x c = dist x b ↔ ⟪x - c, dir c b⟫ = wallDist c b := by
  have hℓ := aux_np_wallDist_pos hbc
  have key := aux_np_key hbc x
  rw [dist_eq_norm, dist_eq_norm]
  constructor
  · intro h
    rw [← h] at key
    have : 4 * wallDist c b * (⟪x - c, dir c b⟫ - wallDist c b) = 0 := by linarith
    rcases mul_eq_zero.1 this with h1 | h1
    · linarith
    · linarith
  · intro h
    rw [h] at key
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    linarith

private lemma aux_np_inner_orth {η : E d} (p : (ℝ ∙ η)ᗮ) : ⟪(p : E d), η⟫ = 0 := by
  rw [real_inner_comm]; exact inner_orthogonal_singleton p

/-- `‖ℓ η + p‖² = ℓ² + ‖p‖²` for a unit `η` and `p ⊥ η`. -/
private lemma aux_np_norm_sq {η : E d} (hη : ‖η‖ = 1) (ℓ : ℝ) (p : (ℝ ∙ η)ᗮ) :
    ‖ℓ • η + (p : E d)‖ ^ 2 = ℓ ^ 2 + ‖p‖ ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_left, inner_orthogonal_singleton p, norm_smul, hη,
    Real.norm_eq_abs, Submodule.norm_coe]
  simp [sq_abs]

/-- `⟨ℓ η + p, η⟩ = ℓ` for a unit `η` and `p ⊥ η`. -/
private lemma aux_np_inner_foot {η : E d} (hη : ‖η‖ = 1) {ℓ : ℝ} (p : (ℝ ∙ η)ᗮ) :
    ⟪ℓ • η + (p : E d), η⟫ = ℓ := by
  rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hη, aux_np_inner_orth]
  ring

private lemma aux_np_foot_sub (c b x : E d) :
    wallFoot c b + x - c = wallDist c b • dir c b + x := by
  simp only [wallFoot]; abel

/-- The wall of `b` in foot coordinates: `f_b + p ∈ bisector(c, b) ⟺ ⟨p, ŷ_b⟩ = 0` — so every
`p ∈ ŷ_b^⊥` has `f_b + p` on the wall. -/
theorem wallFoot_add_mem_bisector (c : E d) {b : E d} (hbc : b ≠ c) (p : (ℝ ∙ dir c b)ᗮ) :
    wallFoot c b + (p : E d) ∈ bisector c b := by
  show dist _ c = dist _ b
  rw [aux_np_dist_eq_iff hbc, aux_np_foot_sub, aux_np_inner_foot (norm_dir hbc)]

/-- The half-space constraint of `b′` at a point, in inner-product form:
`dist x c ≤ dist x b′ ⟺ ⟨x − c, ŷ_{b′}⟩ ≤ ℓ_{b′}`. -/
theorem dist_le_iff_inner_le (c : E d) {b' : E d} (hb'c : b' ≠ c) (x : E d) :
    dist x c ≤ dist x b' ↔ ⟪x - c, dir c b'⟫ ≤ wallDist c b' := by
  have hℓ := aux_np_wallDist_pos hb'c
  have key := aux_np_key hb'c x
  rw [dist_eq_norm, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), key]
  constructor <;> intro h <;> nlinarith

/-- **(R2)**: a point equidistant from three centres of a packing has distance
`≥ 2/√3` to them (`Σ_{i<j} |x_i − x_j|² = 3 Σ_i |x_i − z|² − |Σ_i (x_i − z)|² ≤ 9 r²`). -/
theorem two_div_sqrt_three_le_of_two_walls {C : Finset (E d)} (hC : IsPacking C) {c b b' : E d}
    (hc : c ∈ C) (hb : b ∈ C) (hb' : b' ∈ C) (hbc : b ≠ c) (hb'c : b' ≠ c) (hbb' : b ≠ b')
    {z : E d} (hz : dist z c = dist z b) (hz' : dist z c = dist z b') :
    2 / Real.sqrt 3 ≤ dist z c := by
  have h1 := hC b hb c hc hbc
  have h2 := hC b' hb' c hc hb'c
  have h3 := hC b hb b' hb' hbb'
  set u := c - z
  set v := b - z
  set w := b' - z
  have hu : dist z c = ‖u‖ := by rw [dist_comm, dist_eq_norm]
  have hv : dist z b = ‖v‖ := by rw [dist_comm, dist_eq_norm]
  have hw : dist z b' = ‖w‖ := by rw [dist_comm, dist_eq_norm]
  have e1 : dist b c = ‖v - u‖ := by rw [dist_eq_norm]; congr 1; simp [u, v]
  have e2 : dist b' c = ‖w - u‖ := by rw [dist_eq_norm]; congr 1; simp [u, w]
  have e3 : dist b b' = ‖v - w‖ := by rw [dist_eq_norm]; congr 1; simp [v, w]
  rw [e1] at h1; rw [e2] at h2; rw [e3] at h3
  have s1 : 4 ≤ ‖v - u‖ ^ 2 := by nlinarith [norm_nonneg (v - u)]
  have s2 : 4 ≤ ‖w - u‖ ^ 2 := by nlinarith [norm_nonneg (w - u)]
  have s3 : 4 ≤ ‖v - w‖ ^ 2 := by nlinarith [norm_nonneg (v - w)]
  rw [norm_sub_sq_real] at s1 s2 s3
  have s4 : 0 ≤ ‖u + v + w‖ ^ 2 := sq_nonneg _
  rw [norm_add_sq_real, norm_add_sq_real, inner_add_left] at s4
  set r := dist z c with hr
  have hvr : ‖v‖ = r := by rw [← hv, ← hz]
  have hwr : ‖w‖ = r := by rw [← hw, ← hz']
  have hur : ‖u‖ = r := hu.symm
  rw [hvr, hwr, hur] at *
  rw [real_inner_comm u w, real_inner_comm u v, real_inner_comm w v] at *
  have hr0 : 0 ≤ r := dist_nonneg
  have hr2 : 4 / 3 ≤ r ^ 2 := by nlinarith
  have h43 : 2 / Real.sqrt 3 = Real.sqrt (4 / 3) := by
    rw [show (4 : ℝ) / 3 = 2 ^ 2 / 3 by norm_num, Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 3),
      Real.sqrt_sq (by norm_num)]
  rw [h43, ← Real.sqrt_sq hr0]
  exact Real.sqrt_le_sqrt hr2

/-! ### The constants -/

/-- `ρ₂(ℓ) = √(4/3 − ℓ²)`. -/
def rho2 (ℓ : ℝ) : ℝ := Real.sqrt (4 / 3 - ℓ ^ 2)

/-- `τ_d² ≤ 4/3` for `d ≥ 8` (from `T_d ≤ (4/3)^{(d−2)/2} ≤ (4/3)^{d/2}`). -/
theorem tau_sq_le_four_thirds (hd : 8 ≤ d) : tau d ^ 2 ≤ 4 / 3 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hT := T_le_four_thirds_pow hd
  have hT0 := (T_pos d).le
  have hle : ((4 : ℝ) / 3) ^ (((d : ℝ) - 2) / 2) ≤ (4 / 3) ^ ((d : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h2 : tau d ^ 2 = T d ^ ((2 : ℝ) / d) := by
    rw [tau, ← Real.rpow_natCast, ← Real.rpow_mul hT0]; congr 1; push_cast; ring
  rw [h2]
  calc T d ^ ((2 : ℝ) / d) ≤ (((4 : ℝ) / 3) ^ ((d : ℝ) / 2)) ^ ((2 : ℝ) / d) :=
        Real.rpow_le_rpow hT0 (hT.trans hle) (by positivity)
    _ = 4 / 3 := by
        rw [← Real.rpow_mul (by norm_num), show (d : ℝ) / 2 * (2 / d) = 1 by field_simp,
          Real.rpow_one]

/-- `ρ₂(ℓ) ≤ 1/√3 < 1` for `ℓ ≥ 1`. -/
theorem rho2_lt_one {ℓ : ℝ} (hℓ : 1 ≤ ℓ) : rho2 ℓ < 1 := by
  unfold rho2
  rw [Real.sqrt_lt' one_pos]; nlinarith

/-- `w^{−d/2} = ((√w)^d)⁻¹` for `w ≥ 0`. -/
private lemma aux_np_rpow_neg_d_half {w : ℝ} (hw : 0 ≤ w) :
    w ^ (-(d : ℝ) / 2) = (Real.sqrt w ^ d)⁻¹ := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hw, ← Real.rpow_neg hw]
  congr 1; ring

/-- The near integrand `1 − T_d (ℓ² + s²)^{−d/2}` is `≥ 0` once `ℓ² + s² ≥ τ_d²` (`d ≥ 1`). -/
theorem near_integrand_nonneg (hd : 1 ≤ d) {ℓ s : ℝ} (h : tau d ^ 2 ≤ ℓ ^ 2 + s ^ 2) :
    0 ≤ 1 - T d * (ℓ ^ 2 + s ^ 2) ^ (-(d : ℝ) / 2) := by
  have hτ := tau_pos d
  have hw : 0 ≤ ℓ ^ 2 + s ^ 2 := by positivity
  rw [aux_np_rpow_neg_d_half hw]
  have hs : tau d ≤ Real.sqrt (ℓ ^ 2 + s ^ 2) := Real.le_sqrt_of_sq_le h
  have hp := pow_le_pow_left₀ hτ.le hs d
  rw [tau_pow hd] at hp
  have hT := T_pos d
  have : T d * (Real.sqrt (ℓ ^ 2 + s ^ 2) ^ d)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by linarith)]; exact hp
  linarith

/-! ### The three cases -/

/-- (a) `ℓ ≥ τ_d`: the integrand is non-negative on the whole base. -/
theorem nearIntegral_nonneg_of_tau_le (hd : 1 ≤ d) (C : Finset (E d)) (c b : E d)
    (hτ : tau d ≤ wallDist c b) : 0 ≤ nearIntegral d C c b := by
  rw [nearIntegral_eq]
  have hτ2 : tau d ^ 2 ≤ wallDist c b ^ 2 := pow_le_pow_left₀ (tau_pos d).le hτ 2
  refine setIntegral_nonneg (measurableSet_nearBase C c b) fun p _ => ?_
  exact near_integrand_nonneg (ℓ := wallDist c b) hd (by nlinarith [sq_nonneg ‖p‖])

/-- `H_i` in wall form over the claimants. -/
private lemma aux_np_mem_H_iff {C : Finset (E d)} {c : E d} (hc : c ∈ C) (x : E d) :
    x ∈ voronoiCell C c ↔ ∀ b ∈ claimants C c, ⟪x - c, dir c b⟫ ≤ wallDist c b := by
  rw [voronoiCell_eq_claimants C hc]
  exact forall₂_congr fun b hb => dist_le_iff_inner_le c (aux_np_mem_C hb).2 x

private lemma aux_np_foot_sub_c (c b : E d) : wallFoot c b - c = wallDist c b • dir c b := by
  simp only [wallFoot]; abel

/-- A point `f_b + p` of the wall of `b` that also lies on the wall of a second claimant `b′`
has `ℓ_b² + ‖p‖² ≥ 4/3` (R2). -/
private lemma aux_np_two_walls {C : Finset (E d)} (hC : IsPacking C) {c : E d} (hc : c ∈ C)
    {b b' : E d} (hb : b ∈ claimants C c) (hb' : b' ∈ claimants C c) (hbb' : b ≠ b')
    (p : (ℝ ∙ dir c b)ᗮ) (hz : ⟪wallFoot c b + (p : E d) - c, dir c b'⟫ = wallDist c b') :
    4 / 3 ≤ wallDist c b ^ 2 + ‖p‖ ^ 2 := by
  obtain ⟨hbC, hbc⟩ := aux_np_mem_C hb
  obtain ⟨hb'C, hb'c⟩ := aux_np_mem_C hb'
  have h1 : dist (wallFoot c b + (p : E d)) c = dist (wallFoot c b + (p : E d)) b :=
    wallFoot_add_mem_bisector c hbc p
  have h2 := (aux_np_dist_eq_iff hb'c _).2 hz
  have hr := two_div_sqrt_three_le_of_two_walls hC hc hbC hb'C hbc hb'c hbb' h1 h2
  have hsq : ‖wallFoot c b + (p : E d) - c‖ ^ 2 = wallDist c b ^ 2 + ‖p‖ ^ 2 := by
    rw [aux_np_foot_sub, aux_np_norm_sq (norm_dir hbc)]
  rw [dist_eq_norm] at hr
  have h0 : 0 ≤ 2 / Real.sqrt 3 := by positivity
  have := pow_le_pow_left₀ h0 hr 2
  rw [div_pow, Real.sq_sqrt (by norm_num), hsq] at this
  linarith

/-- The crossing point of the segment `[f_b, f_b + p]` with the wall of `b′`. -/
private lemma aux_np_cross {c b b' : E d} (p : (ℝ ∙ dir c b)ᗮ) {s : ℝ}
    (hs : ⟪wallFoot c b - c, dir c b'⟫ + s * ⟪(p : E d), dir c b'⟫ = wallDist c b') :
    ⟪wallFoot c b + ((s • p : (ℝ ∙ dir c b)ᗮ) : E d) - c, dir c b'⟫ = wallDist c b' := by
  rw [Submodule.coe_smul, show wallFoot c b + s • (p : E d) - c =
    (wallFoot c b - c) + s • (p : E d) by abel, inner_add_left, real_inner_smul_left]
  exact hs

/-- (b) `f_b ∉ H_i`: every point of the near base is at distance `≥ ρ₂(ℓ)` from the foot. -/
theorem rho2_le_norm_of_wallFoot_not_mem {C : Finset (E d)} (hC : IsPacking C) {c : E d}
    (hc : c ∈ C) {b : E d} (hb : b ∈ claimants C c) (hf : wallFoot c b ∉ voronoiCell C c)
    {p : (ℝ ∙ dir c b)ᗮ} (hp : wallFoot c b + (p : E d) ∈ voronoiCell C c) :
    rho2 (wallDist c b) ≤ ‖p‖ := by
  obtain ⟨hbC, hbc⟩ := aux_np_mem_C hb
  rw [aux_np_mem_H_iff hc] at hf hp
  push Not at hf
  obtain ⟨b', hb', hlt⟩ := hf
  have hle := hp b' hb'
  have hbb' : b ≠ b' := by
    rintro rfl
    rw [aux_np_foot_sub_c, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_dir hbc]
      at hlt
    linarith
  rw [show wallFoot c b + (p : E d) - c = (wallFoot c b - c) + p by abel, inner_add_left] at hle
  set a := ⟪wallFoot c b - c, dir c b'⟫
  set q := ⟪(p : E d), dir c b'⟫
  set ℓ' := wallDist c b'
  have hq : q < 0 := by linarith
  set s := (a - ℓ') / (-q) with hsdef
  have hs0 : 0 < s := div_pos (by linarith) (by linarith)
  have hs1 : s ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hsq : a + s * q = ℓ' := by
    have hq0 : q ≠ 0 := hq.ne
    rw [hsdef]; field_simp; ring
  have h43 := aux_np_two_walls hC hc hb hb' hbb' (s • p) (aux_np_cross p hsq)
  rw [norm_smul, Real.norm_of_nonneg hs0.le, mul_pow] at h43
  have hs2 : s ^ 2 ≤ 1 := by nlinarith
  have hp2 : s ^ 2 * ‖p‖ ^ 2 ≤ ‖p‖ ^ 2 := by nlinarith [sq_nonneg ‖p‖]
  unfold rho2
  rw [Real.sqrt_le_left (norm_nonneg _)]
  linarith

/-- (c) `f_b ∈ H_i`: the facet contains the open foot-disc of radius `ρ₂(ℓ)`. -/
theorem ball_subset_nearBase_of_wallFoot_mem {C : Finset (E d)} (hC : IsPacking C) {c : E d}
    (hc : c ∈ C) {b : E d} (hb : b ∈ claimants C c) (hf : wallFoot c b ∈ voronoiCell C c)
    {p : (ℝ ∙ dir c b)ᗮ} (hp : ‖p‖ < rho2 (wallDist c b)) : p ∈ nearBase C c b := by
  obtain ⟨hbC, hbc⟩ := aux_np_mem_C hb
  have hℓ1 := one_le_wallDist hC hc hb
  refine ⟨(hp.trans (rho2_lt_one hℓ1)).le, ?_⟩
  have hp2 : ‖p‖ ^ 2 < 4 / 3 - wallDist c b ^ 2 := (Real.lt_sqrt (norm_nonneg _)).1 hp
  by_contra hcon
  rw [aux_np_mem_H_iff hc] at hf hcon
  push Not at hcon
  obtain ⟨b', hb', hlt⟩ := hcon
  have hle := hf b' hb'
  have hbb' : b ≠ b' := by
    rintro rfl
    rw [aux_np_foot_sub, aux_np_inner_foot (norm_dir hbc)] at hlt
    exact lt_irrefl _ hlt
  rw [show wallFoot c b + (p : E d) - c = (wallFoot c b - c) + p by abel, inner_add_left] at hlt
  set a := ⟪wallFoot c b - c, dir c b'⟫
  set q := ⟪(p : E d), dir c b'⟫
  set ℓ' := wallDist c b'
  have hq : 0 < q := by linarith
  set s := (ℓ' - a) / q with hsdef
  have hs0 : 0 ≤ s := div_nonneg (by linarith) hq.le
  have hs1 : s ≤ 1 := by rw [div_le_one hq]; linarith
  have hsq : a + s * q = ℓ' := by
    rw [hsdef]; field_simp; ring
  have h43 := aux_np_two_walls hC hc hb hb' hbb' (s • p) (aux_np_cross p hsq)
  rw [norm_smul, Real.norm_of_nonneg hs0, mul_pow] at h43
  have hs2 : s ^ 2 ≤ 1 := by nlinarith
  have : s ^ 2 * ‖p‖ ^ 2 ≤ ‖p‖ ^ 2 := by nlinarith [sq_nonneg ‖p‖]
  linarith

/-! ### (DISC-d) -/

/-- `N_d(R; ℓ)`, the radial near profile. -/
def Nprofile (d : ℕ) (ℓ R : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..R, (1 - T d * (ℓ ^ 2 + t ^ 2) ^ (-(d : ℝ) / 2)) * t ^ (d - 2)

/-- `t ↦ (ℓ² + t²)^a` is continuous for `ℓ > 0`. -/
private lemma aux_np_continuous_rpow {ℓ : ℝ} (hℓ : 0 < ℓ) (a : ℝ) :
    Continuous fun t : ℝ => (ℓ ^ 2 + t ^ 2) ^ a :=
  (continuous_const.add (continuous_pow 2)).rpow_const fun t =>
    Or.inl (add_pos_of_pos_of_nonneg (pow_pos hℓ 2) (sq_nonneg t)).ne'

/-- `φ(t) = t^{d−1} (ℓ² + t²)^{−(d−1)/2}` has derivative
`(d−1) ℓ² t^{d−2} (ℓ² + t²)^{−(d+1)/2}`. -/
private lemma aux_np_hasDerivAt_phi (hd : 2 ≤ d) {ℓ : ℝ} (hℓ : 0 < ℓ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => t ^ (d - 1) * (ℓ ^ 2 + t ^ 2) ^ (-((d : ℝ) - 1) / 2))
      (((d : ℝ) - 1) * ℓ ^ 2 * (t ^ (d - 2) * (ℓ ^ 2 + t ^ 2) ^ (-((d : ℝ) + 1) / 2))) t := by
  have hw : 0 < ℓ ^ 2 + t ^ 2 := by positivity
  have h1 := hasDerivAt_pow (d - 1) t
  have h2 : HasDerivAt (fun t : ℝ => ℓ ^ 2 + t ^ 2) (((2 : ℕ) : ℝ) * t ^ (2 - 1)) t :=
    (hasDerivAt_pow 2 t).const_add _
  have h3 := h2.rpow_const (p := -((d : ℝ) - 1) / 2) (Or.inl hw.ne')
  convert h1.mul h3 using 1
  have hA : (ℓ ^ 2 + t ^ 2) ^ (-((d : ℝ) - 1) / 2) =
      (ℓ ^ 2 + t ^ 2) ^ (-((d : ℝ) + 1) / 2) * (ℓ ^ 2 + t ^ 2) := by
    rw [show -((d : ℝ) - 1) / 2 = -((d : ℝ) + 1) / 2 + 1 by ring, Real.rpow_add hw,
      Real.rpow_one]
  have hB : (ℓ ^ 2 + t ^ 2) ^ (-((d : ℝ) - 1) / 2 - 1) =
      (ℓ ^ 2 + t ^ 2) ^ (-((d : ℝ) + 1) / 2) := by
    congr 1; ring
  have hC : t ^ (d - 1) = t ^ (d - 2) * t := by rw [← pow_succ]; congr 1; omega
  rw [hA, hB, show d - 1 - 1 = d - 2 by omega, Nat.cast_sub (by omega : 1 ≤ d), hC]
  push_cast
  ring

/-- **(HB)**: for `d ≥ 3`, `ℓ > 0`, `R ≥ 0`,
`∫_0^R t^{d−2} (ℓ² + t²)^{−d/2} dt ≤ R^{d−1} / ((d − 1) ℓ² (ℓ² + R²)^{(d−2)/2})`
(the integrand is `(ℓ² + t²)^{1/2}/((d−1)ℓ²)` times the derivative of
`t^{d−1} (ℓ² + t²)^{−(d−1)/2}`). -/
theorem hand_bound (hd : 3 ≤ d) {ℓ R : ℝ} (hℓ : 0 < ℓ) (hR : 0 ≤ R) :
    ∫ t in (0 : ℝ)..R, t ^ (d - 2) * (ℓ ^ 2 + t ^ 2) ^ (-(d : ℝ) / 2) ≤
      R ^ (d - 1) / (((d : ℝ) - 1) * ℓ ^ 2 * (ℓ ^ 2 + R ^ 2) ^ (((d : ℝ) - 2) / 2)) := by
  have hW : 0 < ℓ ^ 2 + R ^ 2 := by positivity
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hψc : Continuous fun t : ℝ =>
      ((d : ℝ) - 1) * ℓ ^ 2 * (t ^ (d - 2) * (ℓ ^ 2 + t ^ 2) ^ (-((d : ℝ) + 1) / 2)) :=
    continuous_const.mul ((continuous_pow _).mul (aux_np_continuous_rpow hℓ _))
  have hfc : Continuous fun t : ℝ => t ^ (d - 2) * (ℓ ^ 2 + t ^ 2) ^ (-(d : ℝ) / 2) :=
    (continuous_pow _).mul (aux_np_continuous_rpow hℓ _)
  set K := (ℓ ^ 2 + R ^ 2) ^ ((1 : ℝ) / 2) / (((d : ℝ) - 1) * ℓ ^ 2) with hKdef
  calc ∫ t in (0 : ℝ)..R, t ^ (d - 2) * (ℓ ^ 2 + t ^ 2) ^ (-(d : ℝ) / 2)
      ≤ ∫ t in (0 : ℝ)..R, K *
          (((d : ℝ) - 1) * ℓ ^ 2 * (t ^ (d - 2) * (ℓ ^ 2 + t ^ 2) ^ (-((d : ℝ) + 1) / 2))) := by
        refine intervalIntegral.integral_mono_on hR (hfc.intervalIntegrable _ _)
          ((continuous_const.mul hψc).intervalIntegrable _ _) fun t ht => ?_
        have ht0 := ht.1
        have hw : 0 < ℓ ^ 2 + t ^ 2 := by positivity
        have hsplit : (ℓ ^ 2 + t ^ 2) ^ (-(d : ℝ) / 2) =
            (ℓ ^ 2 + t ^ 2) ^ (-((d : ℝ) + 1) / 2) * (ℓ ^ 2 + t ^ 2) ^ ((1 : ℝ) / 2) := by
          rw [← Real.rpow_add hw]; congr 1; ring
        have hle : (ℓ ^ 2 + t ^ 2) ^ ((1 : ℝ) / 2) ≤ (ℓ ^ 2 + R ^ 2) ^ ((1 : ℝ) / 2) :=
          Real.rpow_le_rpow hw.le (by nlinarith [ht.2]) (by norm_num)
        have hE : 0 ≤ t ^ (d - 2) * (ℓ ^ 2 + t ^ 2) ^ (-((d : ℝ) + 1) / 2) := by positivity
        have hK : K * (((d : ℝ) - 1) * ℓ ^ 2 *
            (t ^ (d - 2) * (ℓ ^ 2 + t ^ 2) ^ (-((d : ℝ) + 1) / 2))) =
            t ^ (d - 2) * (ℓ ^ 2 + t ^ 2) ^ (-((d : ℝ) + 1) / 2) *
              (ℓ ^ 2 + R ^ 2) ^ ((1 : ℝ) / 2) := by
          rw [hKdef]; field_simp
        rw [hK, hsplit, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left hle hE
    _ = K * ∫ t in (0 : ℝ)..R,
          ((d : ℝ) - 1) * ℓ ^ 2 * (t ^ (d - 2) * (ℓ ^ 2 + t ^ 2) ^ (-((d : ℝ) + 1) / 2)) :=
        intervalIntegral.integral_const_mul _ _
    _ = K * (R ^ (d - 1) * (ℓ ^ 2 + R ^ 2) ^ (-((d : ℝ) - 1) / 2) -
          0 ^ (d - 1) * (ℓ ^ 2 + 0 ^ 2) ^ (-((d : ℝ) - 1) / 2)) := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t _ => aux_np_hasDerivAt_phi (by omega) hℓ t) (hψc.intervalIntegrable _ _)]
    _ = R ^ (d - 1) * ((ℓ ^ 2 + R ^ 2) ^ ((1 : ℝ) / 2) *
          (ℓ ^ 2 + R ^ 2) ^ (-((d : ℝ) - 1) / 2)) / (((d : ℝ) - 1) * ℓ ^ 2) := by
        rw [zero_pow (by omega : d - 1 ≠ 0), zero_mul, sub_zero, hKdef]; ring
    _ = R ^ (d - 1) / (((d : ℝ) - 1) * ℓ ^ 2 * (ℓ ^ 2 + R ^ 2) ^ (((d : ℝ) - 2) / 2)) := by
        rw [← Real.rpow_add hW, show (1 : ℝ) / 2 + -((d : ℝ) - 1) / 2 = -(((d : ℝ) - 2) / 2) by
          ring, Real.rpow_neg hW.le, ← div_eq_mul_inv, div_div,
          mul_comm ((ℓ ^ 2 + R ^ 2) ^ (((d : ℝ) - 2) / 2))]

/-- **(DISC-d)**, `d ≥ 8`: `N_d(ρ₂(ℓ); ℓ) ≥ 0` for `1 ≤ ℓ`, `ℓ² ≤ 4/3`
(`ℓ² + ρ₂² = 4/3` and `ℓ² (4/3)^{(d−2)/2} ≥ T_d`). -/
theorem Nprofile_rho2_nonneg (hd : 8 ≤ d) {ℓ : ℝ} (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ^ 2 ≤ 4 / 3) :
    0 ≤ Nprofile d ℓ (rho2 ℓ) := by
  have hR : 0 ≤ rho2 ℓ := Real.sqrt_nonneg _
  have hW : ℓ ^ 2 + rho2 ℓ ^ 2 = 4 / 3 := by
    unfold rho2; rw [Real.sq_sqrt (by linarith)]; ring
  have hℓ0 : 0 < ℓ := by linarith
  have hcont := aux_np_continuous_rpow hℓ0 (-(d : ℝ) / 2)
  have hsplit : Nprofile d ℓ (rho2 ℓ) = (∫ t in (0 : ℝ)..rho2 ℓ, t ^ (d - 2)) -
      T d * ∫ t in (0 : ℝ)..rho2 ℓ, t ^ (d - 2) * (ℓ ^ 2 + t ^ 2) ^ (-(d : ℝ) / 2) := by
    unfold Nprofile
    have e : ∀ t : ℝ, (1 - T d * (ℓ ^ 2 + t ^ 2) ^ (-(d : ℝ) / 2)) * t ^ (d - 2) =
        t ^ (d - 2) - T d * (t ^ (d - 2) * (ℓ ^ 2 + t ^ 2) ^ (-(d : ℝ) / 2)) := fun t => by ring
    simp_rw [e]
    have hc1 : Continuous fun t : ℝ => t ^ (d - 2) := continuous_pow _
    have hc2 : Continuous fun t : ℝ =>
        T d * (t ^ (d - 2) * (ℓ ^ 2 + t ^ 2) ^ (-(d : ℝ) / 2)) :=
      continuous_const.mul ((continuous_pow _).mul hcont)
    rw [intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul]
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (8 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hpow : ∫ t in (0 : ℝ)..rho2 ℓ, t ^ (d - 2) = rho2 ℓ ^ (d - 1) / ((d : ℝ) - 1) := by
    rw [integral_pow, zero_pow (by omega), sub_zero, show d - 2 + 1 = d - 1 by omega]
    congr 1; rw [Nat.cast_sub (by omega : 2 ≤ d)]; push_cast; ring
  have hHB := hand_bound (by omega : 3 ≤ d) hℓ0 hR
  rw [hW] at hHB
  have hT := T_le_four_thirds_pow hd
  have hP : 0 < ((4 : ℝ) / 3) ^ (((d : ℝ) - 2) / 2) := by positivity
  set P := ((4 : ℝ) / 3) ^ (((d : ℝ) - 2) / 2)
  set A := rho2 ℓ ^ (d - 1)
  have hA : 0 ≤ A := pow_nonneg hR _
  rw [hsplit, hpow]
  have hTP : T d ≤ ℓ ^ 2 * P := by
    nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ ℓ ^ 2 by nlinarith) hP.le]
  have key : T d * (A / (((d : ℝ) - 1) * ℓ ^ 2 * P)) ≤ A / ((d : ℝ) - 1) := by
    have : T d * (A / (((d : ℝ) - 1) * ℓ ^ 2 * P)) = A / ((d : ℝ) - 1) * (T d / (ℓ ^ 2 * P)) := by
      field_simp
    rw [this]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 hTP)
  have := mul_le_mul_of_nonneg_left hHB (T_pos d).le
  linarith

/-! ### Polar coordinates in the wall and the assembly -/

/-- Integrating a radial function over the disc of radius `R` in `ŷ^⊥ ≅ ℝ^{d−1}` (`d ≥ 2`):
`∫_{|p| ≤ R} G(|p|) dA(p) = |S^{d−2}| ∫_0^R G(t) t^{d−2} dt` for `G ≥ 0` measurable, with
`|S^{d−2}| = toSphere(univ) > 0` (`lintegral_eq_lintegral_toSphere`). -/
theorem integral_closedBall_radial (hd : 2 ≤ d) {η : E d} (hη : ‖η‖ = 1) {G : ℝ → ℝ}
    (hG : Measurable G) (hG0 : ∀ t, 0 ≤ G t) {R : ℝ} (hR : 0 ≤ R) :
    ∫ p in closedBall (0 : (ℝ ∙ η)ᗮ) R, G ‖p‖ =
      ((volume : Measure (ℝ ∙ η)ᗮ).toSphere univ).toReal *
        ∫ t in (0 : ℝ)..R, G t * t ^ (d - 2) := by
  have hfr := finrank_orthogonal_singleton (by omega : 1 ≤ d) (ne_zero_of_norm_eq_one hη)
  have : Nontrivial (ℝ ∙ η)ᗮ :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [hfr]; omega)
  have hmeas : Measurable fun p : (ℝ ∙ η)ᗮ =>
      (closedBall (0 : (ℝ ∙ η)ᗮ) R).indicator (fun p => ENNReal.ofReal (G ‖p‖)) p :=
    ((hG.comp measurable_norm).ennreal_ofReal).indicator measurableSet_closedBall
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun p => hG0 _)
    (hG.comp measurable_norm).aestronglyMeasurable,
    ← lintegral_indicator measurableSet_closedBall, lintegral_eq_lintegral_toSphere hmeas, hfr]
  have hinner : ∀ u : sphere (0 : (ℝ ∙ η)ᗮ) 1, ∫⁻ r in Ioi (0 : ℝ),
      (closedBall (0 : (ℝ ∙ η)ᗮ) R).indicator (fun p => ENNReal.ofReal (G ‖p‖))
        (r • (u : (ℝ ∙ η)ᗮ)) * ENNReal.ofReal (r ^ (d - 1 - 1)) =
      ∫⁻ r in Ioc (0 : ℝ) R, ENNReal.ofReal (G r * r ^ (d - 2)) := by
    intro u
    have h1 : ∀ r ∈ Ioi (0 : ℝ), (closedBall (0 : (ℝ ∙ η)ᗮ) R).indicator
        (fun p => ENNReal.ofReal (G ‖p‖)) (r • (u : (ℝ ∙ η)ᗮ)) * ENNReal.ofReal (r ^ (d - 1 - 1)) =
        (Iic R).indicator (fun r => ENNReal.ofReal (G r * r ^ (d - 2))) r := by
      intro r hr
      have hn : ‖r • (u : (ℝ ∙ η)ᗮ)‖ = r := by
        rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg (le_of_lt hr)]
      have hmem : r • (u : (ℝ ∙ η)ᗮ) ∈ closedBall (0 : (ℝ ∙ η)ᗮ) R ↔ r ∈ Iic R := by
        rw [mem_closedBall_zero_iff, hn, mem_Iic]
      rw [show d - 1 - 1 = d - 2 by omega]
      by_cases h : r ∈ Iic R
      · rw [indicator_of_mem (hmem.2 h), indicator_of_mem h, hn, ENNReal.ofReal_mul (hG0 r)]
      · rw [indicator_of_notMem (fun h' => h (hmem.1 h')), indicator_of_notMem h, zero_mul]
    rw [setLIntegral_congr_fun measurableSet_Ioi h1, lintegral_indicator measurableSet_Iic,
      Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ioi]
  rw [lintegral_congr hinner, lintegral_const, ENNReal.toReal_mul,
    intervalIntegral.integral_of_le hR, integral_eq_lintegral_of_nonneg_ae
      ((ae_restrict_iff' measurableSet_Ioc).2
        (Filter.Eventually.of_forall fun r hr => mul_nonneg (hG0 r) (pow_nonneg hr.1.le _)))
      (hG.mul (measurable_id.pow_const _)).aestronglyMeasurable]
  ring

/-- The near integral over the foot-disc of radius `R ≤ 1` is `|S^{d−2}| N_d(R; ℓ)`. -/
theorem integral_closedBall_near (hd : 2 ≤ d) {η : E d} (hη : ‖η‖ = 1) {ℓ : ℝ} (hℓ : 0 < ℓ)
    {R : ℝ} (hR : 0 ≤ R) :
    ∫ p in closedBall (0 : (ℝ ∙ η)ᗮ) R, (1 - T d * (ℓ ^ 2 + ‖p‖ ^ 2) ^ (-(d : ℝ) / 2)) =
      ((volume : Measure (ℝ ∙ η)ᗮ).toSphere univ).toReal * Nprofile d ℓ R := by
  have hcont := aux_np_continuous_rpow hℓ (-(d : ℝ) / 2)
  have hI1 : IntegrableOn (fun _ : (ℝ ∙ η)ᗮ => (1 : ℝ)) (closedBall 0 R) :=
    continuous_const.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hI2 : IntegrableOn (fun p : (ℝ ∙ η)ᗮ => T d * (ℓ ^ 2 + ‖p‖ ^ 2) ^ (-(d : ℝ) / 2))
      (closedBall 0 R) :=
    (continuous_const.mul (hcont.comp continuous_norm)).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)
  have h1 := integral_closedBall_radial hd hη (G := fun _ => (1 : ℝ)) measurable_const
    (fun _ => zero_le_one) hR
  have h2 := integral_closedBall_radial hd hη (G := fun t => (ℓ ^ 2 + t ^ 2) ^ (-(d : ℝ) / 2))
    hcont.measurable (fun t => Real.rpow_nonneg (by positivity) _) hR
  rw [integral_sub hI1 hI2, integral_const_mul, h1, h2]
  unfold Nprofile
  have e : ∀ t : ℝ, (1 - T d * (ℓ ^ 2 + t ^ 2) ^ (-(d : ℝ) / 2)) * t ^ (d - 2) =
      1 * t ^ (d - 2) - T d * ((ℓ ^ 2 + t ^ 2) ^ (-(d : ℝ) / 2) * t ^ (d - 2)) :=
    fun t => by ring
  simp_rw [e]
  have hc1 : Continuous fun t : ℝ => 1 * t ^ (d - 2) := continuous_const.mul (continuous_pow _)
  have hc2 : Continuous fun t : ℝ => T d * ((ℓ ^ 2 + t ^ 2) ^ (-(d : ℝ) / 2) * t ^ (d - 2)) :=
    continuous_const.mul (hcont.mul (continuous_pow _))
  rw [intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul (T d)]
  ring

/-- **Near part, `d ≥ 8`** (binder-identical to `DeepHull.lean`'s `near_part_nonneg_of_eight`). -/
theorem near_part_nonneg_of_eight_aux (hd : 8 ≤ d) {C : Finset (E d)} (hC : IsPacking C)
    {c : E d} (hc : c ∈ C) {b : E d} (hb : b ∈ claimants C c) : 0 ≤ nearIntegral d C c b := by
  obtain ⟨hbC, hbc⟩ := aux_np_mem_C hb
  have hℓ1 := one_le_wallDist hC hc hb
  rcases le_or_gt (tau d) (wallDist c b) with hτ | hτ
  · exact nearIntegral_nonneg_of_tau_le (by omega) C c b hτ
  have hτ2 := tau_sq_le_four_thirds hd
  have hℓ2 : wallDist c b ^ 2 < tau d ^ 2 :=
    pow_lt_pow_left₀ hτ (by linarith) two_ne_zero
  have hρ : wallDist c b ^ 2 + rho2 (wallDist c b) ^ 2 = 4 / 3 := by
    unfold rho2; rw [Real.sq_sqrt (by linarith)]; ring
  have hoff : ∀ p : (ℝ ∙ dir c b)ᗮ, rho2 (wallDist c b) ≤ ‖p‖ →
      0 ≤ 1 - T d * ((dist b c / 2) ^ 2 + ‖p‖ ^ 2) ^ (-(d : ℝ) / 2) := by
    intro p hp
    have : rho2 (wallDist c b) ^ 2 ≤ ‖p‖ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hp 2
    exact near_integrand_nonneg (ℓ := wallDist c b) (by omega) (by linarith)
  rw [nearIntegral_eq]
  by_cases hf : wallFoot c b ∈ voronoiCell C c
  · have hfr := finrank_orthogonal_singleton (by omega : 1 ≤ d) (ne_zero_of_norm_eq_one
      (norm_dir hbc))
    have : Nontrivial (ℝ ∙ dir c b)ᗮ :=
      Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [hfr]; omega)
    set ρ := rho2 (wallDist c b) with hρdef
    have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
    have hsub : ball (0 : (ℝ ∙ dir c b)ᗮ) ρ ⊆ nearBase C c b := fun p hp =>
      ball_subset_nearBase_of_wallFoot_mem hC hc hb hf (by rwa [mem_ball_zero_iff] at hp)
    have hℓ0 : 0 < dist b c / 2 := aux_np_wallDist_pos hbc
    have hgc : Continuous fun p : (ℝ ∙ dir c b)ᗮ =>
        1 - T d * ((dist b c / 2) ^ 2 + ‖p‖ ^ 2) ^ (-(d : ℝ) / 2) :=
      continuous_const.sub (continuous_const.mul
        ((aux_np_continuous_rpow hℓ0 _).comp continuous_norm))
    have hint : IntegrableOn (fun p : (ℝ ∙ dir c b)ᗮ =>
        1 - T d * ((dist b c / 2) ^ 2 + ‖p‖ ^ 2) ^ (-(d : ℝ) / 2)) (closedBall 0 1) :=
      hgc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
    have hNB : nearBase C c b ⊆ closedBall 0 1 := fun p hp => mem_closedBall_zero_iff.2 hp.1
    have hmd : MeasurableSet (nearBase C c b \ ball 0 ρ) :=
      (measurableSet_nearBase C c b).diff measurableSet_ball
    rw [← union_sdiff_cancel hsub, setIntegral_union disjoint_sdiff_right hmd
      (hint.mono_set (hsub.trans hNB)) (hint.mono_set (sdiff_subset.trans hNB))]
    refine add_nonneg ?_ ?_
    · have hae : (ball (0 : (ℝ ∙ dir c b)ᗮ) ρ) =ᵐ[volume] closedBall 0 ρ := by
        rw [ae_eq_set]
        refine ⟨by rw [sdiff_eq_empty.2 ball_subset_closedBall, measure_empty], ?_⟩
        rw [closedBall_sdiff_ball]
        exact Measure.addHaar_sphere _ _ _
      rw [setIntegral_congr_set hae, integral_closedBall_near (by omega) (norm_dir hbc) hℓ0 hρ0]
      exact mul_nonneg ENNReal.toReal_nonneg (Nprofile_rho2_nonneg hd hℓ1
        (by show wallDist c b ^ 2 ≤ 4 / 3; linarith))
    · refine setIntegral_nonneg hmd fun p hp => hoff p ?_
      have := hp.2
      rwa [mem_ball_zero_iff, not_lt] at this
  · refine setIntegral_nonneg (measurableSet_nearBase C c b) fun p hp => hoff p ?_
    exact rho2_le_norm_of_wallFoot_not_mem hC hc hb hf hp.2

end NearPart

end Sausage
