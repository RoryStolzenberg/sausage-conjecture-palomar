module

public import SausageLean.Deep.Model

@[expose] public section

/-!
# The bridge: a cell's facet in wall coordinates is a facet model

For a cell `c` of a packing `C` and a claimant `b`, in the wall `W = (ℝ ∙ dir c b)ᗮ` with the
origin at the foot `f_b = wallFoot c b`:

* the rows are indexed by the other claimants `b' ∈ (claimants C c).erase b`, with
  `rowM c b b' = P_W (dir c b')` (the orthogonal projection of `ŷ_{b'}` onto `W`) and
  `rowH c b b' = ℓ_{b'} − ⟨f_b − c, ŷ_{b'}⟩`, so that `f_b + p ∈ H_i ⟺ p ∈ rows` and
  `nearBase C c b = base` (`nearBase_eq_base`);
* a point `p` tight for row `b'` is a point `f_b + p` on the walls of `b` and `b'`
  (`tight_iff_dist_eq`), hence at distance `≥ 2/√3` from `c` (R2) — `ℓ² + ‖p‖² ≥ 4/3`,
  i.e. `rho2 ℓ ≤ ‖p‖`; tight for two distinct rows ⟹ three walls ⟹ `≥ √(3/2)` (R3,
  `sqrt_three_halves_le_of_three_walls`: `Σ_{i<j}|x_i − x_j|² = 4Σ|x_i − z|² − |Σ(x_i − z)|²`
  over four centres pairwise `≥ 2` apart, `24 ≤ 16 r²`), i.e. `rho3 ℓ ≤ ‖p‖`;
* when the foot is in the cell and `ℓ < 2/√3`, every row has `rowH > 0`.

Sources: (R2), (R3) are the paper's circumradius bound at three and four centres; the private
helpers of `NearPart.lean` (re-proved here, public, under the prefix `aux_db_`).
-/

open Set InnerProductGeometry

open scoped RealInnerProductSpace

noncomputable section

namespace Sausage.Deep

variable {d : ℕ}

/-- `ρ₃(ℓ) = √(3/2 − ℓ²)`. -/
def rho3 (ℓ : ℝ) : ℝ := Real.sqrt (3 / 2 - ℓ ^ 2)

/-- The row normal of claimant `b'` in the wall of `b`: the orthogonal projection of `ŷ_{b'}`. -/
def rowM (c b b' : E d) : (ℝ ∙ dir c b)ᗮ := (ℝ ∙ dir c b)ᗮ.orthogonalProjectionOnto (dir c b')

/-- The row bound of claimant `b'` in the wall of `b`: `ℓ_{b'} − ⟨f_b − c, ŷ_{b'}⟩`. -/
def rowH (c b b' : E d) : ℝ := wallDist c b' - ⟪wallFoot c b - c, dir c b'⟫

/-- The row indices: the claimants other than `b`. -/
def rowIdx (C : Finset (E d)) (c b : E d) : Finset (E d) := (claimants C c).erase b

/-- `⟨p, P_W v⟩ = ⟨p, v⟩` for `p ∈ W`. -/
theorem inner_rowM (c b b' : E d) (p : (ℝ ∙ dir c b)ᗮ) :
    ⟪p, rowM c b b'⟫ = ⟪(p : E d), dir c b'⟫ := by
  exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left p (dir c b')

/-! ### Private helpers (re-proved from `NearPart.lean`'s private section) -/

private lemma aux_db_mem_C {C : Finset (E d)} {c b : E d} (hb : b ∈ claimants C c) :
    b ∈ C ∧ b ≠ c := by
  classical
  exact ⟨(Finset.mem_filter.1 hb).1, (Finset.mem_filter.1 hb).2.2.1⟩

private lemma aux_db_sub_eq {c b : E d} (hbc : b ≠ c) :
    b - c = (2 * wallDist c b) • dir c b := by
  rw [wallDist, dist_eq_norm, dir, smul_smul,
    show 2 * (‖b - c‖ / 2) * ‖b - c‖⁻¹ = 1 by
      field_simp [norm_ne_zero_iff.2 (sub_ne_zero.2 hbc)],
    one_smul]

private lemma aux_db_wallDist_pos {c b : E d} (hbc : b ≠ c) : 0 < wallDist c b := by
  unfold wallDist; exact div_pos (dist_pos.2 hbc) two_pos

private lemma aux_db_key {c b : E d} (hbc : b ≠ c) (x : E d) :
    ‖x - b‖ ^ 2 = ‖x - c‖ ^ 2 - 4 * wallDist c b * ⟪x - c, dir c b⟫ + 4 * wallDist c b ^ 2 := by
  rw [show x - b = (x - c) - (b - c) by abel, norm_sub_sq_real, aux_db_sub_eq hbc,
    real_inner_smul_right, norm_smul, norm_dir hbc, Real.norm_eq_abs,
    abs_of_pos (by linarith [aux_db_wallDist_pos hbc])]
  ring

private lemma aux_db_dist_eq_iff {c b : E d} (hbc : b ≠ c) (x : E d) :
    dist x c = dist x b ↔ ⟪x - c, dir c b⟫ = wallDist c b := by
  have hℓ := aux_db_wallDist_pos hbc
  have key := aux_db_key hbc x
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

private lemma aux_db_inner_orth {η : E d} (p : (ℝ ∙ η)ᗮ) : ⟪(p : E d), η⟫ = 0 := by
  rw [real_inner_comm]; exact inner_orthogonal_singleton p

private lemma aux_db_norm_sq {η : E d} (hη : ‖η‖ = 1) (ℓ : ℝ) (p : (ℝ ∙ η)ᗮ) :
    ‖ℓ • η + (p : E d)‖ ^ 2 = ℓ ^ 2 + ‖p‖ ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_left, inner_orthogonal_singleton p, norm_smul, hη,
    Real.norm_eq_abs, Submodule.norm_coe]
  simp [sq_abs]

private lemma aux_db_inner_foot {η : E d} (hη : ‖η‖ = 1) {ℓ : ℝ} (p : (ℝ ∙ η)ᗮ) :
    ⟪ℓ • η + (p : E d), η⟫ = ℓ := by
  rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hη, aux_db_inner_orth]
  ring

private lemma aux_db_foot_sub (c b x : E d) :
    wallFoot c b + x - c = wallDist c b • dir c b + x := by
  simp only [wallFoot]; abel

private lemma aux_db_mem_H_iff {C : Finset (E d)} {c : E d} (hc : c ∈ C) (x : E d) :
    x ∈ voronoiCell C c ↔ ∀ b ∈ claimants C c, ⟪x - c, dir c b⟫ ≤ wallDist c b := by
  rw [voronoiCell_eq_claimants C hc]
  exact forall₂_congr fun b hb => dist_le_iff_inner_le c (aux_db_mem_C hb).2 x

/-- `⟨f_b + p − c, ŷ_{b'}⟩ = ⟨p, rowM⟩ + (ℓ_{b'} − rowH)`. -/
private lemma aux_db_inner_split (c b b' : E d) (p : (ℝ ∙ dir c b)ᗮ) :
    ⟪wallFoot c b + (p : E d) - c, dir c b'⟫ =
      ⟪p, rowM c b b'⟫ + (wallDist c b' - rowH c b b') := by
  rw [inner_rowM, rowH, show wallFoot c b + (p : E d) - c = (wallFoot c b - c) + p by abel,
    inner_add_left]
  ring

/-- The cell in row form: `f_b + p ∈ H_i ⟺ p ∈ rows`. -/
theorem wallFoot_add_mem_voronoiCell_iff (C : Finset (E d)) {c : E d} (hc : c ∈ C) (b : E d)
    (p : (ℝ ∙ dir c b)ᗮ) :
    wallFoot c b + (p : E d) ∈ voronoiCell C c ↔ p ∈ rows (rowIdx C c b) (rowM c b) (rowH c b) := by
  rw [aux_db_mem_H_iff hc]
  constructor
  · intro h b' hb'
    have := h b' (Finset.mem_of_mem_erase hb')
    rw [aux_db_inner_split] at this
    linarith
  · intro h b' hb'
    by_cases hbb : b' = b
    · subst hbb
      have hbc := (aux_db_mem_C hb').2
      rw [aux_db_foot_sub, aux_db_inner_foot (norm_dir hbc)]
    · have := h b' (Finset.mem_erase.2 ⟨hbb, hb'⟩)
      rw [aux_db_inner_split]
      linarith

/-- **The near base is the base of the facet model.** -/
theorem nearBase_eq_base (C : Finset (E d)) {c : E d} (hc : c ∈ C) (b : E d) :
    nearBase C c b = base (rowIdx C c b) (rowM c b) (rowH c b) := by
  ext p
  simp only [nearBase, mem_base_iff, Set.mem_ofPred_eq]
  rw [wallFoot_add_mem_voronoiCell_iff C hc b p]

/-- Tight for row `b'` ⟺ `f_b + p` is on the wall of `b'`. -/
theorem tight_iff_dist_eq {c b b' : E d} (hb'c : b' ≠ c) (p : (ℝ ∙ dir c b)ᗮ) :
    tight (rowM c b) (rowH c b) b' p ↔
      dist (wallFoot c b + (p : E d)) c = dist (wallFoot c b + (p : E d)) b' := by
  rw [aux_db_dist_eq_iff hb'c, aux_db_inner_split, tight]
  constructor <;> intro h <;> linarith

/-- `‖f_b + p − c‖² = ℓ_b² + ‖p‖²`. -/
theorem norm_sq_wallFoot_add {c b : E d} (hbc : b ≠ c) (p : (ℝ ∙ dir c b)ᗮ) :
    ‖wallFoot c b + (p : E d) - c‖ ^ 2 = wallDist c b ^ 2 + ‖p‖ ^ 2 := by
  rw [aux_db_foot_sub, aux_db_norm_sq (norm_dir hbc)]

/-- **(R3)**: a point equidistant from four centres of a packing is at distance
`≥ √(3/2)` from them. -/
theorem sqrt_three_halves_le_of_three_walls {C : Finset (E d)} (hC : IsPacking C)
    {c b b' b'' : E d} (hc : c ∈ C) (hb : b ∈ C) (hb' : b' ∈ C) (hb'' : b'' ∈ C)
    (hbc : b ≠ c) (hb'c : b' ≠ c) (hb''c : b'' ≠ c) (hbb' : b ≠ b') (hbb'' : b ≠ b'')
    (hb'b'' : b' ≠ b'') {z : E d} (hz : dist z c = dist z b) (hz' : dist z c = dist z b')
    (hz'' : dist z c = dist z b'') : Real.sqrt (3 / 2) ≤ dist z c := by
  have h1 := hC b hb c hc hbc
  have h2 := hC b' hb' c hc hb'c
  have h3 := hC b'' hb'' c hc hb''c
  have h4 := hC b hb b' hb' hbb'
  have h5 := hC b hb b'' hb'' hbb''
  have h6 := hC b' hb' b'' hb'' hb'b''
  set u := c - z
  set v := b - z
  set w := b' - z
  set x := b'' - z
  have hu : dist z c = ‖u‖ := by rw [dist_comm, dist_eq_norm]
  have hv : dist z b = ‖v‖ := by rw [dist_comm, dist_eq_norm]
  have hw : dist z b' = ‖w‖ := by rw [dist_comm, dist_eq_norm]
  have hx : dist z b'' = ‖x‖ := by rw [dist_comm, dist_eq_norm]
  have e1 : dist b c = ‖v - u‖ := by rw [dist_eq_norm]; congr 1; simp [u, v]
  have e2 : dist b' c = ‖w - u‖ := by rw [dist_eq_norm]; congr 1; simp [u, w]
  have e3 : dist b'' c = ‖x - u‖ := by rw [dist_eq_norm]; congr 1; simp [u, x]
  have e4 : dist b b' = ‖v - w‖ := by rw [dist_eq_norm]; congr 1; simp [v, w]
  have e5 : dist b b'' = ‖v - x‖ := by rw [dist_eq_norm]; congr 1; simp [v, x]
  have e6 : dist b' b'' = ‖w - x‖ := by rw [dist_eq_norm]; congr 1; simp [w, x]
  rw [e1] at h1; rw [e2] at h2; rw [e3] at h3; rw [e4] at h4; rw [e5] at h5; rw [e6] at h6
  have s1 : 4 ≤ ‖v - u‖ ^ 2 := by nlinarith [norm_nonneg (v - u)]
  have s2 : 4 ≤ ‖w - u‖ ^ 2 := by nlinarith [norm_nonneg (w - u)]
  have s3 : 4 ≤ ‖x - u‖ ^ 2 := by nlinarith [norm_nonneg (x - u)]
  have s4 : 4 ≤ ‖v - w‖ ^ 2 := by nlinarith [norm_nonneg (v - w)]
  have s5 : 4 ≤ ‖v - x‖ ^ 2 := by nlinarith [norm_nonneg (v - x)]
  have s6 : 4 ≤ ‖w - x‖ ^ 2 := by nlinarith [norm_nonneg (w - x)]
  rw [norm_sub_sq_real] at s1 s2 s3 s4 s5 s6
  have s0 : 0 ≤ ‖u + v + w + x‖ ^ 2 := sq_nonneg _
  simp only [norm_add_sq_real, inner_add_left] at s0
  set r := dist z c with hr
  have hur : ‖u‖ ^ 2 = r ^ 2 := by rw [← hu]
  have hvr : ‖v‖ ^ 2 = r ^ 2 := by rw [← hv, ← hz]
  have hwr : ‖w‖ ^ 2 = r ^ 2 := by rw [← hw, ← hz']
  have hxr : ‖x‖ ^ 2 = r ^ 2 := by rw [← hx, ← hz'']
  have c1 := real_inner_comm u v
  have c2 := real_inner_comm u w
  have c3 := real_inner_comm u x
  have c4 := real_inner_comm v w
  have c5 := real_inner_comm v x
  have c6 := real_inner_comm w x
  have hr0 : 0 ≤ r := dist_nonneg
  have hr2 : 3 / 2 ≤ r ^ 2 := by linarith
  rw [← Real.sqrt_sq hr0]
  exact Real.sqrt_le_sqrt hr2

/-- A point tight for row `b'` has `ℓ_b² + ‖p‖² ≥ 4/3` (R2, squared form). -/
private lemma aux_db_four_thirds_le {C : Finset (E d)} (hC : IsPacking C) {c : E d} (hc : c ∈ C)
    {b : E d} (hb : b ∈ claimants C c) {b' : E d} (hb' : b' ∈ rowIdx C c b)
    {p : (ℝ ∙ dir c b)ᗮ} (hp : tight (rowM c b) (rowH c b) b' p) :
    4 / 3 ≤ wallDist c b ^ 2 + ‖p‖ ^ 2 := by
  obtain ⟨hbC, hbc⟩ := aux_db_mem_C hb
  obtain ⟨hb'b, hb'cl⟩ := Finset.mem_erase.1 hb'
  obtain ⟨hb'C, hb'c⟩ := aux_db_mem_C hb'cl
  have h1 : dist (wallFoot c b + (p : E d)) c = dist (wallFoot c b + (p : E d)) b :=
    wallFoot_add_mem_bisector c hbc p
  have h2 := (tight_iff_dist_eq hb'c p).1 hp
  have hr := two_div_sqrt_three_le_of_two_walls hC hc hbC hb'C hbc hb'c (Ne.symm hb'b) h1 h2
  rw [dist_eq_norm] at hr
  have h0 : 0 ≤ 2 / Real.sqrt 3 := by positivity
  have := pow_le_pow_left₀ h0 hr 2
  rw [div_pow, Real.sq_sqrt (by norm_num), norm_sq_wallFoot_add hbc] at this
  linarith

/-- A point tight for one row is at distance `≥ ρ₂(ℓ_b)` from the foot (R2). -/
theorem rho2_le_norm_of_tight {C : Finset (E d)} (hC : IsPacking C) {c : E d} (hc : c ∈ C)
    {b : E d} (hb : b ∈ claimants C c) {b' : E d} (hb' : b' ∈ rowIdx C c b)
    {p : (ℝ ∙ dir c b)ᗮ} (hp : tight (rowM c b) (rowH c b) b' p) : rho2 (wallDist c b) ≤ ‖p‖ := by
  have h43 := aux_db_four_thirds_le hC hc hb hb' hp
  unfold rho2
  rw [Real.sqrt_le_left (norm_nonneg _)]
  linarith

/-- A point tight for two distinct rows is at distance `≥ ρ₃(ℓ_b)` from the foot (R3). -/
theorem rho3_le_norm_of_tight_of_tight {C : Finset (E d)} (hC : IsPacking C) {c : E d}
    (hc : c ∈ C) {b : E d} (hb : b ∈ claimants C c) {b' b'' : E d} (hb' : b' ∈ rowIdx C c b)
    (hb'' : b'' ∈ rowIdx C c b) (hne : b' ≠ b'') {p : (ℝ ∙ dir c b)ᗮ}
    (hp : tight (rowM c b) (rowH c b) b' p) (hp' : tight (rowM c b) (rowH c b) b'' p) :
    rho3 (wallDist c b) ≤ ‖p‖ := by
  obtain ⟨hbC, hbc⟩ := aux_db_mem_C hb
  obtain ⟨hb'b, hb'cl⟩ := Finset.mem_erase.1 hb'
  obtain ⟨hb''b, hb''cl⟩ := Finset.mem_erase.1 hb''
  obtain ⟨hb'C, hb'c⟩ := aux_db_mem_C hb'cl
  obtain ⟨hb''C, hb''c⟩ := aux_db_mem_C hb''cl
  have h1 : dist (wallFoot c b + (p : E d)) c = dist (wallFoot c b + (p : E d)) b :=
    wallFoot_add_mem_bisector c hbc p
  have h2 := (tight_iff_dist_eq hb'c p).1 hp
  have h3 := (tight_iff_dist_eq hb''c p).1 hp'
  have hr := sqrt_three_halves_le_of_three_walls hC hc hbC hb'C hb''C hbc hb'c hb''c
    (Ne.symm hb'b) (Ne.symm hb''b) hne h1 h2 h3
  rw [dist_eq_norm] at hr
  have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hr 2
  rw [Real.sq_sqrt (by norm_num), norm_sq_wallFoot_add hbc] at this
  unfold rho3
  rw [Real.sqrt_le_left (norm_nonneg _)]
  linarith

/-- When the foot is in the cell and `ℓ_b < 2/√3`, every row bound is positive (the foot on a
second wall would be at distance `≥ 2/√3` from `c` by (R2)). -/
theorem rowH_pos {C : Finset (E d)} (hC : IsPacking C) {c : E d} (hc : c ∈ C) {b : E d}
    (hb : b ∈ claimants C c) (hf : wallFoot c b ∈ voronoiCell C c)
    (hℓ : wallDist c b < 2 / Real.sqrt 3) {b' : E d} (hb' : b' ∈ rowIdx C c b) :
    0 < rowH c b b' := by
  have h0 : (0 : (ℝ ∙ dir c b)ᗮ) ∈ rows (rowIdx C c b) (rowM c b) (rowH c b) :=
    (wallFoot_add_mem_voronoiCell_iff C hc b 0).1 (by simpa using hf)
  have hle := h0 b' hb'
  rw [inner_zero_left] at hle
  rcases hle.lt_or_eq with hlt | heq
  · exact hlt
  · exfalso
    have ht : tight (rowM c b) (rowH c b) b' (0 : (ℝ ∙ dir c b)ᗮ) := by
      rw [tight, inner_zero_left]; exact heq
    have h43 := aux_db_four_thirds_le hC hc hb hb' ht
    rw [norm_zero] at h43
    have hbc := (aux_db_mem_C hb).2
    have hℓ0 := aux_db_wallDist_pos hbc
    have h2 : (2 / Real.sqrt 3) ^ 2 = 4 / 3 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have := pow_lt_pow_left₀ hℓ hℓ0.le (two_ne_zero)
    rw [h2] at this
    linarith

end Sausage.Deep
