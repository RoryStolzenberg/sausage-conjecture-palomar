module

public import SausageLean.Cells

@[expose] public section

/-!
# Polar coordinates and the radial form of `μ_i`

The polar decomposition: three forms of the margin.

The statement "`ρ_i = 1` exactly on `N_i`" would be false: `ρ_i = 1` on `N_i`, and also at the directions of touching neighbours, a
null set off `N_i`. Only "`ρ_i = 1` on `N_i`" is stated here, which is all the three forms use.
-/

open MeasureTheory Metric Set
open scoped Pointwise RealInnerProductSpace

noncomputable section

namespace Sausage

/-- The radial function of `S` about `c` in direction `u`: `sup {t ≥ 0 : c + t u ∈ S}`.
MODELLING: `sSup` of a set of reals; junk value `0` if the set is empty or unbounded, so every
use carries compactness and `c ∈ S` hypotheses. For the Voronoi cell `H_i` (unbounded in some
directions) the floors of `Floors.lean` are therefore stated as membership statements, not through `radial`. -/
def radial {d : ℕ} (S : Set (E d)) (c u : E d) : ℝ :=
  sSup {t : ℝ | 0 ≤ t ∧ c + t • u ∈ S}

lemma radial_nonneg {d : ℕ} (S : Set (E d)) (c u : E d)
    (hb : BddAbove {t : ℝ | 0 ≤ t ∧ c + t • u ∈ S}) (hc : c ∈ S) : 0 ≤ radial S c u :=
  le_csSup hb ⟨le_rfl, by simpa using hc⟩

/-! ### Private helpers on the ray set `{t ≥ 0 : c + t u ∈ S}` -/

private lemma aux_radial_le_of_subset {d : ℕ} {S : Set (E d)} {R : ℝ}
    (hR : S ⊆ closedBall (0 : E d) R) (c u : E d) {t : ℝ}
    (ht : t ∈ {t : ℝ | 0 ≤ t ∧ c + t • u ∈ S}) : t * ‖u‖ ≤ R + ‖c‖ := by
  have h1 : ‖c + t • u‖ ≤ R := by simpa using hR ht.2
  have h2 : ‖t • u‖ ≤ ‖c + t • u‖ + ‖c‖ := by
    calc ‖t • u‖ = ‖(c + t • u) - c‖ := by simp
      _ ≤ _ := norm_sub_le _ _
  rw [norm_smul, Real.norm_of_nonneg ht.1] at h2
  linarith

private lemma aux_radial_bddAbove {d : ℕ} {S : Set (E d)} (hS : IsCompact S) (c : E d)
    {u : E d} (hu : u ≠ 0) : BddAbove {t : ℝ | 0 ≤ t ∧ c + t • u ∈ S} := by
  obtain ⟨R, hR⟩ := hS.isBounded.subset_closedBall (0 : E d)
  have hnu : 0 < ‖u‖ := norm_pos_iff.2 hu
  refine ⟨(R + ‖c‖) / ‖u‖, fun t ht => ?_⟩
  rw [le_div_iff₀ hnu]
  exact aux_radial_le_of_subset hR c u ht

private lemma aux_radial_isClosed {d : ℕ} {S : Set (E d)} (hS : IsClosed S) (c u : E d) :
    IsClosed {t : ℝ | 0 ≤ t ∧ c + t • u ∈ S} :=
  isClosed_Ici.inter (hS.preimage (by fun_prop))

/-- On a compact set, a nonempty ray set attains its supremum. -/
private lemma aux_radial_mem {d : ℕ} {S : Set (E d)} (hS : IsCompact S) (c : E d) {u : E d}
    (hu : u ≠ 0) (hne : {t : ℝ | 0 ≤ t ∧ c + t • u ∈ S}.Nonempty) :
    0 ≤ radial S c u ∧ c + radial S c u • u ∈ S :=
  (aux_radial_isClosed hS.isClosed c u).csSup_mem hne (aux_radial_bddAbove hS c hu)

private lemma aux_radial_nonneg' {d : ℕ} (S : Set (E d)) (c u : E d) : 0 ≤ radial S c u := by
  unfold radial
  by_cases hne : {t : ℝ | 0 ≤ t ∧ c + t • u ∈ S}.Nonempty
  · by_cases hb : BddAbove {t : ℝ | 0 ≤ t ∧ c + t • u ∈ S}
    · obtain ⟨t, ht⟩ := hne
      exact ht.1.trans (le_csSup hb ht)
    · rw [Real.sSup_of_not_bddAbove hb]
  · rw [Set.not_nonempty_iff_eq_empty.1 hne, Real.sSup_empty]

/-- For compact `S` the radial function is upper semicontinuous in `u`, hence measurable. Stated
in the form the polar formula needs. -/
theorem measurable_radial_of_isCompact {d : ℕ} {S : Set (E d)} (hS : IsCompact S) (c : E d) :
    Measurable (fun u : sphere (0 : E d) 1 => radial S c (u : E d)) := by
  obtain ⟨R, hR⟩ := hS.isBounded.subset_closedBall (0 : E d)
  apply measurable_of_Ici
  intro s
  apply IsClosed.measurableSet
  by_cases hs : s ≤ 0
  · have : (fun u : sphere (0 : E d) 1 => radial S c (u : E d)) ⁻¹' Ici s = univ := by
      ext u
      simp only [mem_preimage, mem_Ici, mem_univ, iff_true]
      exact hs.trans (aux_radial_nonneg' S c u)
    rw [this]
    exact isClosed_univ
  have hs : 0 < s := lt_of_not_ge hs
  have key : (fun u : sphere (0 : E d) 1 => radial S c (u : E d)) ⁻¹' Ici s =
      Prod.fst '' {p : sphere (0 : E d) 1 × ℝ |
        p.2 ∈ Icc s (R + ‖c‖) ∧ c + p.2 • (p.1 : E d) ∈ S} := by
    ext u
    have hu1 : ‖(u : E d)‖ = 1 := norm_eq_of_mem_sphere u
    have hu0 : (u : E d) ≠ 0 := ne_of_mem_sphere u.2 one_ne_zero
    simp only [mem_preimage, mem_Ici]
    constructor
    · intro h
      have hne : {t : ℝ | 0 ≤ t ∧ c + t • (u : E d) ∈ S}.Nonempty := by
        by_contra hne
        rw [not_nonempty_iff_eq_empty] at hne
        have : radial S c u = 0 := by unfold radial; rw [hne, Real.sSup_empty]
        linarith
      obtain ⟨h0, hmem⟩ := aux_radial_mem hS c hu0 hne
      have hle := aux_radial_le_of_subset hR c u ⟨h0, hmem⟩
      rw [hu1, mul_one] at hle
      exact ⟨(u, radial S c u), ⟨⟨h, hle⟩, hmem⟩, rfl⟩
    · rintro ⟨⟨v, t⟩, ⟨⟨hst, -⟩, ht⟩, rfl⟩
      have hv0 : (v : E d) ≠ 0 := ne_of_mem_sphere v.2 one_ne_zero
      exact hst.trans (le_csSup (aux_radial_bddAbove hS c hv0) ⟨by linarith, ht⟩)
  rw [key]
  apply IsCompact.isClosed
  apply IsCompact.image _ continuous_fst
  apply (isCompact_univ.prod isCompact_Icc).of_isClosed_subset
  · exact (isClosed_Icc.preimage continuous_snd).inter
      (hS.isClosed.preimage (by fun_prop))
  · intro p hp
    exact ⟨mem_univ _, hp.1⟩

/-- A compact star body: `radial` is attained, and the ray slice is exactly `[0, ρ(u)]`. -/
theorem mem_of_le_radial {d : ℕ} {S : Set (E d)} (hS : IsCompact S) {c : E d}
    (hstar : StarConvex ℝ c S) (hc : c ∈ S) (u : E d) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t ≤ radial S c u) : c + t • u ∈ S := by
  by_cases hu : u = 0
  · simpa [hu] using hc
  have hne : {t : ℝ | 0 ≤ t ∧ c + t • u ∈ S}.Nonempty := ⟨0, le_rfl, by simpa using hc⟩
  obtain ⟨hρ0, hρS⟩ := aux_radial_mem hS c hu hne
  rcases hρ0.eq_or_lt with hρ | hρ
  · have : t = 0 := le_antisymm (hρ ▸ ht) ht0
    simpa [this] using hc
  · have h := hstar.add_smul_sub_mem hρS (div_nonneg ht0 hρ.le) ((div_le_one hρ).2 ht)
    have he : c + (t / radial S c u) • (c + radial S c u • u - c) = c + t • u := by
      rw [add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ hρ.ne']
    rwa [he] at h

/-- The `volumeIoiPow` measure of a closed-on-the-right initial segment `(0, a]`. -/
private lemma aux_volumeIoiPow_le {d : ℕ} (hd : 1 ≤ d) {a : ℝ} (ha : 0 ≤ a) :
    Measure.volumeIoiPow (d - 1) {r : Ioi (0 : ℝ) | (r : ℝ) ≤ a} =
      ENNReal.ofReal (a ^ d / d) := by
  have himg : Subtype.val '' {r : Ioi (0 : ℝ) | (r : ℝ) ≤ a} = Ioc 0 a := by
    ext x
    constructor
    · rintro ⟨⟨y, hy⟩, hya, rfl⟩
      exact ⟨hy, hya⟩
    · rintro ⟨h0, h1⟩
      exact ⟨⟨x, h0⟩, h1, rfl⟩
  rw [Measure.volumeIoiPow, withDensity_apply _ (measurableSet_le measurable_subtype_coe
      measurable_const),
    setLIntegral_subtype measurableSet_Ioi _ fun x : ℝ ↦ ENNReal.ofReal (x ^ (d - 1)), himg,
    ← ofReal_integral_eq_lintegral_ofReal (intervalIntegral.intervalIntegrable_pow _).1,
    ← intervalIntegral.integral_of_le ha]
  · simp only [integral_pow, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      not_false_eq_true, zero_pow, sub_zero]
    rw [Nat.sub_add_cancel hd]
    congr 2
    push_cast [Nat.cast_sub hd]
    ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    exact pow_nonneg hy.1.le _

/-- Polar coordinates in `ENNReal` form: `vol(S) = ∫ ρ^d/d d(toSphere)`. -/
private lemma aux_volume_eq_lintegral {d : ℕ} (hd : 1 ≤ d) {S : Set (E d)} {c : E d}
    (hS : IsCompact S) (hstar : StarConvex ℝ c S) (hc : c ∈ S) :
    volume S = ∫⁻ u, ENNReal.ofReal (radial S c (u : E d) ^ d / d)
      ∂((volume : Measure (E d)).toSphere) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have : Nontrivial (E d) := inferInstance
  set T : Set (E d) := (fun x => c + x) ⁻¹' S with hT
  set A : Set (sphere (0 : E d) 1 × Ioi (0 : ℝ)) :=
    {p | c + (p.2 : ℝ) • (p.1 : E d) ∈ S} with hA
  have hAm : MeasurableSet A := (hS.isClosed.preimage (by fun_prop)).measurableSet
  have hmp := (volume : Measure (E d)).measurePreserving_homeomorphUnitSphereProd
  rw [finrank_euclideanSpace_fin] at hmp
  have hpre : (homeomorphUnitSphereProd (E d)) ⁻¹' A =
      (Subtype.val ⁻¹' T : Set ({0}ᶜ : Set (E d))) := by
    ext x
    have hx := congrArg Subtype.val ((homeomorphUnitSphereProd (E d)).symm_apply_apply x)
    rw [homeomorphUnitSphereProd_symm_apply_coe] at hx
    simp only [mem_preimage, hA, hT, mem_ofPred_eq]
    rw [hx]
  calc volume S = volume T := (measure_preimage_add _ _ _).symm
    _ = volume (T \ {0}) := (measure_sdiff_null (measure_singleton 0)).symm
    _ = volume (Subtype.val '' (Subtype.val ⁻¹' T : Set ({0}ᶜ : Set (E d)))) := by
        rw [Subtype.image_preimage_coe, sdiff_eq, inter_comm]
    _ = (volume.comap Subtype.val) (Subtype.val ⁻¹' T : Set ({0}ᶜ : Set (E d))) :=
        (comap_subtype_coe_apply (measurableSet_singleton _).compl _ _).symm
    _ = ((volume : Measure (E d)).toSphere.prod (Measure.volumeIoiPow (d - 1))) A := by
        rw [← hpre]
        exact hmp.measure_preimage hAm.nullMeasurableSet
    _ = ∫⁻ u, Measure.volumeIoiPow (d - 1) (Prod.mk u ⁻¹' A)
          ∂((volume : Measure (E d)).toSphere) := Measure.prod_apply hAm
    _ = _ := by
        refine lintegral_congr fun u => ?_
        have hu0 : (u : E d) ≠ 0 := ne_of_mem_sphere u.2 one_ne_zero
        have hslice : Prod.mk u ⁻¹' A = {r : Ioi (0 : ℝ) | (r : ℝ) ≤ radial S c u} := by
          ext r
          simp only [mem_preimage, hA, mem_ofPred_eq]
          constructor
          · intro h
            exact le_csSup (aux_radial_bddAbove hS c hu0) ⟨r.2.out.le, h⟩
          · intro h
            exact mem_of_le_radial hS hstar hc u r.2.out.le h
        rw [hslice, aux_volumeIoiPow_le hd (aux_radial_nonneg' S c u)]

/-- **Polar coordinates for a star body**: `V(S) = κ_d ∫ ρ_S^d dω` for compact `S` star-shaped
about `c`. Mathlib has the pieces (`measurePreserving_homeomorphUnitSphereProd`,
`volumeIoiPow_apply_Iio`, `toSphere_apply_univ`) but not this statement. Empty `S`: both sides
are `0` (`radial = sSup ∅ = 0`). -/
theorem volume_eq_kappa_mul_integral_radial_pow {d : ℕ} (hd : 1 ≤ d) (S : Set (E d)) (c : E d)
    (hS : IsCompact S) (hstar : StarConvex ℝ c S) :
    volume.real S = kappa d * ∫ u, radial S c (u : E d) ^ d ∂(omega d) := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · have h0 : ∀ u : E d, radial (∅ : Set (E d)) c u = 0 := fun u => by
      simp [radial]
    simp [h0, zero_pow (by omega : d ≠ 0)]
  have hc : c ∈ S := hstar.mem hne
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hmeas := (measurable_radial_of_isCompact hS c).pow_const d
  have hball : (volume : Measure (E d)) (ball 0 1) = ENNReal.ofReal (kappa d) := by
    rw [← Measure.addHaar_closedBall_eq_addHaar_ball, volume_closedBall_eq_kappa hd]
  have huniv : (volume : Measure (E d)).toSphere univ = ENNReal.ofReal (d * kappa d) := by
    rw [Measure.toSphere_apply_univ, finrank_euclideanSpace_fin, hball,
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have hint : ∫ u, radial S c (u : E d) ^ d ∂((volume : Measure (E d)).toSphere) =
      (∫⁻ u, ENNReal.ofReal (radial S c (u : E d) ^ d)
        ∂((volume : Measure (E d)).toSphere)).toReal :=
    integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun u => pow_nonneg (aux_radial_nonneg' S c u) d)
      hmeas.aestronglyMeasurable
  have hlin : ∫⁻ u, ENNReal.ofReal (radial S c (u : E d) ^ d / d)
        ∂((volume : Measure (E d)).toSphere) = ENNReal.ofReal (1 / d) *
      ∫⁻ u, ENNReal.ofReal (radial S c (u : E d) ^ d) ∂((volume : Measure (E d)).toSphere) := by
    rw [← lintegral_const_mul _ hmeas.ennreal_ofReal]
    refine lintegral_congr fun u => ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have hk := kappa_pos d
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  rw [Measure.real, aux_volume_eq_lintegral hd hS hstar hc, hlin, Sausage.omega,
    integral_smul_measure, hint, huniv, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  field_simp

/-! ### The polar decomposition: the radial form of `μ_i` -/

/-- `D_i` is star-shaped about `c_i` (it is convex and contains `c_i`). -/
lemma starConvex_cellPiece {d : ℕ} (C : Finset (E d)) {c : E d} (hc : c ∈ C) :
    StarConvex ℝ c (cellPiece C c) :=
  (convex_cellPiece C c).starConvex (mem_cellPiece_self C c hc)

/-- The radial function of the cell `D_i`, about its centre. -/
abbrev rho {d : ℕ} (C : Finset (E d)) (c u : E d) : ℝ := radial (cellPiece C c) c u

/-- **Polar decomposition (i)**: in a packing `ρ_i ≥ 1` everywhere (`B(c_i, 1) ⊆ D_i`). -/
theorem one_le_rho {d : ℕ} {C : Finset (E d)} (hC : IsPacking C) {c : E d} (hc : c ∈ C)
    {u : E d} (hu : ‖u‖ = 1) : 1 ≤ rho C c u := by
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  refine le_csSup (aux_radial_bddAbove (isCompact_cellPiece C c) c hu0) ⟨zero_le_one, ?_⟩
  apply closedBall_subset_cellPiece hC hc
  simp [hu]

/-- **Polar decomposition (i)**: in a packing `ρ_i = 1` on the normal cone `N_i` (for `u ∈ N_i` the nearest
point of `conv C` to `c_i + t u` is `c_i` itself, so `c_i + t u ∈ conv C ⊕ B` iff `t ≤ 1`). -/
theorem rho_eq_one_of_mem_normalCone {d : ℕ} {C : Finset (E d)} (hC : IsPacking C) {c : E d}
    (hc : c ∈ C) {u : E d} (hu : ‖u‖ = 1) (hN : u ∈ normalCone C c) : rho C c u = 1 := by
  refine le_antisymm (csSup_le ⟨0, le_rfl, by simpa using mem_cellPiece_self C c hc⟩ ?_)
    (one_le_rho hC hc hu)
  rintro t ⟨ht0, htD⟩
  by_contra hlt
  have hlt : 1 < t := lt_of_not_ge hlt
  have hn : C.Nonempty := ⟨c, hc⟩
  have hhne : (convexHull ℝ (C : Set (E d))).Nonempty :=
    ⟨c, subset_convexHull ℝ _ (by exact_mod_cast hc)⟩
  have h1 := (mem_hullBody_iff C hn _).1 htD.2
  have h2 : t ≤ infDist (c + t • u) (convexHull ℝ (C : Set (E d))) := by
    rw [le_infDist hhne]
    intro y hy
    have hin := hN y hy
    have hcs := real_inner_le_norm u (c + t • u - y)
    have hexp : ⟪u, c + t • u - y⟫ = t - ⟪u, y - c⟫ := by
      have : c + t • u - y = t • u - (y - c) := by abel
      rw [this, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu]
      ring
    rw [hexp, hu, one_mul, ← dist_eq_norm] at hcs
    linarith
  linarith

/-- **Polar decomposition (ii), first form**: `μ_i = K_d ∫ ρ_i^d dω − 2 + (2 − K_d) θ_i`. Holds for every
nonempty finite `C` (the polar formula on the compact star body `D_i`). -/
theorem mu_eq_radial {d : ℕ} (hd : 1 ≤ d) (C : Finset (E d)) {c : E d} (hc : c ∈ C) :
    mu C c = K d * (∫ u, rho C c (u : E d) ^ d ∂(omega d)) - 2 + (2 - K d) * theta C c := by
  have hk : kappa (d - 1) ≠ 0 := (kappa_pos _).ne'
  have hK : K d = kappa d / kappa (d - 1) := rfl
  unfold mu
  rw [volume_eq_kappa_mul_integral_radial_pow hd _ c (isCompact_cellPiece C c)
    (starConvex_cellPiece C hc), hK]
  field_simp
  ring

/-- The normal cone is closed (an intersection of closed half-spaces). -/
private lemma aux_isClosed_normalCone {d : ℕ} (C : Finset (E d)) (c : E d) :
    IsClosed (normalCone C c) := by
  have h : normalCone C c = ⋂ y ∈ convexHull ℝ (C : Set (E d)), {u : E d | ⟪u, y - c⟫ ≤ 0} := by
    ext u
    simp [normalCone]
  rw [h]
  exact isClosed_biInter fun y _ => isClosed_le (by fun_prop) continuous_const

private lemma aux_measurableSet_normalCone {d : ℕ} (C : Finset (E d)) (c : E d) :
    MeasurableSet {u : sphere (0 : E d) 1 | (u : E d) ∈ normalCone C c} :=
  ((aux_isClosed_normalCone C c).preimage continuous_subtype_val).measurableSet

/-- `ρ_i^d` is integrable against `ω` (bounded and measurable on a finite measure). -/
private lemma aux_integrable_rho_pow {d : ℕ} (C : Finset (E d)) (c : E d) (hc : c ∈ C) :
    Integrable (fun u : sphere (0 : E d) 1 => rho C c (u : E d) ^ d) (omega d) := by
  obtain ⟨R, hR⟩ := (isCompact_cellPiece C c).isBounded.subset_closedBall (0 : E d)
  have hmeas := (measurable_radial_of_isCompact (isCompact_cellPiece C c) c).pow_const d
  refine Integrable.of_bound hmeas.aestronglyMeasurable ((R + ‖c‖) ^ d)
    (Filter.Eventually.of_forall fun u => ?_)
  have hu1 : ‖(u : E d)‖ = 1 := norm_eq_of_mem_sphere u
  have h0 := aux_radial_nonneg' (cellPiece C c) c u
  have hle : rho C c u ≤ R + ‖c‖ := by
    refine csSup_le ⟨0, le_rfl, by simpa using mem_cellPiece_self C c hc⟩ fun t ht => ?_
    have := aux_radial_le_of_subset hR c u ht
    rwa [hu1, mul_one] at this
  rw [Real.norm_of_nonneg (pow_nonneg h0 d)]
  exact pow_le_pow_left₀ h0 hle d

/-- The common core of the second and third forms: `μ_i = K_d ∫_{∖N_i} ρ_i^d dω − 2(1 − θ_i)`. -/
private lemma aux_mu_eq_off {d : ℕ} (hd : 1 ≤ d) {C : Finset (E d)} (hC : IsPacking C)
    {c : E d} (hc : c ∈ C) :
    mu C c = K d * (∫ u in {u : sphere (0 : E d) 1 | (u : E d) ∉ normalCone C c},
      rho C c (u : E d) ^ d ∂(omega d)) - 2 * (1 - theta C c) := by
  set N := {u : sphere (0 : E d) 1 | (u : E d) ∈ normalCone C c} with hNdef
  have hN : MeasurableSet N := aux_measurableSet_normalCone C c
  have hcompl : {u : sphere (0 : E d) 1 | (u : E d) ∉ normalCone C c} = Nᶜ := rfl
  have hint := aux_integrable_rho_pow C c hc
  have hon : ∫ u in N, rho C c (u : E d) ^ d ∂(omega d) = theta C c := by
    rw [setIntegral_congr_fun hN (g := fun _ => (1 : ℝ)) fun u hu => by
      simp only
      rw [rho_eq_one_of_mem_normalCone hC hc (norm_eq_of_mem_sphere u) hu, one_pow]]
    rw [setIntegral_const, smul_eq_mul, mul_one]
    rfl
  rw [mu_eq_radial hd C hc, ← integral_add_compl hN hint, hon, hcompl]
  ring

/-- **Polar decomposition (ii), second form**: `μ_i = ∫_{S^{d−1} ∖ N_i} (K_d ρ_i^d − 2) dω` (packing). -/
theorem mu_eq_integral_off_normalCone {d : ℕ} (hd : 1 ≤ d) {C : Finset (E d)} (hC : IsPacking C)
    {c : E d} (hc : c ∈ C) :
    mu C c = ∫ u in {u : sphere (0 : E d) 1 | (u : E d) ∉ normalCone C c},
      (K d * rho C c (u : E d) ^ d - 2) ∂(omega d) := by
  set N := {u : sphere (0 : E d) 1 | (u : E d) ∈ normalCone C c} with hNdef
  have hN : MeasurableSet N := aux_measurableSet_normalCone C c
  have hcompl : {u : sphere (0 : E d) 1 | (u : E d) ∉ normalCone C c} = Nᶜ := rfl
  have hint := (aux_integrable_rho_pow C c hc).integrableOn (s := Nᶜ)
  have hu1 : (omega d).real univ = 1 := by rw [Measure.real, omega_univ hd, ENNReal.toReal_one]
  rw [aux_mu_eq_off hd hC hc, hcompl, integral_sub (hint.const_mul (K d))
    (integrable_const (2 : ℝ)), integral_const_mul, setIntegral_const, smul_eq_mul,
    measureReal_compl hN, hu1]
  unfold theta
  ring

/-- **Polar decomposition (ii), third form**: `μ_i = (1 − θ_i) K_d (E[ρ_i^d | u ∉ N_i] − T_d)`, with the
conditional expectation written out as `(∫_{∖N_i} ρ^d dω)/(1 − θ_i)`; needs `θ_i < 1`. -/
theorem mu_eq_conditional {d : ℕ} (hd : 1 ≤ d) {C : Finset (E d)} (hC : IsPacking C)
    {c : E d} (hc : c ∈ C) (hθ : theta C c < 1) :
    mu C c = (1 - theta C c) * K d *
      ((∫ u in {u : sphere (0 : E d) 1 | (u : E d) ∉ normalCone C c},
        rho C c (u : E d) ^ d ∂(omega d)) / (1 - theta C c) - T d) := by
  have hθ' : 1 - theta C c ≠ 0 := by linarith
  have hT : K d * T d = 2 := by unfold T; have := K_pos d; field_simp
  rw [aux_mu_eq_off hd hC hc]
  field_simp
  linear_combination (1 - theta C c) * hT

/-- **Polar decomposition, last clause**: `E[ρ_i^d] ≥ T_d` implies `μ_i ≥ 0` at every `θ_i` (uses
`K_d ≤ 2` and `θ_i ≥ 0`). -/
theorem mu_nonneg_of_integral_ge {d : ℕ} (hd : 1 ≤ d) (C : Finset (E d)) {c : E d} (hc : c ∈ C)
    (h : T d ≤ ∫ u, rho C c (u : E d) ^ d ∂(omega d)) : 0 ≤ mu C c := by
  rw [mu_eq_radial hd C hc]
  have hK := K_pos d
  have hK2 := K_le_two d
  have hθ : 0 ≤ theta C c := measureReal_nonneg
  have hT : K d * T d = 2 := by unfold T; field_simp
  nlinarith [mul_le_mul_of_nonneg_left h hK.le]

end Sausage
