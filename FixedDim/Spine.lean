module

public import SausageLean.Peel
public import SausageLean.HighArity
public import SausageLean.Capsule
public import SausageLean.Small.List
public import SausageLean.DeepHull
public import SausageLean.AllD.Psi
public import SausageLean.AllD.PairAcuteClosed
public import SausageLean.AllD.DPDefs
public import SausageLean.Cert1D.Gamma3Gen
public import Dim

@[expose] public section

/-!
# The sausage conjecture at the fixed dimension `D`

The full formalization (not yet public) proves the sausage inequality and its equality case for
every `d ≥ 5`, dispatching over `d` through modules that import the certificate families of every
dimension. This module repeats that dispatch with `d = D` fixed (`Dim.lean`), so that its import
closure contains the certificates of dimension `D` and no others. It is written for every `D ≥ 8`
(`eight_le_D`); the dimension enters only through the certificates of `Dim.lean`:

* the triple-arity certificate `triple_cert`, with `Cert1D.triple_rung_of_F`;
* the low-range `Φ` certificate `phi_cert`;
* the middle-range DP certificates `dp_cleared`, one row for each arity `k ∈ [4, m*_D − 1]`
  (`mem_dp_ks`; `m*_d` is the table of `Kernel.lean` for `d ≤ 22` and `d + 1` for `d ≥ 23`);
* the near part by `near_part_nonneg_of_eight` (valid for `d ≥ 8`), so the `d = 5` near part
  (`NearPartFive`) is not a hypothesis here.

Every other step is a lemma of this repository, called unchanged. The theorems below that are not
certificate calls are copies of proofs in the full formalization's assembly and dispatch modules,
specialised to `d = D` only where a certificate or the `d = 5` near part enters; they are copied,
not imported, because those modules import the certificates of every dimension. "Copy of `X`"
names the original declaration there.
-/

open MeasureTheory Metric Set InnerProductGeometry
open scoped RealInnerProductSpace Real

noncomputable section

namespace Sausage.FixedDim

/-- The spine needs `d ≥ 8`: for the pair rung, the near part and the far part. -/
theorem eight_le_D : 8 ≤ D := by decide

theorem eight_le {d : ℕ} (hd : d = D) : 8 ≤ d := hd ▸ eight_le_D

/-- Every arity `k ∈ [4, m*_D − 1]` has a kernel-checked DP row. -/
theorem mem_dp_ks {k : ℕ} (hk : 4 ≤ k) (hk' : k ≤ mstar D - 1) : k ∈ dp_ks := by
  have h : ∀ j, j < mstar D → 4 ≤ j → j ∈ dp_ks := by decide
  exact h k (by have := five_le_mstar D; omega) hk

/-! ### Copies from `Small/ListKey.lean` -/

/-- Copy of `Sausage.Mnear_pos_of_integral_ge`. -/
theorem Mnear_pos_of_integral_ge {d : ℕ} (Ecode : Finset (E d)) {L ε : ℝ} (hε : 0 < ε)
    (hint : (1 + ε) * T d ≤ ∫ u, wKernel d L (alphaE Ecode (u : E d)) ∂(omega d)) :
    0 < Mnear d Ecode L := by
  have hK := K_pos d
  have hKT : K d * T d = 2 := by unfold T; field_simp
  have hK2 := K_le_two d
  have hθ : 0 ≤ thetaCode Ecode := by unfold thetaCode; exact measureReal_nonneg
  have h1 : K d * ((1 + ε) * T d) = 2 * (1 + ε) := by
    rw [show K d * ((1 + ε) * T d) = (1 + ε) * (K d * T d) by ring, hKT]; ring
  have h2 := mul_le_mul_of_nonneg_left hint hK.le
  rw [h1] at h2
  have h3 : 0 ≤ (2 - K d) * thetaCode Ecode := mul_nonneg (by linarith) hθ
  unfold Mnear
  linarith

/-- Copy of `Sausage.listL_nearClaimants`. -/
theorem listL_nearClaimants {d : ℕ} (C : Finset (E d)) (c : E d) (hk : 0 < nearArity C c) :
    listL c (nearClaimants C c) = Lmin C c := by
  classical
  have hne : (nearClaimants C c).Nonempty := Finset.card_pos.1 hk
  have hneC : (claimants C c).Nonempty := hne.mono (nearClaimants_subset C c)
  refine le_antisymm ?_ ?_
  · obtain ⟨b, hb, hbeq⟩ := exists_listL_eq (c := c) hneC
    have hbn : b ∈ nearClaimants C c :=
      Finset.mem_filter.2 ⟨hb, by rw [hbeq]; exact Lmin_lt_of_nearArity_pos C c hk⟩
    rw [Lmin_eq_listL, ← hbeq]
    exact listL_le hbn
  · exact le_listL hne fun b hb =>
      csInf_le (Finset.bddBelow _)
        (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_filter.1 hb).1))

/-- The `d ≥ 5` branch of `Sausage.tau_lt_two_div_sqrt_three`. -/
theorem tau_lt_two_div_sqrt_three {d : ℕ} (hd : 5 ≤ d) : tau d < 2 / Real.sqrt 3 := by
  linarith [tau_sub_one_le hd, two_div_sqrt_three_sub_one_gt]

/-- Copy of `Sausage.isAdmissibleList_nearClaimants`, at `d ≥ 5`. -/
theorem isAdmissibleList_nearClaimants {d : ℕ} (hd : 5 ≤ d) {C : Finset (E d)}
    (hC : IsPacking C) {c : E d} (hc : c ∈ C) (hlt : hDepth C c < tau d)
    (hk : 0 < nearArity C c) : IsAdmissibleList c (nearClaimants C c) := by
  classical
  have hmem : ∀ b ∈ nearClaimants C c, b ∈ C ∧ b ≠ c ∧ dist b c < 2 * Real.sqrt 2 :=
    fun b hb => ⟨claimants_subset C c (Finset.mem_filter.1 hb).1,
      (Finset.mem_filter.1 (Finset.mem_filter.1 hb).1).2.2.1, (Finset.mem_filter.1 hb).2⟩
  refine ⟨fun b hb => hC b (hmem b hb).1 c hc (hmem b hb).2.1, fun b hb => (hmem b hb).2.2,
    fun b hb b' hb' hne => hC b (hmem b hb).1 b' (hmem b' hb').1 hne, Or.inr ?_⟩
  rw [listL_nearClaimants C c hk]
  have hne : (claimants C c).Nonempty := (Finset.card_pos.1 hk).mono (nearClaimants_subset C c)
  have hL : 0 < Lmin C c := by linarith [two_le_Lmin hC hc hne]
  have h1 := zeta_nearCode_le C c
  have h2 := zetaCell_lt_zetaK_of_hDepth_lt C c hL hlt
  have h3 : zetaK d (Lmin C c) < tHole (Lmin C c) := by
    unfold zetaK tHole
    apply div_lt_div_of_pos_right _ hL
    linarith [tau_lt_two_div_sqrt_three hd]
  exact (h1.trans_lt (h2.trans h3)).le

/-- Copy of `Sausage.mu_ge_Mcap_near`. -/
theorem mu_ge_Mcap_near {d : ℕ} (hd : 3 ≤ d) (hΨ : ∀ x ∈ Icc (0 : ℝ) (π / 2), 0 ≤ Psi1 d x)
    {C : Finset (E d)} (hC : IsPacking C) {c : E d} (hc : c ∈ C) :
    Mcap d c (nearClaimants C c) ≤ mu C c :=
  (reduction_to_near hd hΨ hC hc).2.1.trans (reduction_to_near hd hΨ hC hc).2.2

/-! ### The rungs at `d = D` (copies from `AllD/Dispatch.lean`) -/

/-- Copy of `AllD.Psi1_nonneg` (nonnegativity of `Ψ_d`, with `Ψ_d(π/2) = 0`). -/
theorem Psi1_nonneg {d : ℕ} (hd : 3 ≤ d) : ∀ x ∈ Icc (0 : ℝ) (π / 2), 0 ≤ Psi1 d x := by
  intro x hx
  rcases hx.2.lt_or_eq with h | h
  · exact (AllD.Psi1_pos_aux hd x ⟨hx.1, h⟩).le
  · rw [h, Psi1_half_pi]

/-- `AllD.pair_rung` at `d = D`: the acute half is the closed-form pair bound (`d ≥ 8`). -/
theorem pair_rung {d : ℕ} (hd : d = D) {η η' : E d} (hη : ‖η‖ = 1) (hη' : ‖η'‖ = 1)
    (_hne : η ≠ η') (h1 : gamma0 ≤ angle η η') {L : ℝ} (hL : 2 ≤ L) :
    0 ≤ Mnear d {η, η'} L := by
  have h8 := eight_le hd
  refine le_trans ?_ (Mnear_mono_L _ (by norm_num) hL)
  rcases le_or_gt (angle η η') (π / 2) with h2 | h2
  · exact (AllD.pair_rung_acute_of_eight_aux (by omega) hη hη' h1 h2).le
  · rw [pair_rung_closed (by omega) hη hη' h2.le]
    exact gamma2Closed_nonneg (by omega) h2.le (angle_le_pi _ _)

/-- `AllD.pair_rung_pos` at `d = D`. -/
theorem pair_rung_pos {d : ℕ} (hd : d = D) {η η' : E d} (hη : ‖η‖ = 1) (hη' : ‖η'‖ = 1)
    (_hne : η ≠ η') (h1 : gamma0 ≤ angle η η') {L : ℝ} (hL : 2 ≤ L)
    (hθ : 0 < thetaCode {η, η'}) : 0 < Mnear d {η, η'} L := by
  have h8 := eight_le hd
  refine lt_of_lt_of_le ?_ (Mnear_mono_L _ (by norm_num) hL)
  rcases le_or_gt (angle η η') (π / 2) with h2 | h2
  · exact AllD.pair_rung_acute_of_eight_aux (by omega) hη hη' h1 h2
  · have hlt : angle η η' < π := by
      rcases (angle_le_pi η η').lt_or_eq with h | h
      · exact h
      · rw [thetaCode_pair_eq_zero_of_antipodal hη hη' h] at hθ
        exact absurd hθ (lt_irrefl _)
    rw [pair_rung_closed (by omega) hη hη' h2.le]
    exact gamma2Closed_pos (by omega) h2.le hlt

/-- `AllD.triple_rung` at `d = D`: the triple-arity certificate `triple_cert`. -/
theorem triple_rung {d : ℕ} (hd : d = D) (Ecode : Finset (E d)) (hcard : Ecode.card = 3)
    (hE : ∀ η ∈ Ecode, ‖η‖ = 1) (hsep : Separated Ecode gamma0) : 0 < Mnear d Ecode 2 := by
  have h8 := eight_le hd
  subst hd
  exact Cert1D.triple_rung_of_F (by omega) triple_cert Ecode hcard hE hsep

/-- Copy of `AllD.key_proposition_le_three` at `d = D` (the key proposition for `k ≤ 3`). -/
theorem key_proposition_le_three {d : ℕ} (hd : d = D) (Ecode : Finset (E d))
    (hk : Ecode.card ≤ 3) (hE : ∀ η ∈ Ecode, ‖η‖ = 1) (hsep : Separated Ecode gamma0)
    {L : ℝ} (hL : 2 ≤ L) : 0 ≤ Mnear d Ecode L := by
  have h8 := eight_le hd
  interval_cases hc : Ecode.card
  · rw [Finset.card_eq_zero.1 hc]; exact (Mnear_empty (by omega) L).ge
  · obtain ⟨η, rfl⟩ := Finset.card_eq_one.1 hc
    exact Mnear_singleton_nonneg (by omega) (hE η (Finset.mem_singleton_self _)) hL
  · obtain ⟨η, η', hne, rfl⟩ := Finset.card_eq_two.1 hc
    exact pair_rung hd (hE η (by simp)) (hE η' (by simp)) hne
      (hsep η (by simp) η' (by simp) hne) hL
  · exact (triple_rung hd Ecode hc hE hsep).le.trans (Mnear_mono_L _ (by norm_num) hL)

/-- Copy of `AllD.key_proposition_pos_le_three` at `d = D`. -/
theorem key_proposition_pos_le_three {d : ℕ} (hd : d = D) (Ecode : Finset (E d))
    (hk2 : 2 ≤ Ecode.card) (hk : Ecode.card ≤ 3) (hE : ∀ η ∈ Ecode, ‖η‖ = 1)
    (hsep : Separated Ecode gamma0) {L : ℝ} (hL : 2 ≤ L) (hθ : 0 < thetaCode Ecode) :
    0 < Mnear d Ecode L := by
  have h8 := eight_le hd
  interval_cases hc : Ecode.card
  · obtain ⟨η, η', hne, rfl⟩ := Finset.card_eq_two.1 hc
    exact pair_rung_pos hd (hE η (by simp)) (hE η' (by simp)) hne
      (hsep η (by simp) η' (by simp) hne) hL hθ
  · exact (triple_rung hd Ecode hc hE hsep).trans_le (Mnear_mono_L _ (by norm_num) hL)

/-- `AllD.Phi_pos` at `d = D`: the low-range `Φ` certificate `phi_cert`. -/
theorem Phi_pos {d : ℕ} (hd : d = D) {R : ℝ} (h1 : Real.arccos (tHole 2) ≤ R)
    (h2 : R ≤ Rmax d (mstar d) gamma0) : 0 < Phi d R := by
  subst hd
  exact phi_cert h1 h2

/-- The near part at `d = D`, by the near-part bound valid for `d ≥ 8`. -/
theorem near_part_nonneg {d : ℕ} (hd : d = D) {C : Finset (E d)} (hC : IsPacking C)
    {c : E d} (hc : c ∈ C) {b : E d} (hb : b ∈ claimants C c) : 0 ≤ nearIntegral d C c b :=
  near_part_nonneg_of_eight (eight_le hd) hC hc hb

/-- Copy of `Sausage.deephull_nonneg` at `d = D`, with the near part for
`d ≥ 8` in place of the `d = 5` hypothesis. -/
theorem deephull_nonneg {d : ℕ} (hd : d = D) {C : Finset (E d)}
    (hC : IsPacking C) {c : E d} (hc : c ∈ C) (h : DeepHull C c) : 0 ≤ mu C c := by
  have h8 := eight_le hd
  have hsplit := nearfar_split (by omega) hC hc
  have hnear : 0 ≤ ∑ b ∈ claimants C c, (dist b c / 2 / d) * nearIntegral d C c b :=
    Finset.sum_nonneg fun b hb =>
      mul_nonneg (by positivity) (near_part_nonneg hd hC hc hb)
  have hfar : 0 ≤ ∫ u, chi d (hDepth C c) (alphaE (claimantDirs C c) (u : E d)) ∂(omega d) :=
    integral_nonneg fun u => chi_nonneg_of_deep (by omega) h _
  have hκ := kappa_pos d
  have : 0 ≤ kappa d * ((∫ u, rho C c (u : E d) ^ d ∂(omega d)) - T d) := by
    nlinarith [mul_nonneg hκ.le hfar]
  exact mu_nonneg_of_integral_ge (by omega) C hc (by nlinarith)

/-- Copy of `AllD.high_arity` at `d = D`. -/
theorem high_arity {d : ℕ} (hd : d = D) {C : Finset (E d)}
    (hC : IsPacking C) {c : E d} (hc : c ∈ C) (hh : hDepth C c < tau d)
    (hk : mstar d ≤ nearArity C c) :
    0 < Phi d (Rlevy d (claimantDirs C c)) ∧
      T d + Phi d (Rlevy d (claimantDirs C c)) ≤ ∫ u, rho C c (u : E d) ^ d ∂(omega d) := by
  have h8 := eight_le hd
  classical
  have hd2 : 2 ≤ d := by omega
  have hd1 : 1 ≤ d := by omega
  have hkpos : 0 < nearArity C c :=
    lt_of_lt_of_le (by have := five_le_mstar d; omega) hk
  have hnear_ne : (nearClaimants C c).Nonempty := Finset.card_pos.1 hkpos
  have hne : (claimants C c).Nonempty := hnear_ne.mono (nearClaimants_subset C c)
  have hL2 : 2 ≤ Lmin C c := two_le_Lmin hC hc hne
  have hL : 0 < Lmin C c := by linarith
  obtain ⟨-, hz1, hz2⟩ := hole_chain (by omega) C c hL hh
  have hζ : zetaCell C c ≤ tHole 2 := (hz1.trans hz2).le.trans (tHole_anti two_pos hL2)
  have ht0 : 0 ≤ tHole 2 := by
    unfold tHole; have := two_div_sqrt_three_sub_one_gt; positivity
  obtain ⟨u, hu, hut⟩ := (zeta_le_iff hd1 (claimantDirs C c) (by linarith)).1 hζ
  have hhole : ∀ η ∈ claimantDirs C c, Real.arccos (tHole 2) ≤ angle u η := by
    intro η hη
    rw [angle, hu, norm_claimantDirs_eq_one C c η hη, mul_one, div_one]
    exact Real.arccos_le_arccos (hut η hη)
  have hRlo : Real.arccos (tHole 2) ≤ Rlevy d (claimantDirs C c) :=
    Rlevy_ge_of_hole hd2 _ hu arccos_tHole_two_gt.le (Real.arccos_le_pi _) hhole
  have hRhi : Rlevy d (claimantDirs C c) ≤ Rmax d (mstar d) gamma0 := by
    have hanti := Rlevy_anti (d := d) (nearCode_subset_claimantDirs C c)
    have hEne : (nearCode C c).Nonempty := Finset.card_pos.1 (by rw [card_nearCode]; exact hkpos)
    refine hanti.trans ?_
    refine (aux_highar_Rlevy_le_Rmax_repaired hd2 (nearCode C c) hEne (norm_nearCode_eq_one C c)
      gamma0_pos gamma0_le_half_pi (separated_nearCode hC hc)
      (arccos_tHole_two_gt.trans_le (hRlo.trans hanti))).trans ?_
    rw [card_nearCode]
    exact Rmax_anti d hk gamma0_pos.le
  have hΦ := Phi_pos hd hRlo hRhi
  refine ⟨hΦ, ?_⟩
  have hsplit := nearfar_split hd2 hC hc
  have hnear : 0 ≤ ∑ b ∈ claimants C c, (dist b c / 2 / d) * nearIntegral d C c b :=
    Finset.sum_nonneg fun b hb =>
      mul_nonneg (by positivity) (near_part_nonneg hd hC hc hb)
  have hchi : ∫ u, chi d 1 (alphaE (claimantDirs C c) (u : E d)) ∂(omega d) ≤
      ∫ u, chi d (hDepth C c) (alphaE (claimantDirs C c) (u : E d)) ∂(omega d) :=
    integral_mono (integrable_chi 1 _) (integrable_chi _ _) fun u => chi_one_le_chi d _ _
  have hXne : (claimantDirs C c).Nonempty := hnear_ne.mono (nearClaimants_subset C c) |>.image _
  have hlevy := levy_comparison hd2 (claimantDirs C c) hXne (norm_claimantDirs_eq_one C c)
  have hκ := kappa_pos d
  have key : kappa d * Phi d (Rlevy d (claimantDirs C c)) ≤
      kappa d * ((∫ u, rho C c (u : E d) ^ d ∂(omega d)) - T d) := by
    nlinarith [mul_le_mul_of_nonneg_left (hlevy.trans hchi) hκ.le]
  have := le_of_mul_le_mul_left key hκ
  linarith

/-- Copy of `AllD.high_arity_mu_pos` at `d = D`. -/
theorem high_arity_mu_pos {d : ℕ} (hd : d = D) {C : Finset (E d)}
    (hC : IsPacking C) {c : E d} (hc : c ∈ C) (hh : hDepth C c < tau d)
    (hk : mstar d ≤ nearArity C c) :
    0 < mu C c := by
  have h8 := eight_le hd
  obtain ⟨hΦ, hint⟩ := high_arity hd hC hc hh hk
  rw [mu_eq_radial (by omega) C hc]
  have hK := K_pos d
  have hK2 := K_le_two d
  have hθ : 0 ≤ theta C c := measureReal_nonneg
  have hT : K d * T d = 2 := by unfold T; field_simp
  nlinarith [mul_le_mul_of_nonneg_left hint hK.le, mul_pos hK hΦ,
    mul_nonneg (sub_nonneg.2 hK2) hθ]

/-- Copy of `AllD.Mcap_pos_of_Mnear_two_pos` (the comparison of `Mnear` and `Mcap` at `L = 2`). -/
theorem Mcap_pos_of_Mnear_two_pos {d : ℕ} (hd : 1 ≤ d) {c : E d} {Q : Finset (E d)}
    (hQ : IsAdmissibleList c Q) (hne : Q.Nonempty) (h : 0 < Mnear d (dirs c Q) 2) :
    0 < Mcap d c Q :=
  h.trans_le (Mnear_le_Mcap_of_le hd c Q (fun b hb => hQ.ne_center hb) (by norm_num)
    fun b hb => (hQ.two_le_listL hne).trans (listL_le hb))

/-- `AllD.dp_bounds_mid` at `d = D`: the kernel-checked rows `k ∈ [4, m*_D − 1]`
(`dp_cleared`). -/
theorem dp_bounds {d k : ℕ} (hd : d = D) (hk : 4 ≤ k) (hk' : k ≤ mstar d - 1)
    (Ecode : Finset (E d)) (hcard : Ecode.card = k) (hE : ∀ η ∈ Ecode, ‖η‖ = 1)
    (hsep : Separated Ecode gamma0) (hζ : zeta Ecode ≤ tHole 2) :
    (1 + AllD.epsDPfloor) * T d ≤ ∫ u, wKernel d 2 (alphaE Ecode (u : E d)) ∂(omega d) := by
  subst hd
  exact dp_cleared (mem_dp_ks hk hk') Ecode hcard hE hsep hζ

/-- Copy of `AllD.ladder_rung_of_eight` at `d = D` (the key proposition on `4 ≤ k ≤ m*_d − 1`). -/
theorem ladder_rung_list {d : ℕ} (hd : d = D) (c : E d) (Q : Finset (E d))
    (hQ : IsAdmissibleList c Q) (hk : 4 ≤ Q.card) (hk' : Q.card ≤ mstar d - 1) :
    0 < Mcap d c Q := by
  have h8 := eight_le hd
  have hne : Q.Nonempty := Finset.card_pos.1 (by omega)
  have hL2 := hQ.two_le_listL hne
  exact Mcap_pos_of_Mnear_two_pos (by omega) hQ hne
    (Mnear_pos_of_integral_ge _ AllD.epsDPfloor_pos
      (dp_bounds hd hk hk' _ (card_dirs_of_admissible hQ)
        (norm_dir_of_admissible hQ) (separated_dirs_of_admissible hQ)
        ((hQ.hole_of_nonempty hne).trans (tHole_anti two_pos hL2))))

/-! ### Copies from `Assembly.lean` -/

/-- Copy of `Sausage.collinear_of_numClaimants_le_one`. -/
theorem collinear_of_numClaimants_le_one {d : ℕ} (hd : 1 ≤ d) (C : Finset (E d)) {c : E d}
    (hc : c ∈ C) (hm : numClaimants C c ≤ 1) : Collinear ℝ (C : Set (E d)) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hm with h0 | h1
  · have h := (numClaimants_eq_zero_iff hd C hc).1 h0
    obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h
    rw [ha, Finset.coe_singleton]
    exact collinear_singleton ℝ a
  · obtain ⟨η, -, hη⟩ := collinear_ray_of_numClaimants_eq_one C hc h1
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨c, η, fun b hb => ?_⟩
    obtain ⟨t, -, rfl⟩ := hη b (Finset.mem_coe.1 hb)
    exact ⟨t, by rw [vadd_eq_add, add_comm]⟩

/-- Copy of `Sausage.collinear_of_nearArity_le_one`. -/
theorem collinear_of_nearArity_le_one {d : ℕ} (hd : 1 ≤ d) (C : Finset (E d)) {c : E d}
    (hc : c ∈ C) (hfar : farClaimants C c = ∅) (hk : nearArity C c ≤ 1) :
    Collinear ℝ (C : Set (E d)) := by
  rcases card_eq_one_or_ray_of_nearArity_le_one hd C hc hfar hk with h | ⟨η, -, hη⟩
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h
    rw [ha, Finset.coe_singleton]
    exact collinear_singleton ℝ a
  · rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨c, η, fun b hb => ?_⟩
    obtain ⟨t, -, rfl⟩ := hη b (Finset.mem_coe.1 hb)
    exact ⟨t, by rw [vadd_eq_add, add_comm]⟩

/-- Copy of `Sausage.hDepth_lt_of_theta_pos`. -/
theorem hDepth_lt_of_theta_pos {d : ℕ} (hd : 2 ≤ d) (C : Finset (E d)) {c : E d} (hc : c ∈ C)
    (hθ : 0 < theta C c) : hDepth C c < tau d := by
  classical
  have hne : {u : sphere (0 : E d) 1 | (u : E d) ∈ normalCone C c}.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    unfold theta at hθ
    rw [h] at hθ
    simp at hθ
  obtain ⟨u, hu⟩ := hne
  have hu1 : ‖(u : E d)‖ = 1 := norm_eq_of_mem_sphere u
  rw [normalCone_eq_claimants C hc] at hu
  have hζ : zetaCell C c ≤ 0 := by
    unfold zetaCell
    rw [zeta_le_iff (by omega) _ (by norm_num)]
    refine ⟨u, hu1, fun η hη => ?_⟩
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hη
    have hbc : b ≠ c := (Finset.mem_filter.1 hb).2.2.1
    have := hu b hb
    rw [dir, real_inner_smul_right]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) this
  have hL : 0 ≤ Lmin C c := Lmin_nonneg C c
  have hτ := one_lt_tau hd
  unfold hDepth
  nlinarith [mul_nonneg hL (neg_nonneg.2 hζ)]

/-- Copy of `Sausage.numClaimants_eq_nearArity_add`. -/
theorem numClaimants_eq_nearArity_add {d : ℕ} (C : Finset (E d)) (c : E d) :
    numClaimants C c = nearArity C c + (farClaimants C c).card := by
  classical
  unfold numClaimants nearArity
  rw [← (nearClaimants_disjUnion_farClaimants C c).1,
    Finset.card_union_of_disjoint (nearClaimants_disjUnion_farClaimants C c).2]

/-- Copy of `Sausage.exists_theta_pos` (`Σθ_i = 1`). -/
theorem exists_theta_pos {d : ℕ} (hd : 1 ≤ d) (C : Finset (E d)) (hn : C.Nonempty) :
    ∃ c ∈ C, 0 < theta C c := by
  by_contra h
  push Not at h
  have h1 := sum_theta hd C hn
  have h2 : ∑ c ∈ C, theta C c ≤ 0 := Finset.sum_nonpos h
  linarith

/-- Copy of `Sausage.mu_nonneg_of_not_collinear` at `d = D`. -/
theorem mu_nonneg_of_not_collinear {d : ℕ} (hd : d = D) {C : Finset (E d)}
    (hC : IsPacking C) (hcol : ¬ Collinear ℝ (C : Set (E d))) {c : E d} (hc : c ∈ C) :
    0 ≤ mu C c := by
  have h8 := eight_le hd
  classical
  have hΨ := Psi1_nonneg (by omega : 3 ≤ d)
  rcases le_or_gt (tau d) (hDepth C c) with hdeep | hlt
  · exact deephull_nonneg hd hC hc hdeep
  rcases le_or_gt (mstar d) (nearArity C c) with hk | hk
  · exact (high_arity_mu_pos hd hC hc hlt hk).le
  rcases Nat.lt_or_ge (nearArity C c) 2 with hk1 | hk2
  · have hfar : farClaimants C c ≠ ∅ := fun h =>
      hcol (collinear_of_nearArity_le_one (by omega) C hc h (by omega))
    have hne : (claimants C c).Nonempty :=
      (Finset.nonempty_iff_ne_empty.2 hfar).mono (farClaimants_subset C c)
    refine le_trans ?_ (mu_ge_Mnear (by omega) hΨ hC hc)
    rcases Nat.lt_or_ge (nearArity C c) 1 with h0 | h1
    · have : nearCode C c = ∅ := by
        rw [← Finset.card_eq_zero, card_nearCode]; omega
      rw [this]; exact (Mnear_empty (by omega) _).ge
    · have hk1' : nearArity C c = 1 := by omega
      obtain ⟨y, hy⟩ := Finset.card_eq_one.1 hk1'
      have hcode : nearCode C c = {dir c y} := by
        unfold nearCode; rw [hy, Finset.image_singleton]
      have hycl : y ∈ claimants C c := by
        have : y ∈ nearClaimants C c := by rw [hy]; exact Finset.mem_singleton_self _
        exact (Finset.mem_filter.1 this).1
      have hyc : y ≠ c := (Finset.mem_filter.1 hycl).2.2.1
      rw [hcode]
      exact Mnear_singleton_nonneg (by omega) (norm_dir hyc) (two_le_Lmin hC hc hne)
  · have hne : (claimants C c).Nonempty :=
      (Finset.card_pos.1 (by omega : 0 < nearArity C c)).mono (nearClaimants_subset C c)
    have hL2 := two_le_Lmin hC hc hne
    rcases Nat.lt_or_ge (nearArity C c) 4 with hk3 | hk4
    · refine le_trans ?_ (mu_ge_Mnear (by omega) hΨ hC hc)
      exact key_proposition_le_three hd (nearCode C c) (by rw [card_nearCode]; omega)
        (norm_nearCode_eq_one C c) (separated_nearCode hC hc) hL2
    · refine le_trans ?_ (mu_ge_Mcap_near (by omega) hΨ hC hc)
      have hk' : (nearClaimants C c).card ≤ mstar d - 1 := by unfold nearArity at hk; omega
      exact (ladder_rung_list hd c _
        (isAdmissibleList_nearClaimants (by omega) hC hc hlt (by omega)) hk4 hk').le

/-- Copy of `Sausage.vertex_rigid` at `d = D`. -/
theorem vertex_rigid {d : ℕ} (hd : d = D) {C : Finset (E d)}
    (hC : IsPacking C) {c : E d} (hc : c ∈ C) (hθ : 0 < theta C c)
    (hm : 2 ≤ numClaimants C c) : 0 < mu C c := by
  have h8 := eight_le hd
  classical
  have hΨ := Psi1_nonneg (by omega : 3 ≤ d)
  have hΨ' := AllD.Psi1_pos_aux (by omega : 3 ≤ d)
  have hlt := hDepth_lt_of_theta_pos (by omega) C hc hθ
  rcases le_or_gt (mstar d) (nearArity C c) with hk | hk
  · exact high_arity_mu_pos hd hC hc hlt hk
  rcases Nat.lt_or_ge (nearArity C c) 2 with hk1 | hk2
  · have hcard := numClaimants_eq_nearArity_add C c
    have hfar : (farClaimants C c).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h
      rw [h, Finset.card_empty] at hcard
      omega
    rcases Nat.lt_or_ge (nearArity C c) 1 with h0 | h1
    · exact mu_pos_of_nearArity_zero (by omega) hΨ hΨ' hC hc (by omega)
        (hfar.mono (farClaimants_subset C c))
    · exact mu_pos_of_nearArity_one_far (by omega) hΨ hΨ' hC hc (by omega) hfar
  · have hne : (claimants C c).Nonempty :=
      (Finset.card_pos.1 (by omega : 0 < nearArity C c)).mono (nearClaimants_subset C c)
    rcases Nat.lt_or_ge (nearArity C c) 4 with hk3 | hk4
    · refine lt_of_lt_of_le ?_ (mu_ge_Mnear (by omega) hΨ hC hc)
      exact key_proposition_pos_le_three hd (nearCode C c) (by rw [card_nearCode]; omega)
        (by rw [card_nearCode]; omega) (norm_nearCode_eq_one C c) (separated_nearCode hC hc)
        (two_le_Lmin hC hc hne) (thetaCode_nearCode_pos C hc hθ)
    · refine lt_of_lt_of_le ?_ (mu_ge_Mcap_near (by omega) hΨ hC hc)
      have hk' : (nearClaimants C c).card ≤ mstar d - 1 := by unfold nearArity at hk; omega
      exact ladder_rung_list hd c _
        (isAdmissibleList_nearClaimants (by omega) hC hc hlt (by omega)) hk4 hk'

/-- **The sausage inequality at `d = D`.** -/
theorem sausage_inequality {d : ℕ} (hd : d = D) (C : Finset (E d))
    (hC : IsPacking C) (hn : C.Nonempty) : sausageBound d C.card ≤ volume.real (hullBody C) := by
  have h8 := eight_le hd
  by_cases hcol : Collinear ℝ (C : Set (E d))
  · exact (sausage_of_collinear (by omega) hC hn hcol).1
  · exact sausage_inequality_of_mu_nonneg (by omega) C hn
      fun c hc => mu_nonneg_of_not_collinear hd hC hcol hc

/-- **The equality case at `d = D`.** -/
theorem sausage_equality_iff {d : ℕ} (hd : d = D) (C : Finset (E d))
    (hC : IsPacking C) (hn : C.Nonempty) :
    volume.real (hullBody C) = sausageBound d C.card ↔ IsSausage C := by
  have h8 := eight_le hd
  by_cases hcol : Collinear ℝ (C : Set (E d))
  · exact (sausage_of_collinear (by omega) hC hn hcol).2
  · constructor
    · intro heq
      exfalso
      have hμ := (equality_iff_mu_eq_zero (by omega) C hn
        fun c hc => mu_nonneg_of_not_collinear hd hC hcol hc).1 heq
      obtain ⟨c, hc, hθ⟩ := exists_theta_pos (by omega) C hn
      rcases le_or_gt (numClaimants C c) 1 with hm | hm
      · exact hcol (collinear_of_numClaimants_le_one (by omega) C hc hm)
      · have := vertex_rigid hd hC hc hθ hm
        rw [hμ c hc] at this
        exact lt_irrefl _ this
    · intro hS
      exact volume_hullBody_of_isSausage (by omega) hn hS

end Sausage.FixedDim
