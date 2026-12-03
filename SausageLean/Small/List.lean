module

public import SausageLean.KeyProp

@[expose] public section

/-!
# Admissible lists and the list-level functional `𝔐(Q)`

The paper's Key Proposition is stated on
**admissible lists** `Q` — finite sets of vectors `y` with `2 ≤ ‖y‖ < 2√2`, pairwise
`‖y − y′‖ ≥ 2`, and `ζ(E_Q) ≤ t(L_Q)` unless `Q = ∅` — and on the list-level
functional `𝔐(Q)`,
in which every wall sits at its own distance `‖y‖/2`. In Lean a list is a `Finset` of centres
`b` about the cell's centre `c` (`y = b − c`), and `𝔐(Q)` is `Mcap d c Q` (`Kernel.lean`),
an identification checked here only through `Mnear_le_Mcap_of_le` (the comparison
`𝔐(Q) ≥ 𝔐(E_Q, L)`) and the two monotonicities Peel proves on it.

This file holds the list-level objects and facts the list form of the argument needs:

* `listL c Q` — `L_Q = min_{y ∈ Q} ‖y‖`, the same `sInf` shape as `Lmin`;
* `IsAdmissibleList c Q` — the paper's definition of an admissible list, verbatim;
* `norm_dir_of_admissible`, `card_dirs_of_admissible`, `separated_dirs_of_admissible` — the
  direction code `E_Q = dirs c Q` has unit points, exactly `|Q|` of them, pairwise at angle
  `≥ γ₀` (the separation of near claimants);
* `Mnear_le_Mcap_of_le` — **the comparison**: `𝔐(Q) ≥ 𝔐(E_Q, L)` for
  `0 ≤ L ≤ L_Q`, for any list of centres `≠ c`. `Peel.lean`'s `Mcap_near_ge_Mnear` is the
  instance `Q = 𝒴_i^<`, `L = L_min`; its proof uses nothing else about near claimants, so it
  is reproduced here on a general list (Peel's helpers are private; the copies are marked).
-/

open MeasureTheory Metric Set InnerProductGeometry
open scoped RealInnerProductSpace Real

noncomputable section

namespace Sausage

/-! ### `L_Q` and admissibility -/

/-- `L_Q = min_{y ∈ Q} ‖y‖` of a list of centres about `c`, as the `sInf`
of a finite set of reals — the shape of `Lmin` (`Claimants.lean`), so that
`Lmin C c = listL c (claimants C c)` by `rfl`. Junk `0` on the empty list. -/
def listL {d : ℕ} (c : E d) (Q : Finset (E d)) : ℝ :=
  sInf ((Q.image (fun b => dist b c) : Finset ℝ) : Set ℝ)

theorem Lmin_eq_listL {d : ℕ} (C : Finset (E d)) (c : E d) :
    Lmin C c = listL c (claimants C c) := rfl

theorem listL_le {d : ℕ} {c : E d} {Q : Finset (E d)} {b : E d} (hb : b ∈ Q) :
    listL c Q ≤ dist b c :=
  csInf_le (Finset.bddBelow _) (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hb))

theorem le_listL {d : ℕ} {c : E d} {Q : Finset (E d)} (hne : Q.Nonempty) {r : ℝ}
    (h : ∀ b ∈ Q, r ≤ dist b c) : r ≤ listL c Q := by
  refine le_csInf (hne.image _) fun r hr => ?_
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hr)
  exact h b hb

/-- `L_Q` is attained: on a nonempty list `L_Q = ‖b − c‖` for some `b ∈ Q`. -/
theorem exists_listL_eq {d : ℕ} {c : E d} {Q : Finset (E d)} (hne : Q.Nonempty) :
    ∃ b ∈ Q, dist b c = listL c Q := by
  have hmem : listL c Q ∈ ((Q.image (fun b => dist b c) : Finset ℝ) : Set ℝ) :=
    Set.Nonempty.csInf_mem (hne.image _) (Finset.finite_toSet _)
  obtain ⟨b, hb, hbeq⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hmem)
  exact ⟨b, hb, hbeq⟩

/-- **Admissible lists**, the paper's definition verbatim: "A finite set
`Q ⊂ ℝ^d` is an admissible list if `2 ≤ ‖y‖ < 2√2` for every `y ∈ Q`, `‖y − y′‖ ≥ 2` for
distinct `y, y′ ∈ Q`, and either `Q = ∅` or `ζ(E_Q) ≤ t(L_Q)`." Here `Q` is a set of centres
about `c` and `y = b − c`, so `‖y‖ = dist b c`, `E_Q = dirs c Q`, `L_Q = listL c Q`,
`t = tHole`. -/
structure IsAdmissibleList {d : ℕ} (c : E d) (Q : Finset (E d)) : Prop where
  norm_ge : ∀ b ∈ Q, 2 ≤ dist b c
  norm_lt : ∀ b ∈ Q, dist b c < 2 * Real.sqrt 2
  sep : ∀ b ∈ Q, ∀ b' ∈ Q, b ≠ b' → 2 ≤ dist b b'
  hole : Q = ∅ ∨ zeta (dirs c Q) ≤ tHole (listL c Q)

namespace IsAdmissibleList

variable {d : ℕ} {c : E d} {Q : Finset (E d)}

theorem ne_center (hQ : IsAdmissibleList c Q) {b : E d} (hb : b ∈ Q) : b ≠ c := by
  intro h
  have := hQ.norm_ge b hb
  rw [h, dist_self] at this
  linarith

theorem two_le_listL (hQ : IsAdmissibleList c Q) (hne : Q.Nonempty) : 2 ≤ listL c Q :=
  le_listL hne hQ.norm_ge

theorem listL_lt (hQ : IsAdmissibleList c Q) (hne : Q.Nonempty) :
    listL c Q < 2 * Real.sqrt 2 := by
  obtain ⟨b, hb, hbeq⟩ := exists_listL_eq (c := c) hne
  rw [← hbeq]; exact hQ.norm_lt b hb

theorem hole_of_nonempty (hQ : IsAdmissibleList c Q) (hne : Q.Nonempty) :
    zeta (dirs c Q) ≤ tHole (listL c Q) :=
  hQ.hole.resolve_left (Finset.nonempty_iff_ne_empty.1 hne)

end IsAdmissibleList

/-! ### The direction code of an admissible list -/

theorem norm_dir_of_admissible {d : ℕ} {c : E d} {Q : Finset (E d)} (hQ : IsAdmissibleList c Q) :
    ∀ η ∈ dirs c Q, ‖η‖ = 1 := by
  intro η hη
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hη
  exact norm_dir (hQ.ne_center hb)

/-- `b − c = ‖b − c‖ ŷ` (copy of `Claimants.lean`'s private helper). -/
private lemma aux_list_sub_eq_smul_dir {d : ℕ} {c b : E d} (hbc : b ≠ c) :
    b - c = ‖b - c‖ • dir c b := by
  rw [dir, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 (sub_ne_zero.2 hbc)), one_smul]

/-- Two vectors of an admissible list in the same direction coincide: their norms lie in
`[2, 2√2)`, so they differ by less than `2√2 − 2 < 2`, against `‖y − y′‖ ≥ 2`. -/
theorem dir_injOn_of_admissible {d : ℕ} {c : E d} {Q : Finset (E d)}
    (hQ : IsAdmissibleList c Q) : Set.InjOn (dir c) (Q : Set (E d)) := by
  intro b hb b' hb' hdir
  by_contra hne
  have hb := Finset.mem_coe.1 hb
  have hb' := Finset.mem_coe.1 hb'
  have hbc := hQ.ne_center hb
  have hb'c := hQ.ne_center hb'
  have hdiff : b - b' = (‖b - c‖ - ‖b' - c‖) • dir c b := by
    rw [sub_smul, ← aux_list_sub_eq_smul_dir hbc, hdir, ← aux_list_sub_eq_smul_dir hb'c]
    abel
  have hsep := hQ.sep b hb b' hb' hne
  rw [dist_eq_norm, hdiff, norm_smul, norm_dir hbc, mul_one, Real.norm_eq_abs] at hsep
  have h1 := hQ.norm_ge b hb
  have h2 := hQ.norm_lt b hb
  have h1' := hQ.norm_ge b' hb'
  have h2' := hQ.norm_lt b' hb'
  rw [dist_eq_norm] at h1 h2 h1' h2'
  have hs : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  rcases abs_cases (‖b - c‖ - ‖b' - c‖) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] at hsep <;> linarith

/-- `|E_Q| = |Q|` on an admissible list. -/
theorem card_dirs_of_admissible {d : ℕ} {c : E d} {Q : Finset (E d)}
    (hQ : IsAdmissibleList c Q) : (dirs c Q).card = Q.card :=
  Finset.card_image_of_injOn (dir_injOn_of_admissible hQ)

/-- The polynomial core of the separation of near claimants: on `[2, 2√2]²`, `2L² + 2L′² − 8 ≤ 3LL′` (copy of
`Claimants.lean`'s private `aux_sep_poly`, non-strict half). -/
private lemma aux_list_sep_poly {L L' : ℝ} (h2 : 2 ≤ L) (h2' : 2 ≤ L') (hL : L ≤ 2 * Real.sqrt 2)
    (hL' : L' ≤ 2 * Real.sqrt 2) : 2 * L ^ 2 + 2 * L' ^ 2 - 8 ≤ 3 * L * L' := by
  set s := Real.sqrt 2 with hsdef
  have hs : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg 2
  have hs1 : 1 < s := by nlinarith
  have hs3 : s < 3 / 2 := by nlinarith
  have key : (2 * s - 2) * (2 * L ^ 2 + 2 * L' ^ 2 - 3 * L * L' - 8)
      = (2 * s - L) * (2 * L' * (L' - 3)) + (L - 2) * (2 * ((L' - s) * (L' - 2 * s)))
        - 2 * (2 * s - 2) * ((L - 2) * (2 * s - L)) := by
    linear_combination (4 * L - 8) * hs
  have hA : 2 * L' * (L' - 3) < 0 := by nlinarith
  have hB : (L' - s) * (L' - 2 * s) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have hC : 0 ≤ (L - 2) * (2 * s - L) := mul_nonneg (by linarith) (by linarith)
  have hT1 : (2 * s - L) * (2 * L' * (L' - 3)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) hA.le
  have hT2 : (L - 2) * (2 * ((L' - s) * (L' - 2 * s))) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have hT3 : 0 ≤ 2 * (2 * s - 2) * ((L - 2) * (2 * s - L)) :=
    mul_nonneg (by linarith) hC
  have hpos : 0 < 2 * s - 2 := by linarith
  have : (2 * s - 2) * (2 * L ^ 2 + 2 * L' ^ 2 - 3 * L * L' - 8) ≤ 0 := by
    rw [key]; linarith
  nlinarith

/-- **The separation of near claimants** on a list: two vectors with norms in
`[2, 2√2]` and `‖y − y′‖ ≥ 2` make an angle `≥ γ₀ = arccos(3/4)` — the law of cosines gives
`cos ≤ (L² + L′² − 4)/(2LL′) ≤ 3/4`. The packing version is `Claimants.lean`'s
`near_separation`; this one takes the three distances directly. -/
theorem angle_ge_gamma0_of_dists {d : ℕ} {c b b' : E d} (h2 : 2 ≤ dist b c)
    (h2' : 2 ≤ dist b' c) (hL : dist b c ≤ 2 * Real.sqrt 2) (hL' : dist b' c ≤ 2 * Real.sqrt 2)
    (hbb' : 2 ≤ dist b b') : Real.arccos (3 / 4) ≤ angle (b - c) (b' - c) := by
  rw [dist_eq_norm] at h2 h2' hL hL' hbb'
  have hsub : 2 ≤ ‖(b - c) - (b' - c)‖ := by rwa [sub_sub_sub_cancel_right]
  have hexp := norm_sub_sq_real (b - c) (b' - c)
  have h4 : 4 ≤ ‖(b - c) - (b' - c)‖ ^ 2 := by nlinarith
  have hp := aux_list_sep_poly h2 h2' hL hL'
  have hpos : 0 < ‖b - c‖ * ‖b' - c‖ := by positivity
  unfold angle
  apply Real.arccos_le_arccos
  rw [div_le_iff₀ hpos]
  nlinarith

/-- The direction code of an admissible list is `γ₀`-separated. -/
theorem separated_dirs_of_admissible {d : ℕ} {c : E d} {Q : Finset (E d)}
    (hQ : IsAdmissibleList c Q) : Separated (dirs c Q) gamma0 := by
  intro η hη η' hη' hne
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hη
  obtain ⟨b', hb', rfl⟩ := Finset.mem_image.1 hη'
  have hbc := hQ.ne_center hb
  have hb'c := hQ.ne_center hb'
  have hbb' : b ≠ b' := fun h => hne (h ▸ rfl)
  have hang : angle (dir c b) (dir c b') = angle (b - c) (b' - c) := by
    rw [dir, dir, angle_smul_left_of_pos _ _ (inv_pos.2 (norm_pos_iff.2 (sub_ne_zero.2 hbc))),
      angle_smul_right_of_pos _ _ (inv_pos.2 (norm_pos_iff.2 (sub_ne_zero.2 hb'c)))]
  rw [hang]
  exact angle_ge_gamma0_of_dists (hQ.norm_ge b hb) (hQ.norm_ge b' hb') (hQ.norm_lt b hb).le
    (hQ.norm_lt b' hb').le (hQ.sep b hb b' hb' hbb')

/-! ### The comparison `𝔐(Q) ≥ 𝔐(E_Q, L)` on a general list

Private copies of `Peel.lean`'s helpers (`aux_peel_*`), which are private
there; statements and proofs unchanged. -/

private lemma aux_list_alphaE_le {d : ℕ} {D : Finset (E d)} {η : E d} (hη : η ∈ D) (u : E d) :
    alphaE D u ≤ angle u η := by
  have hne : D.Nonempty := ⟨η, hη⟩
  simp only [alphaE, hne, dite_true]
  exact Finset.inf'_le _ hη

private lemma aux_list_nonempty_of_maxCos_pos {d : ℕ} {D : Finset (E d)} {u : E d}
    (h : 0 < maxCos D u) : D.Nonempty := by
  by_contra hne
  simp only [maxCos, hne, dite_false] at h
  norm_num at h

private lemma aux_list_maxCos_nonpos_iff {d : ℕ} (D : Finset (E d)) (u : E d) :
    maxCos D u ≤ 0 ↔ π / 2 ≤ alphaE D u := by
  unfold maxCos alphaE
  split_ifs with hne
  · rw [Finset.sup'_le_iff, Finset.le_inf'_iff]
    exact forall₂_congr fun η _ => inner_nonpos_iff_pi_div_two_le_angle
  · constructor
    · intro _; linarith [Real.pi_pos]
    · intro _; norm_num

private lemma aux_list_alphaE_lt_half_pi {d : ℕ} {D : Finset (E d)} {u : E d}
    (h : 0 < maxCos D u) : alphaE D u < π / 2 :=
  lt_of_not_ge fun h' => absurd ((aux_list_maxCos_nonpos_iff D u).2 h') (not_le.2 h)

private lemma aux_list_wRad_nonneg {L x : ℝ} (hL : 0 ≤ L) (hx0 : 0 ≤ x) : 0 ≤ wRad L x := by
  unfold wRad
  split_ifs with hx
  · have hcos : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hx⟩
    exact le_min (le_min (by positivity) (Real.sqrt_nonneg _))
      (zero_le_one.trans (one_le_cscCap hx0 (by linarith [Real.pi_pos])))
  · exact zero_le_one

private lemma aux_list_integrable_route_pow {d : ℕ} (c : E d) (Q : Finset (E d)) :
    Integrable (fun u : sphere (0 : E d) 1 => routeRad c Q (u : E d) ^ d) (omega d) :=
  Integrable.of_bound ((measurable_routeRad c Q).pow_const d).aestronglyMeasurable
    (Real.sqrt 2 ^ d) (Filter.Eventually.of_forall fun u => by
      rw [Real.norm_of_nonneg (pow_nonneg (routeRad_nonneg c Q u) d)]
      exact pow_le_pow_left₀ (routeRad_nonneg c Q u) (routeRad_le_sqrt_two c Q u) d)

private lemma aux_list_angle_dir {d : ℕ} (u : E d) {c b : E d} (hbc : b ≠ c) :
    angle u (dir c b) = angle u (b - c) :=
  angle_smul_right_of_pos u (b - c) (inv_pos.2 (norm_pos_iff.2 (sub_ne_zero.2 hbc)))

/-- **The comparison**, in the paper's words: "`w_Q ≥ w_L(α_{E_Q})` pointwise
for `2 ≤ L ≤ L_Q`, and `𝔐(Q) ≥ 𝔐(E_Q, L)`". Stated for any list of centres `≠ c` and any
`0 ≤ L ≤ L_Q`: on `{A_{E_Q} > 0}` every wall satisfies `(‖y‖/2) sec x_y ≥ (L/2) sec α_{E_Q}`
(`sec` increases on `[0, 90°)`, `‖y‖ ≥ L`), so `routeRad ≥ wRad(L, α_{E_Q})`; off it `wRad = 1`
and the set is exactly `{α_{E_Q} ≥ 90°}`, of measure `θ(E_Q)`, which turns `∫_{A > 0}(K w^d − 2)`
into `K ∫ w^d dω − 2 + (2 − K) θ(E_Q)` exactly. The proof is `Peel.lean`'s `Mcap_near_ge_Mnear`
with `𝒴_i^<`, `L_min` replaced by `Q`, `L`. -/
theorem Mnear_le_Mcap_of_le {d : ℕ} (hd : 1 ≤ d) (c : E d) (Q : Finset (E d))
    (hQc : ∀ b ∈ Q, b ≠ c) {L : ℝ} (hL0 : 0 ≤ L) (hLQ : ∀ b ∈ Q, L ≤ dist b c) :
    Mnear d (dirs c Q) L ≤ Mcap d c Q := by
  classical
  set Ecode := dirs c Q with hE
  set S := {u : sphere (0 : E d) 1 | 0 < maxCos Ecode (u : E d)} with hSdef
  have hS : MeasurableSet S := measurableSet_served Ecode
  set f := fun u : sphere (0 : E d) 1 => wKernel d L (alphaE Ecode (u : E d)) with hf
  have hfi : Integrable f (omega d) := integrable_wKernel Ecode hL0
  have hScompl : Sᶜ = {u : sphere (0 : E d) 1 | π / 2 ≤ alphaE Ecode (u : E d)} := by
    ext u
    simp only [S, mem_compl_iff, mem_ofPred_eq, not_lt]
    exact aux_list_maxCos_nonpos_iff _ _
  have hθ : (omega d).real Sᶜ = thetaCode Ecode := by rw [hScompl]; rfl
  have hoff : ∫ u in Sᶜ, f u ∂(omega d) = thetaCode Ecode := by
    rw [setIntegral_congr_fun hS.compl (g := fun _ => (1 : ℝ)) fun u hu => ?_]
    · rw [setIntegral_const, smul_eq_mul, mul_one, hθ]
    · rw [hScompl] at hu
      simp only [f, wKernel, wRad_of_half_pi_le hu, one_pow]
  have hu1 : (omega d).real univ = 1 := by rw [Measure.real, omega_univ hd, ENNReal.toReal_one]
  have hcompl := measureReal_compl (μ := omega d) hS
  have hMnear : Mnear d Ecode L = ∫ u in S, (K d * f u - 2) ∂(omega d) := by
    rw [integral_sub (hfi.integrableOn.const_mul (K d)) (integrable_const _), integral_const_mul,
      setIntegral_const, smul_eq_mul]
    unfold Mnear
    rw [← integral_add_compl hS hfi, hoff]
    have : (omega d).real S = 1 - thetaCode Ecode := by linarith
    rw [this]
    ring
  have hMcap : Mcap d c Q =
      ∫ u in S, (K d * routeRad c Q (u : E d) ^ d - 2) ∂(omega d) := rfl
  rw [hMnear, hMcap]
  refine setIntegral_mono_on (hfi.integrableOn.const_mul (K d) |>.sub (integrable_const _))
    ((aux_list_integrable_route_pow c _).integrableOn.const_mul (K d) |>.sub
      (integrable_const _)) hS fun u hu => ?_
  have hA : 0 < maxCos Ecode (u : E d) := hu
  have hx0 := alphaE_nonneg Ecode (u : E d)
  have hlt := aux_list_alphaE_lt_half_pi hA
  have hw0 := aux_list_wRad_nonneg hL0 hx0
  have hcos : 0 < Real.cos (alphaE Ecode (u : E d)) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hlt⟩
  have hne : Q.Nonempty := by
    obtain ⟨η, hη⟩ := aux_list_nonempty_of_maxCos_pos hA
    obtain ⟨b, hb, -⟩ := Finset.mem_image.1 hη
    exact ⟨b, hb⟩
  have hwall : min (L / 2 / Real.cos (alphaE Ecode (u : E d))) (Real.sqrt 2) ≤
      wallRad c Q (u : E d) := by
    simp only [wallRad, hne, dite_true]
    rw [Finset.le_inf'_iff]
    intro b hb
    split_ifs with hcb
    · apply min_le_of_left_le
      have hbc : b ≠ c := hQc b hb
      have hLb : L ≤ dist b c := hLQ b hb
      have hang : alphaE Ecode (u : E d) ≤ angle (u : E d) (b - c) := by
        have := aux_list_alphaE_le (Finset.mem_image_of_mem (dir c) hb) (u : E d)
        rwa [aux_list_angle_dir _ hbc] at this
      have hcc : Real.cos (angle (u : E d) (b - c)) ≤ Real.cos (alphaE Ecode (u : E d)) :=
        Real.cos_le_cos_of_nonneg_of_le_pi hx0 (angle_le_pi _ _) hang
      calc L / 2 / Real.cos (alphaE Ecode (u : E d))
          ≤ L / 2 / Real.cos (angle (u : E d) (b - c)) :=
            div_le_div_of_nonneg_left (by linarith) hcb hcc
        _ ≤ dist b c / 2 / Real.cos (angle (u : E d) (b - c)) := by gcongr
    · exact min_le_right _ _
  have hle : wRad L (alphaE Ecode (u : E d)) ≤ routeRad c Q (u : E d) := by
    simp only [wRad, hlt, ite_true, routeRad]
    exact min_le_min (le_min hwall (min_le_right _ _)) le_rfl
  have := pow_le_pow_left₀ hw0 hle d
  simp only [f, wKernel]
  linarith [mul_le_mul_of_nonneg_left this (K_pos d).le]

/-- `Peel.lean`'s `Mcap_near_ge_Mnear` recovered from the general statement: a cross-check that
the two agree on their common instance (same object, two proofs). -/
theorem Mcap_near_ge_Mnear' {d : ℕ} (hd : 1 ≤ d) (C : Finset (E d)) (c : E d) :
    Mnear d (nearCode C c) (Lmin C c) ≤ Mcap d c (nearClaimants C c) := by
  classical
  exact Mnear_le_Mcap_of_le hd c (nearClaimants C c)
    (fun b hb => (Finset.mem_filter.1 (Finset.mem_filter.1 hb).1).2.2.1) (Lmin_nonneg C c)
    (fun b hb => csInf_le (Finset.bddBelow _)
      (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_filter.1 hb).1)))

end Sausage
