module

public import SausageLean.DPMid.Target
public import SausageLean.Simplex.FloorNodes

@[expose] public section

/-!
# The SUB-m rows at `d ∈ [8, 13]`: the Theorem FW floor and the sub-code floor, node by node

The 11 SUB-m pairs of the paper's table of DP bounds take, at each node, the larger of two certified
floors of `G_E(x_i)`: the Theorem FW floor (`DPMid/FW.lean`) and the regular-simplex floor of the
sub-code comparison through the simplex recursion (`Simplex/FloorNodes.lean`, `floors_sub_nodes`). A
SUB-m row ships three lists: `fFW` (checked by the FW walk), `fSub` (checked by the simplex floor
walk) and `fL`, the floors the DP uses, with `fL_i ≤ fFW_i` or `fL_i ≤ fSub_i` at every node
(`maxCheck`); `Simplex.floors_max` joins them. `dp_row_subm_of_checks` is `dp_row_of_checks` with
these floors.
-/

namespace Sausage.AllD.DPMid

open Sausage Sausage.Cert Sausage.Cert.DI Sausage.Small.DP Real Set MeasureTheory

/-- `floors_of_fw` for the FW floors of a row taken from any list: only `k ≥ 1` and `f₀ = 0` of the
row are read. -/
theorem floors_of_fw_list {F : FamG} {R : RowG} {W : FwG} (hF : FamFacts F) (hk1 : 1 ≤ R.k)
    (hf0 : R.fL.getD 0 0 = 0) (hT : W.tabCheck = true) (hW : fwRowCheck F R W = true) :
    ∀ i ≤ F.n, ∀ Ecode ∈ rowClass F.d R.k F.L,
      (R.fL.getD i 0 : ℝ) / 2 ^ PM ≤ G Ecode (F.x i) := by
  have hs := hF.shape
  have hd := FamG.three_le_d hs
  have hd2 : 2 ≤ F.d := by omega
  have hJ := FamG.J_pos hs
  unfold fwRowCheck at hW
  rw [Bool.and_eq_true, decide_eq_true_eq] at hW
  obtain ⟨hWd, hgo⟩ := hW
  obtain ⟨hh, hlA, hlB, -⟩ := FwG.tab_sound hT
  obtain ⟨-, -, -, -, hγy0, hdl, hyQ⟩ := FwG.head_facts hh
  obtain ⟨hx0pos, hx0γ, hγx1, -⟩ := hF.x0
  have hπ := Real.pi_pos
  have hγ0 := gamma0_pos
  have hk0 : (0 : ℝ) ≤ R.k := by positivity
  have hbase : (((R.k : Int) * (F.Cbar.getD (F.nodes.getD 0 F.J) (0, 0)).1 : Int) : ℝ) / 2 ^ PM ≤
      W.Ifw R.k 0 := by
    unfold FwG.Ifw
    rw [if_pos rfl, hWd]
    have hm0J := FamG.nodes_le_J hs (Nat.zero_le F.n)
    have hCl := FamG.Cbar_length hs
    have hg : F.Cbar[F.nodes.getD 0 F.J]? = some (F.Cbar.getD (F.nodes.getD 0 F.J) (0, 0)) :=
      getElem?_eq_getD (0, 0) (by omega)
    have hm := hF.Cbar_mem _ _ hg
    rw [← FamG.x_def] at hm
    have hmono := capMeasure_mono hd2 ⟨hx0pos.le, FamG.x_le_pi hs (Nat.zero_le F.n)⟩
      ⟨by linarith, by linarith [gamma0_le_half_pi]⟩ hx0γ
    push_cast
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hm.lo_le.trans hmono) hk0
  have hwalk := FwG.fwRowGo_sound hT hk1 hJ (R.fL.drop 1) (R.cnt.drop 1) (F.nodes.drop 1) _ 0
    (by simpa using hgo) hbase (Nat.zero_le _)
  intro i hi Ecode hE
  obtain ⟨hcard, hunit, hsep, -⟩ := hE
  have hfw := fw_floor hd Ecode hunit hγ0 (gamma0_le_half_pi.trans (by linarith)) hsep
  rw [hcard] at hfw
  rcases Nat.eq_zero_or_pos i with rfl | hi1
  · rw [hf0]; simp only [Int.cast_zero, zero_div]; exact G_nonneg Ecode _
  have hxi : gamma0 / 2 ≤ F.x i := hγx1.trans (FamG.x_le_x hs hi1 hi)
  rcases hfi : (R.fL.drop 1)[i - 1]? with _ | f
  · have : R.fL.getD i 0 = 0 := by
      rw [List.getElem?_drop, show 1 + (i - 1) = i by omega] at hfi
      rw [List.getD_eq_getElem?_getD, hfi]; rfl
    rw [this]; simp only [Int.cast_zero, zero_div]; exact G_nonneg Ecode _
  have hfe : R.fL.getD i 0 = f := by
    rw [List.getElem?_drop, show 1 + (i - 1) = i by omega] at hfi
    rw [List.getD_eq_getElem?_getD, hfi]; rfl
  rw [hfe]
  obtain ⟨q', hq'Q, hq'f, hq'⟩ := hwalk (i - 1) f hfi
  refine hq'f.trans ?_
  have hG0 : (R.k : ℝ) * capMeasure F.d (gamma0 / 2) ≤ G Ecode (F.x i) := by
    rw [← hfw.1 (gamma0 / 2) (by linarith) le_rfl]
    exact G_mono Ecode hxi
  unfold FwG.Ifw
  rw [hWd]
  split_ifs with hq0
  · exact hG0
  · rcases hq' with rfl | ⟨j, hj, m, hm, hpt⟩
    · exact absurd rfl hq0
    have hptγ : gamma0 / 2 ≤ W.pt q' := hγy0.trans (FwG.pt_mono hdl (Nat.zero_le q'))
    have hptπ : W.pt q' < π / 2 := lt_of_le_of_lt (FwG.pt_mono hdl hq'Q) hyQ
    have h1 := hfw.2 (W.pt q') hptγ hptπ
    rw [List.getElem?_drop] at hm
    have hjn : 1 + j ≤ F.n := by
      have := (List.getElem?_eq_some_iff.1 hm).1
      rw [FamG.nodes_length hs] at this; omega
    have hme : m = F.nodes.getD (1 + j) F.J := by
      rw [List.getD_eq_getElem?_getD, hm]; rfl
    have hxj : W.pt q' ≤ F.x (1 + j) := by
      rw [FamG.x_eq, ← hme]; exact hpt
    exact h1.trans (G_mono Ecode (hxj.trans (FamG.x_le_x hs (by omega) hi)))

/-- The sub-code floors at the family's nodes (`floors_sub_nodes` read on `FamG`). -/
theorem floors_sub_fam {F : FamG} (hF : FamFacts F) {k M W : ℕ} (hk : 1 ≤ k) (hM : 0 < M)
    (hW : 0 < W) {T0 : List (List Int)} (hT0 : Simplex.Core.ChunkShape W T0)
    (hT : Simplex.UpperTab 64 M F.d (min k F.d) (cos gamma0) T0.flatten) {fSub : List Int}
    (hwalk : Simplex.Core.floorWalk 64 PM M F.J W T0 F.nodes fSub = true) :
    ∀ i ≤ F.n, ∀ Ecode ∈ rowClass F.d k F.L,
      (fSub.getD i 0 : ℝ) / 2 ^ PM ≤ G Ecode (F.x i) := by
  have hs := hF.shape
  have hn : ∀ m ∈ F.nodes, m ≤ F.J := by
    intro m hm
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
    have := FamG.nodes_le_J hs (i := i) (by rw [FamG.nodes_length hs] at hi; omega)
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] at this
  have h := Simplex.floors_sub_nodes (FamG.three_le_d hs) hk hM (by norm_num [PM]) hW (FamG.J_pos hs)
    hT0 hT hn hwalk F.L
  intro i hi Ecode hE
  have hil : i < F.nodes.length := by rw [FamG.nodes_length hs]; omega
  have := h i hil Ecode hE
  have hx : (F.nodes.getD i 0 : ℝ) * π / F.J = F.x i := by
    rw [FamG.x_eq, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hil]
    rfl
  rwa [hx] at this

/-- `fL_i ≤ fA_i` or `fL_i ≤ fB_i` at every node, the three lists in lockstep (of equal length). -/
def maxCheck : List Int → List Int → List Int → Bool
  | f :: fs, a :: as, b :: bs => (ile f a || ile f b) && maxCheck fs as bs
  | [], [], [] => true
  | _, _, _ => false

theorem maxCheck_sound : ∀ (fL fA fB : List Int), maxCheck fL fA fB = true →
    ∀ i, fL.getD i 0 ≤ fA.getD i 0 ∨ fL.getD i 0 ≤ fB.getD i 0 := by
  intro fL
  induction fL with
  | nil =>
    intro fA fB h i
    rcases fA with _ | ⟨a, as⟩ <;> rcases fB with _ | ⟨b, bs⟩ <;> simp [maxCheck] at h
    left; simp
  | cons f fs ih =>
    intro fA fB h i
    rcases fA with _ | ⟨a, as⟩ <;> rcases fB with _ | ⟨b, bs⟩ <;> simp only [maxCheck] at h
    all_goals try exact absurd h Bool.false_ne_true
    simp only [Bool.and_eq_true, Bool.or_eq_true, ile_iff] at h
    rcases i with _ | i
    · simpa using h.1
    · simpa using ih as bs h.2 i

/-- **A certified SUB-m row is an instance of `dp_bounds_mid`.** `RF` is the row with its FW floors
(`fFW`) in place of `fL`; `fSub` is the sub-code floor list. -/
theorem dp_row_subm_of_checks {F : FamG} {R : RowG} {W : FwG} {C : DPCertBar} {d k M Wc : ℕ}
    (hd : F.d = d) (hk : R.k = k) (hL : F.Lnum = 2 * (F.Lden : Int))
    (hF : F.famCheck = true) (hR : R.rowCheck F = true) (hB : bandsMatch F R C = true)
    (hCbar : C.Cbar = F.Cbar) (hC : dpCheckBar C = true) (hT : W.tabCheck = true)
    {fFW : List Int} (hFW0 : fFW.getD 0 0 = 0)
    (hW : fwRowCheck F { R with fL := fFW } W = true)
    (hM : 0 < M) (hWc : 0 < Wc) {T0 : List (List Int)} (hT0 : Simplex.Core.ChunkShape Wc T0)
    (hU : Simplex.UpperTab 64 M F.d (min R.k F.d) (cos gamma0) T0.flatten) {fSub : List Int}
    (hS : Simplex.Core.floorWalk 64 PM M F.J Wc T0 F.nodes fSub = true)
    (hmax : maxCheck R.fL fFW fSub = true)
    (htgt : targetCheck d R.target = true) :
    ∀ Ecode : Finset (E d), Ecode.card = k → (∀ η ∈ Ecode, ‖η‖ = 1) →
      Separated Ecode gamma0 → zeta Ecode ≤ tHole 2 →
      (1 + AllD.epsDPfloor) * T d ≤ ∫ u, wKernel d 2 (alphaE Ecode (u : E d)) ∂(omega d) := by
  subst hd hk
  have hFF := FamG.famFacts_of_check hF
  obtain ⟨hRF, hlen⟩ := RowG.rowFacts_of_check hF hR
  have hL2 : F.L = 2 := by
    have hden : (0 : ℝ) < F.Lden := by exact_mod_cast FamG.Lden_pos hFF.shape
    unfold FamG.L
    rw [div_eq_iff hden.ne']
    exact_mod_cast hL
  have hd1 : 1 ≤ F.d := by have := FamG.three_le_d hFF.shape; omega
  have hA := floors_of_fw_list (R := { R with fL := fFW }) hFF hRF.k_pos hFW0 hT hW
  have hBs := floors_sub_fam hFF hRF.k_pos hM hWc hT0 hU hS
  have hf := Simplex.floors_max (n := F.n) hA hBs (fun i _ => maxCheck_sound _ _ _ hmax i)
  intro Ecode hcard hunit hsep hζ
  have hE : Ecode ∈ rowClass F.d R.k F.L := ⟨hcard, hunit, hsep, by rw [hL2]; exact hζ⟩
  have h := row_bound hFF hRF hlen hB hCbar hC hf Ecode hE
  rw [hL2] at h
  exact (target_ge_of_check hd1 htgt).trans h

end Sausage.AllD.DPMid
