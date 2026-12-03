module

public import SausageLean.Simplex.Sound
public import SausageLean.Simplex.Glue
public import SausageLean.Simplex.Exists
public import SausageLean.Small.DPRowData
public import SausageLean.Csikos.SubCode

@[expose] public section

/-!
# From the level-`0` table to the floor of a DP row

The simplex recursion's expression of `G`, `G_{𝒮_p(γ)}(x) = 1 − F_d^p(cos γ, cos x)`; here only
`G_F(x) ≥ 1 − simplexF ξ (cos x)` for the enumeration `ξ` of a regular code `F`
(`simplexF_compl_le_G`). With an upper table `U_0` for `(d, p, cos γ₀)` on the grid `x_m = mπ/M` and
a DP node `x_i = m_i π/J ≥ x_Q`, `Q = ⌊m_i M / J⌋`, the floor `fSub[i] ≤ 1 − U_0[Q]/2^P` is below
`G_F(x_i)` for every regular `F` (`floor_of_upperTab`), hence — by `Csikos.sub_code_gram` (the
sub-code comparison) and the existence of the regular code (`exists_isRegularCode`) — below
`G_E(x_i)` for every code `E` of the row's class (`floor_of_class`). `floors_max` combines two
floors node by node; it is how Theorem FW's floor (`floors_of_fw`) and this one feed `row_bound`'s
hypothesis together.
-/

namespace Sausage.Simplex

open MeasureTheory Set Real InnerProductGeometry Sausage.Simplex.Core Sausage.Small.DP
open scoped RealInnerProductSpace Real

/-! ### `G_F ≥ 1 − F` for a regular code -/

/-- The enumeration of a code of cardinality `p`. -/
noncomputable def enumCode {d : ℕ} (F : Finset (E d)) {p : ℕ} (hF : F.card = p) (i : Fin p) : E d :=
  (F.equivFin.symm (Fin.cast hF.symm i) : E d)

theorem enumCode_mem {d : ℕ} (F : Finset (E d)) {p : ℕ} (hF : F.card = p) (i : Fin p) :
    enumCode F hF i ∈ F := (F.equivFin.symm (Fin.cast hF.symm i)).2

theorem enumCode_injective {d : ℕ} (F : Finset (E d)) {p : ℕ} (hF : F.card = p) :
    Function.Injective (enumCode F hF) := by
  intro i j h
  have h1 := Subtype.ext (h : (enumCode F hF i : E d) = enumCode F hF j)
  have h2 := F.equivFin.symm.injective h1
  exact Fin.cast_injective _ h2

/-- A regular code enumerates to a regular family. -/
theorem isRegularFam_enumCode {d p : ℕ} {F : Finset (E d)} {γ : ℝ} (hF : IsRegularCode F p γ) :
    IsRegularFam (enumCode F hF.1) (cos γ) :=
  ⟨fun i => hF.2.1 _ (enumCode_mem F hF.1 i), fun i j hij =>
    hF.2.2 _ (enumCode_mem F hF.1 i) _ (enumCode_mem F hF.1 j)
      (fun h => hij (enumCode_injective F hF.1 h))⟩

/-- **The expression of `G`, the inequality used**: `G_F(x) ≥ 1 − F_ξ(cos x)` for `0 ≤ x ≤ π` and a
code of unit vectors. -/
theorem simplexF_compl_le_G {d : ℕ} (hd : 1 ≤ d) {p : ℕ} (F : Finset (E d)) (hF : F.card = p)
    (hunit : ∀ η ∈ F, ‖η‖ = 1) {x : ℝ} (hx0 : 0 ≤ x) (hxπ : x ≤ π) :
    1 - simplexF (enumCode F hF) (cos x) ≤ G F x := by
  rw [← measureReal_compl_simplexSet hd]
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro u hu
  obtain ⟨i, hi⟩ := hu
  simp only [G, mem_ofPred_eq]
  have hmem := enumCode_mem F hF i
  have hne : F.Nonempty := ⟨_, hmem⟩
  simp only [alphaE, hne, dite_true]
  refine (Finset.inf'_le _ hmem).trans ?_
  have hu1 : ‖(u : E d)‖ = 1 := norm_eq_of_mem_sphere u
  have hξ1 : ‖enumCode F hF i‖ = 1 := hunit _ hmem
  rw [angle, hu1, hξ1, mul_one, div_one]
  calc Real.arccos ⟪(u : E d), enumCode F hF i⟫ ≤ Real.arccos (cos x) := Real.arccos_le_arccos hi.le
    _ = x := Real.arccos_cos hx0 hxπ

/-! ### The floor at a DP node -/

/-- From an upper table at `(d, p, cos γ₀)`: the floor literal at a DP node `x_i = m_i π / J` read
at the grid node `Q = ⌊m_i M / J⌋ ≤ ` is below `G_F(x_i)` for every regular code `F`. -/
theorem floor_of_upperTab {P PP M d p : ℕ} (hd : 1 ≤ d) (hM : 0 < M) (hPP : PP ≤ P) {T0 : List Int}
    (hT : UpperTab P M d p (cos gamma0) T0) {J mi : ℕ} (hJ : 0 < J) (hmi : mi ≤ J) {tq f : Int}
    (htq : T0.getD (mi * M / J) 0 = tq) (hf : ile (f * twoPow (P - PP)) (isub (twoPow P) tq) = true) :
    ∀ F : Finset (E d), IsRegularCode F p gamma0 → (f : ℝ) / 2 ^ PP ≤ G F (mi * π / J) := by
  intro F hF
  set Q := mi * M / J with hQ
  have hQM : Q ≤ M := by
    rw [hQ]
    exact Nat.div_le_of_le_mul (by nlinarith)
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  -- `x_Q ≤ x_i`
  have hxQ : (Q : ℝ) * π / M ≤ mi * π / J := by
    have h1 : Q * J ≤ mi * M := by rw [hQ]; exact Nat.div_mul_le_self _ _
    have h1' : (Q : ℝ) * J ≤ mi * M := by exact_mod_cast h1
    rw [div_le_div_iff₀ hMr hJr]
    nlinarith [Real.pi_pos]
  have hxi0 : 0 ≤ (mi : ℝ) * π / J := by positivity
  have hxiπ : (mi : ℝ) * π / J ≤ π := by
    rw [div_le_iff₀ hJr]
    have : (mi : ℝ) ≤ J := by exact_mod_cast hmi
    nlinarith [Real.pi_pos]
  have hcos : cos (mi * π / J) ≤ cos (Q * π / M) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (node_nonneg M Q) hxiπ hxQ
  have hreg := isRegularFam_enumCode hF
  have hFt := hT _ hreg Q hQM
  have hmono := simplexF_mono (enumCode F hF.1) hcos
  have hG := simplexF_compl_le_G hd F hF.1 hF.2.1 hxi0 hxiπ
  -- the literal
  have h2p := twoP_pos' P
  have h2pp := twoP_pos' PP
  rw [ile_iff, isub_eq] at hf
  have hf' : (f : ℝ) * 2 ^ (P - PP) ≤ 2 ^ P - tq := by
    have := hf
    have h' : ((f * twoPow (P - PP) : Int) : ℝ) ≤ ((twoPow P - tq : Int) : ℝ) := by exact_mod_cast this
    push_cast at h'
    rw [twoPow_cast, twoPow_cast] at h'
    exact h'
  have hsplit : (2 : ℝ) ^ P = 2 ^ PP * 2 ^ (P - PP) := by
    rw [← pow_add, Nat.add_sub_cancel' hPP]
  have hfloor : (f : ℝ) / 2 ^ PP ≤ 1 - (tq : ℝ) / 2 ^ P := by
    have h2a : (0 : ℝ) < 2 ^ (P - PP) := by positivity
    have key : (f : ℝ) ≤ (2 ^ P - tq) / 2 ^ (P - PP) := by
      rw [le_div_iff₀ h2a]; exact hf'
    rw [div_le_iff₀ h2pp]
    refine key.trans (le_of_eq ?_)
    rw [hsplit]
    field_simp
  rw [← htq] at hfloor
  linarith [hfloor, hmono, hFt, hG]

/-- **The floor on the row's class**: `Csikos.sub_code_gram` (the sub-code comparison) and the
existence of the regular `p`-code, `p = min k d`. -/
theorem floor_of_class {P PP M d k : ℕ} (hd : 3 ≤ d) (hk : 1 ≤ k) (hM : 0 < M) (hPP : PP ≤ P)
    {T0 : List Int} (hT : UpperTab P M d (min k d) (cos gamma0) T0) {J mi : ℕ} (hJ : 0 < J)
    (hmi : mi ≤ J) {tq f : Int} (htq : T0.getD (mi * M / J) 0 = tq)
    (hf : ile (f * twoPow (P - PP)) (isub (twoPow P) tq) = true) (L : ℝ) :
    ∀ Ecode ∈ rowClass d k L, (f : ℝ) / 2 ^ PP ≤ G Ecode (mi * π / J) := by
  intro Ecode hE
  obtain ⟨hcard, hunit, hsep, -⟩ := hE
  have hp1 : 1 ≤ min k d := le_min hk (by omega)
  have hpd : min k d ≤ d := min_le_right _ _
  have hcosγ : cos gamma0 = 3 / 4 := by
    unfold gamma0; rw [Real.cos_arccos (by norm_num) (by norm_num)]
  obtain ⟨F, hF⟩ := exists_isRegularCode hpd hp1 gamma0_pos (gamma0_le_half_pi.trans (by linarith [Real.pi_pos]))
    (by rw [hcosγ]; have : (0 : ℝ) ≤ ((min k d : ℕ) : ℝ) - 1 := by
          have : (1 : ℝ) ≤ (min k d : ℕ) := by exact_mod_cast hp1
          linarith
        positivity)
  have hfloor := floor_of_upperTab (by omega) hM hPP hT hJ hmi htq hf F hF
  have hxi0 : 0 ≤ (mi : ℝ) * π / J := by positivity
  have hxiπ : (mi : ℝ) * π / J ≤ π := by
    have hJr : (0 : ℝ) < J := by exact_mod_cast hJ
    rw [div_le_iff₀ hJr]
    have : (mi : ℝ) ≤ J := by exact_mod_cast hmi
    nlinarith [Real.pi_pos]
  have hγ : 2 ≤ min k d → -1 / ((min k d : ℝ) - 1) ≤ Real.cos gamma0 := fun h2 => by
    rw [hcosγ]
    have h2r : (2 : ℝ) ≤ (min k d : ℕ) := by exact_mod_cast h2
    have hpos : (0 : ℝ) < (min k d : ℕ) - 1 := by linarith
    have : -1 / ((min k d : ℕ) - 1 : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) hpos.le
    push_cast at this ⊢
    linarith
  have hsub := Csikos.sub_code_gram hd hk Ecode hcard hunit gamma0_pos.le hsep hγ F hF hxi0 hxiπ
  exact hfloor.trans hsub

/-- The head of `dropChunked c W r` is the entry `r` of the flattened table. -/
theorem getD_of_head_dropChunked {W r : ℕ} (hW : 0 < W) {c : List (List Int)} (hc : ChunkShape W c)
    {v : Int} (h : (dropChunked c W r).head? = some v) : c.flatten.getD r 0 = v := by
  rw [dropChunked_eq hW c r hc.1 hc.2, List.head?_drop] at h
  rw [List.getD_eq_getElem?_getD, h]
  rfl

/-- **The floors of a row from the floor walk**: with an upper table at `(d, min k d, cos γ₀)` and
`floorWalk` passing on the family's nodes, every `fL[i]` is below `G_E(x_i)` on the row's class. -/
theorem floors_sub {P PP M W : ℕ} (F : FamLit) (hF : F.famCheck = true) {k : ℕ} (hk : 1 ≤ k)
    (hM : 0 < M) (hPP : PP ≤ P) (hW : 0 < W) {T0 : List (List Int)} (hT0 : ChunkShape W T0)
    (hT : UpperTab P M F.d (min k F.d) (cos gamma0) T0.flatten) {fL : List Int}
    (hwalk : floorWalk P PP M F.J W T0 F.nodes fL = true) :
    ∀ i ≤ F.n, ∀ Ecode ∈ rowClass F.d k F.L, (fL.getD i 0 : ℝ) / 2 ^ PP ≤ G Ecode (F.x i) := by
  have hs := FamLit.shape_of_fam hF
  obtain ⟨-, hcells⟩ := floorWalk_spec P PP M F.J W T0 F.nodes fL hwalk
  rw [FamLit.nodes_length hs] at hcells
  intro i hi Ecode hE
  obtain ⟨tq, htq, hf⟩ := hcells i (by omega)
  have hnode : F.nodes.getD i 0 = F.nodes.getD i F.J := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [FamLit.nodes_length hs]; omega)]
    rfl
  rw [hnode] at htq
  have htq' := getD_of_head_dropChunked hW hT0 htq
  rw [FamLit.x_eq]
  exact floor_of_class (FamLit.three_le_d hs) hk hM hPP hT (FamLit.J_pos hs)
    (FamLit.nodes_le_J hs hi) htq' hf F.L Ecode hE

/-- Two floors combine by `max`, node by node. -/
theorem floors_max {d : ℕ} {ℰ : Set (Finset (E d))} {x : ℕ → ℝ} {n : ℕ} {fA fB fL : List Int}
    {PP : ℕ} (hA : ∀ i ≤ n, ∀ Ecode ∈ ℰ, (fA.getD i 0 : ℝ) / 2 ^ PP ≤ G Ecode (x i))
    (hB : ∀ i ≤ n, ∀ Ecode ∈ ℰ, (fB.getD i 0 : ℝ) / 2 ^ PP ≤ G Ecode (x i))
    (hL : ∀ i ≤ n, fL.getD i 0 ≤ fA.getD i 0 ∨ fL.getD i 0 ≤ fB.getD i 0) :
    ∀ i ≤ n, ∀ Ecode ∈ ℰ, (fL.getD i 0 : ℝ) / 2 ^ PP ≤ G Ecode (x i) := by
  intro i hi Ecode hE
  have h2p := twoP_pos' PP
  rcases hL i hi with h | h
  · exact (div_le_div_of_nonneg_right (by exact_mod_cast h) h2p.le).trans (hA i hi Ecode hE)
  · exact (div_le_div_of_nonneg_right (by exact_mod_cast h) h2p.le).trans (hB i hi Ecode hE)

end Sausage.Simplex
