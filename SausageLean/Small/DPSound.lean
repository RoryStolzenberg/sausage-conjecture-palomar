module

public import SausageLean.Small.DPShadow
public import SausageLean.Small.DP

@[expose] public section

/-!
# Soundness of the DP-row checker

* `CPath`, `cost_ge_potential` — the abstract argument: on a grid with bands `0, …, n − 1`, if
  real tables `Pot`, `S` satisfy the Bellman inequalities (E), (S1), (S2), (B) of `Small/DP.lean`
  against `b` and `Ĝ`, every path costs at least `Pot 0 j_s`;
* `cellsFull_spec`, `cellsEnd_spec`, `walk_spec` — what `dpCheck = true` says, cell by cell, as
  `Int` inequalities on the literals;
* `mulLo_le`, `mulHi_ge` — the literal inequalities imply the real ones for any `Ĝ` inside the
  enclosures;
* `dpCheck_sound` — **the bridge**: for a `DPData` `P` whose `b, Ĝ, s, Δ` are read off the
  certificate (enclosures for `Ĝ`; `s` and `Δ` as one-sided bounds) and whose `a, c, 𝒟` are at
  least as restrictive as the certificate's, every path of `P` costs at least
  `(target + Δ − s)/2^p`; with `dp_sound` this is `target/2^p ≤ ∫ φ(α_E) dω` on the class.
-/

open Finset

namespace Sausage.Small.DP

/-! ### The abstract potential argument -/

/-- A path of the discrete programme with the CERTIFICATE's `a, c, 𝒟`
(at least as permissive as the paper's; `toCPath`), every index on the grid `[0, J]`. -/
structure CPath (n J js : ℕ) (a c : ℕ → ℕ) (Dset : ℕ → Prop) where
  q : ℕ
  hq : q < n
  hqD : Dset (q + 1)
  j : ℕ → ℕ
  hj0 : j 0 = js
  hmono : ∀ i < q, j i ≤ j (i + 1)
  hbound : ∀ i, 1 ≤ i → i ≤ q → a i ≤ j i ∧ j i ≤ c i
  hJ : ∀ i ≤ q, j i ≤ J

variable {n J js : ℕ} {a c : ℕ → ℕ} {Dset : ℕ → Prop}

/-- The suffix cost from band `i`: `Σ_{i ≤ l < q} b_l (Ĝ_{l+1}(j_{l+1}) − Ĝ_l(j_l)) + b_q (1 − Ĝ_q(j_q))`. -/
def CPath.scost (b : ℕ → ℝ) (Gh : ℕ → ℕ → ℝ) (p : CPath n J js a c Dset) (i : ℕ) : ℝ :=
  ∑ l ∈ Finset.Ico i p.q, b l * (Gh (l + 1) (p.j (l + 1)) - Gh l (p.j l)) +
    b p.q * (1 - Gh p.q (p.j p.q))

/-- The cost of a path. -/
def CPath.cost (b : ℕ → ℝ) (Gh : ℕ → ℕ → ℝ) (p : CPath n J js a c Dset) : ℝ := p.scost b Gh 0

/-- (S2) on adjacent cells gives monotonicity of `S_i` on `[0, J]`. -/
theorem S_mono {S : ℕ → ℝ} (hS2 : ∀ j < J, S j ≤ S (j + 1)) :
    ∀ j j', j ≤ j' → j' ≤ J → S j ≤ S j' := by
  intro j j' hjj' hj'J
  revert hj'J
  induction j', hjj' using Nat.le_induction with
  | base => exact fun _ => le_rfl
  | succ m hjm ih => exact fun h => (ih (by omega)).trans (hS2 m (by omega))

/-- **Every path costs at least the potential at its start.** From the Bellman inequalities,
by induction on the suffix: `Pot_q(j_q) ≤ b_q (1 − Ĝ_q(j_q))` by (E), and
`Pot_i(j_i) ≤ S_i(j_i) − b_i Ĝ_i(j_i) ≤ S_i(j_{i+1}) − b_i Ĝ_i(j_i)
≤ b_i (Ĝ_{i+1}(j_{i+1}) − Ĝ_i(j_i)) + Pot_{i+1}(j_{i+1})` by (B), (S2), (S1). -/
theorem cost_ge_potential (b : ℕ → ℝ) (Gh Pot S : ℕ → ℕ → ℝ)
    (hE : ∀ i < n, ∀ j ≤ J, Dset (i + 1) → Pot i j ≤ b i * (1 - Gh i j))
    (hS1 : ∀ i, i + 1 < n → ∀ j ≤ J, a (i + 1) ≤ j → j ≤ c (i + 1) →
      S i j ≤ b i * Gh (i + 1) j + Pot (i + 1) j)
    (hS2 : ∀ i, i + 1 < n → ∀ j < J, S i j ≤ S i (j + 1))
    (hB : ∀ i, i + 1 < n → ∀ j ≤ J, Pot i j ≤ S i j - b i * Gh i j)
    (p : CPath n J js a c Dset) : Pot 0 js ≤ p.cost b Gh := by
  have key : ∀ m i, i + m = p.q → Pot i (p.j i) ≤ p.scost b Gh i := by
    intro m
    induction m with
    | zero =>
      intro i hi
      rw [Nat.add_zero] at hi
      subst hi
      unfold CPath.scost
      rw [Finset.Ico_self, Finset.sum_empty, zero_add]
      exact hE _ p.hq _ (p.hJ _ le_rfl) p.hqD
    | succ m ih =>
      intro i hi
      have hiq : i < p.q := by omega
      have h1 := ih (i + 1) (by omega)
      unfold CPath.scost at h1 ⊢
      rw [Finset.sum_eq_sum_Ico_succ_bot hiq, add_assoc]
      have hi1n : i + 1 < n := by have := p.hq; omega
      have hjJ : p.j i ≤ J := p.hJ i hiq.le
      have hj1J : p.j (i + 1) ≤ J := p.hJ (i + 1) hiq
      have hbd := p.hbound (i + 1) (by omega) hiq
      have hs1 := hS1 i hi1n (p.j (i + 1)) hj1J hbd.1 hbd.2
      have hs2 := S_mono (hS2 i hi1n) (p.j i) (p.j (i + 1)) (p.hmono i hiq) hj1J
      have hb := hB i hi1n (p.j i) hjJ
      have e := mul_sub (b i) (Gh (i + 1) (p.j (i + 1))) (Gh i (p.j i))
      linarith
  have := key p.q 0 (by omega)
  rwa [p.hj0] at this

/-! ### What the checker establishes, cell by cell -/

theorem nextOK_spec {ss : List Int} {sj : Int} (h : nextOK ss sj = true) :
    ∀ s', ss[0]? = some s' → sj ≤ s' := by
  intro s' hs'
  cases ss with
  | nil => simp at hs'
  | cons s₁ _ =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hs'
    subst hs'
    simpa [nextOK] using h

theorem cellsFull_spec {tp b : Int} {a c : ℕ} {inD : Bool} :
    ∀ (j0 : ℕ) (G : List (Int × Int)) (P S : List Int) (G' : List (Int × Int)) (P' : List Int),
    cellsFull tp b a c inD j0 G P S G' P' = true →
    (P.length = G.length ∧ S.length = G.length ∧ G'.length = G.length ∧ P'.length = G.length) ∧
    ∀ (m : ℕ) g pj sj g' p', G[m]? = some g → P[m]? = some pj → S[m]? = some sj → G'[m]? = some g' →
      P'[m]? = some p' →
      (inD = true → pj * tp ≤ b * tp - mulHi b g) ∧
      (a ≤ j0 + m → j0 + m ≤ c → sj * tp ≤ mulLo b g' + p' * tp) ∧
      (∀ s', S[m + 1]? = some s' → sj ≤ s') ∧
      pj * tp ≤ sj * tp - mulHi b g := by
  intro j0 G
  induction G generalizing j0 with
  | nil =>
    intro P S G' P' h
    cases P <;> cases S <;> cases G' <;> cases P' <;> simp [cellsFull] at h ⊢
  | cons g gs ih =>
    intro P S G' P' h
    cases P with
    | nil => simp [cellsFull] at h
    | cons pj ps =>
    cases S with
    | nil => simp [cellsFull] at h
    | cons sj ss =>
    cases G' with
    | nil => simp [cellsFull] at h
    | cons g' gs' =>
    cases P' with
    | nil => simp [cellsFull] at h
    | cons p' ps' =>
    simp only [cellsFull, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨hE, hS1⟩, hS2⟩, hB⟩, hrest⟩ := h
    obtain ⟨hlen, hcells⟩ := ih (j0 + 1) ps ss gs' ps' hrest
    refine ⟨by simp only [List.length_cons]; omega, ?_⟩
    intro m
    cases m with
    | zero =>
      intro g₀ pj₀ sj₀ g'₀ p'₀ hg hp hs hg' hp'
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hg hp hs hg' hp'
      subst hg hp hs hg' hp'
      refine ⟨?_, ?_, ?_, by simpa using hB⟩
      · intro hD
        rw [hD] at hE
        simpa using hE
      · intro h1 h2
        rw [Nat.add_zero] at h1 h2
        have : (decide (a ≤ j0) && decide (j0 ≤ c)) = true := by simp [h1, h2]
        rw [this] at hS1
        simpa using hS1
      · intro s' hs'
        exact nextOK_spec hS2 s' (by simpa using hs')
    | succ m =>
      intro g₀ pj₀ sj₀ g'₀ p'₀ hg hp hs hg' hp'
      simp only [List.getElem?_cons_succ] at hg hp hs hg' hp'
      have := hcells m g₀ pj₀ sj₀ g'₀ p'₀ hg hp hs hg' hp'
      rw [show j0 + 1 + m = j0 + (m + 1) by omega] at this
      refine ⟨this.1, this.2.1, ?_, this.2.2.2⟩
      intro s' hs'
      exact this.2.2.1 s' (by simpa using hs')

theorem cellsEnd_spec {tp b : Int} {inD : Bool} :
    ∀ (G : List (Int × Int)) (P : List Int), cellsEnd tp b inD G P = true →
    P.length = G.length ∧
    ∀ (m : ℕ) g pj, G[m]? = some g → P[m]? = some pj → inD = true → pj * tp ≤ b * tp - mulHi b g := by
  intro G
  induction G with
  | nil =>
    intro P h
    cases P <;> simp [cellsEnd] at h ⊢
  | cons g gs ih =>
    intro P h
    cases P with
    | nil => simp [cellsEnd] at h
    | cons pj ps =>
    simp only [cellsEnd, Bool.and_eq_true] at h
    obtain ⟨hE, hrest⟩ := h
    obtain ⟨hlen, hcells⟩ := ih ps hrest
    refine ⟨by simp only [List.length_cons]; omega, ?_⟩
    intro m
    cases m with
    | zero =>
      intro g₀ pj₀ hg hp hD
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hg hp
      subst hg hp
      rw [hD] at hE
      simpa using hE
    | succ m =>
      intro g₀ pj₀ hg hp hD
      simp only [List.getElem?_cons_succ] at hg hp
      exact hcells m g₀ pj₀ hg hp hD

/-- `walk` checks every adjacent pair with `cellsFull` and the last band with `cellsEnd`. -/
theorem walk_spec (tp : Int) (lastInD : Bool) :
    ∀ (cur : Band) (rest : List Band), walk tp lastInD cur rest = true →
    ∀ (i : ℕ) (B : Band), (cur :: rest)[i]? = some B →
      (∀ B', (cur :: rest)[i + 1]? = some B' →
        cellsFull tp B.b B'.a B'.c B'.inD 0 B.G B.P B.S B'.G B'.P = true) ∧
      ((cur :: rest)[i + 1]? = none → cellsEnd tp B.b lastInD B.G B.P = true) := by
  intro cur rest
  induction rest generalizing cur with
  | nil =>
    intro h i B hB
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hB
      subst hB
      refine ⟨fun B' h' => by simp at h', fun _ => ?_⟩
      simpa [walk] using h
    | succ i => simp at hB
  | cons nxt rest ih =>
    intro h i B hB
    simp only [walk, Bool.and_eq_true] at h
    obtain ⟨hfull, hrest⟩ := h
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hB
      subst hB
      refine ⟨fun B' h' => ?_, fun h' => by simp at h'⟩
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h'
      subst h'
      exact hfull
    | succ i =>
      simp only [List.getElem?_cons_succ] at hB ⊢
      exact ih nxt hrest i B hB

/-! ### From literal to real inequalities -/

theorem mulLo_le {p : ℕ} {b : Int} {g : Int × Int} {x : ℝ}
    (hg : (g.1 : ℝ) ≤ x * 2 ^ p ∧ x * 2 ^ p ≤ (g.2 : ℝ)) :
    ((mulLo b g : Int) : ℝ) ≤ (b : ℝ) * (x * 2 ^ p) := by
  unfold mulLo
  split_ifs with hb
  · push_cast
    exact mul_le_mul_of_nonneg_left hg.1 (by exact_mod_cast hb)
  · push_cast
    exact mul_le_mul_of_nonpos_left hg.2 (by push Not at hb; exact_mod_cast hb.le)

theorem mulHi_ge {p : ℕ} {b : Int} {g : Int × Int} {x : ℝ}
    (hg : (g.1 : ℝ) ≤ x * 2 ^ p ∧ x * 2 ^ p ≤ (g.2 : ℝ)) :
    (b : ℝ) * (x * 2 ^ p) ≤ ((mulHi b g : Int) : ℝ) := by
  unfold mulHi
  split_ifs with hb
  · push_cast
    exact mul_le_mul_of_nonneg_left hg.2 (by exact_mod_cast hb)
  · push_cast
    exact mul_le_mul_of_nonpos_left hg.1 (by push Not at hb; exact_mod_cast hb.le)

/-- The scale as an integer. -/
def tpOf (p : ℕ) : Int := ((2 ^ p : ℕ) : Int)

theorem tpOf_cast (p : ℕ) : ((tpOf p : Int) : ℝ) = 2 ^ p := by simp [tpOf]

/-- An enclosure `[g.1, g.2]/2^p ∋ x`, rescaled. -/
theorem encl_scale {p : ℕ} {g : Int × Int} {x : ℝ}
    (hg : (g.1 : ℝ) / 2 ^ p ≤ x ∧ x ≤ (g.2 : ℝ) / 2 ^ p) :
    (g.1 : ℝ) ≤ x * 2 ^ p ∧ x * 2 ^ p ≤ (g.2 : ℝ) := by
  have h2p : (0 : ℝ) < 2 ^ p := by positivity
  exact ⟨(div_le_iff₀ h2p).1 hg.1, (le_div_iff₀ h2p).1 hg.2⟩

/-- (E) over the reals. -/
theorem E_real {p : ℕ} {b pj : Int} {g : Int × Int} {x : ℝ}
    (hg : (g.1 : ℝ) / 2 ^ p ≤ x ∧ x ≤ (g.2 : ℝ) / 2 ^ p)
    (h : pj * tpOf p ≤ b * tpOf p - mulHi b g) :
    (pj : ℝ) / 2 ^ p ≤ (b : ℝ) / 2 ^ p * (1 - x) := by
  have h2p : (0 : ℝ) < 2 ^ p := by positivity
  have hcast : (pj : ℝ) * 2 ^ p ≤ (b : ℝ) * 2 ^ p - ((mulHi b g : Int) : ℝ) := by
    have := (Int.cast_le (R := ℝ)).2 h
    push_cast [tpOf] at this
    exact this
  have hm := mulHi_ge (b := b) (encl_scale hg)
  rw [div_le_iff₀ h2p, show (b : ℝ) / 2 ^ p * (1 - x) * 2 ^ p = (b : ℝ) * (1 - x) by field_simp]
  have e : (b : ℝ) * (1 - x) * 2 ^ p = (b : ℝ) * 2 ^ p - (b : ℝ) * (x * 2 ^ p) := by ring
  exact le_of_mul_le_mul_right (by linarith) h2p

/-- (S1) over the reals. -/
theorem S1_real {p : ℕ} {b sj p' : Int} {g' : Int × Int} {x' : ℝ}
    (hg : (g'.1 : ℝ) / 2 ^ p ≤ x' ∧ x' ≤ (g'.2 : ℝ) / 2 ^ p)
    (h : sj * tpOf p ≤ mulLo b g' + p' * tpOf p) :
    (sj : ℝ) / 2 ^ p ≤ (b : ℝ) / 2 ^ p * x' + (p' : ℝ) / 2 ^ p := by
  have h2p : (0 : ℝ) < 2 ^ p := by positivity
  have hcast : (sj : ℝ) * 2 ^ p ≤ ((mulLo b g' : Int) : ℝ) + (p' : ℝ) * 2 ^ p := by
    have := (Int.cast_le (R := ℝ)).2 h
    push_cast [tpOf] at this
    exact this
  have hm := mulLo_le (b := b) (encl_scale hg)
  rw [div_le_iff₀ h2p, show ((b : ℝ) / 2 ^ p * x' + (p' : ℝ) / 2 ^ p) * 2 ^ p =
    (b : ℝ) * x' + p' by field_simp]
  have e : ((b : ℝ) * x' + p') * 2 ^ p = (b : ℝ) * (x' * 2 ^ p) + (p' : ℝ) * 2 ^ p := by ring
  exact le_of_mul_le_mul_right (by linarith) h2p

/-- (B) over the reals. -/
theorem B_real {p : ℕ} {b pj sj : Int} {g : Int × Int} {x : ℝ}
    (hg : (g.1 : ℝ) / 2 ^ p ≤ x ∧ x ≤ (g.2 : ℝ) / 2 ^ p)
    (h : pj * tpOf p ≤ sj * tpOf p - mulHi b g) :
    (pj : ℝ) / 2 ^ p ≤ (sj : ℝ) / 2 ^ p - (b : ℝ) / 2 ^ p * x := by
  have h2p : (0 : ℝ) < 2 ^ p := by positivity
  have hcast : (pj : ℝ) * 2 ^ p ≤ (sj : ℝ) * 2 ^ p - ((mulHi b g : Int) : ℝ) := by
    have := (Int.cast_le (R := ℝ)).2 h
    push_cast [tpOf] at this
    exact this
  have hm := mulHi_ge (b := b) (encl_scale hg)
  rw [div_le_iff₀ h2p, show ((sj : ℝ) / 2 ^ p - (b : ℝ) / 2 ^ p * x) * 2 ^ p =
    (sj : ℝ) - b * x by field_simp]
  have e : ((sj : ℝ) - b * x) * 2 ^ p = (sj : ℝ) * 2 ^ p - (b : ℝ) * (x * 2 ^ p) := by ring
  exact le_of_mul_le_mul_right (by linarith) h2p

/-! ### The bridge -/

/-- The paper's path is a certificate path when the certificate's `a, c, 𝒟` are at least as
permissive and `j_s ≤ J`. -/
def toCPath {d : ℕ} (P : DPData) (a' c' : ℕ → ℕ) (D' : ℕ → Prop)
    (ha : ∀ i, 1 ≤ i → i < P.n → a' i ≤ P.a d i) (hc : ∀ i, 1 ≤ i → i < P.n → P.c i ≤ c' i)
    (hD : ∀ i, 1 ≤ i → i ≤ P.n → i ∈ P.D → D' i) (hjs : P.js ≤ P.J) (p : P.Path d) :
    CPath P.n P.J P.js a' c' D' where
  q := p.q
  hq := p.hq
  hqD := hD _ (by omega) (by have := p.hq; omega) p.hqD
  j := p.j
  hj0 := p.hj0
  hmono := p.hmono
  hbound := fun i h1 hq =>
    ⟨(ha i h1 (by have := p.hq; omega)).trans (p.hbound i h1 hq).1,
      (p.hbound i h1 hq).2.trans (hc i h1 (by have := p.hq; omega))⟩
  hJ := fun i hi => by
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · rw [p.hj0]; exact hjs
    · exact (p.hbound i hpos hi).2.trans (min_le_left _ _)

theorem cost_toCPath {d : ℕ} (P : DPData) (a' c' : ℕ → ℕ) (D' : ℕ → Prop) (ha hc hD hjs)
    (p : P.Path d) :
    (toCPath (d := d) P a' c' D' ha hc hD hjs p).cost P.b P.Ghat = P.cost p := by
  unfold CPath.cost CPath.scost DPData.cost
  rw [Finset.range_eq_Ico]
  rfl

/-- The certificate's `𝒟`: band `i`'s bit for `i < n`, the last bit at `i = n`. -/
def DC (C : DPCert) (i : ℕ) : Prop :=
  if i = C.bands.length then C.lastInD = true
  else ∃ B : Band, C.bands[i]? = some B ∧ B.inD = true

/-- The certificate's `a_i` (junk `0` off the row — never read: `toCPath` reads it only at
`1 ≤ i < n`). -/
def aC (C : DPCert) (i : ℕ) : ℕ := match C.bands[i]? with | some B => B.a | none => 0

/-- The certificate's `c_i` (as `aC`). -/
def cC (C : DPCert) (i : ℕ) : ℕ := match C.bands[i]? with | some B => B.c | none => 0

/-- The potential, read as a real (junk `0` where absent; read only on the grid, where
`dpCheck` has established presence). -/
noncomputable def PotR (C : DPCert) (i j : ℕ) : ℝ :=
  match C.bands[i]? with
  | some B => match B.P[j]? with | some x => (x : ℝ) / 2 ^ C.p | none => 0
  | none => 0

noncomputable def SR (C : DPCert) (i j : ℕ) : ℝ :=
  match C.bands[i]? with
  | some B => match B.S[j]? with | some x => (x : ℝ) / 2 ^ C.p | none => 0
  | none => 0

theorem PotR_eq {C : DPCert} {i j : ℕ} {B : Band} {x : Int} (hB : C.bands[i]? = some B)
    (hx : B.P[j]? = some x) : PotR C i j = (x : ℝ) / 2 ^ C.p := by
  simp [PotR, hB, hx]

theorem SR_eq {C : DPCert} {i j : ℕ} {B : Band} {x : Int} (hB : C.bands[i]? = some B)
    (hx : B.S[j]? = some x) : SR C i j = (x : ℝ) / 2 ^ C.p := by
  simp [SR, hB, hx]

/-- Every band's lists have length `J + 1` (`S` only off the last band): the lockstep walks
propagate `|Ĝ_0| = J + 1`. -/
theorem lengths_of_walk (tp : Int) (lastInD : Bool) (b0 : Band) (rest : List Band)
    (hw : walk tp lastInD b0 rest = true) (J : ℕ) (h0 : b0.G.length = J + 1) :
    ∀ (i : ℕ) (B : Band), (b0 :: rest)[i]? = some B →
      B.G.length = J + 1 ∧ B.P.length = J + 1 ∧
        (i + 1 < (b0 :: rest).length → B.S.length = J + 1) := by
  have hspec := walk_spec tp lastInD b0 rest hw
  -- the `G`-length first, by induction along the row
  have hG : ∀ (i : ℕ) (B : Band), (b0 :: rest)[i]? = some B → B.G.length = J + 1 := by
    intro i
    induction i with
    | zero =>
      intro B hB
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hB
      subst hB
      exact h0
    | succ i ih =>
      intro B hB
      have hlt : i + 1 < (b0 :: rest).length := (List.getElem?_eq_some_iff.1 hB).1
      obtain ⟨Bp, hBp⟩ : ∃ Bp, (b0 :: rest)[i]? = some Bp :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
      have hfull := (hspec i Bp hBp).1 B hB
      exact ((cellsFull_spec _ _ _ _ _ _ hfull).1.2.2.1).trans (ih Bp hBp)
  intro i B hB
  have hGB := hG i B hB
  refine ⟨hGB, ?_, ?_⟩
  · rcases hnext : (b0 :: rest)[i + 1]? with _ | B'
    · exact ((cellsEnd_spec _ _ ((hspec i B hB).2 hnext)).1).trans hGB
    · exact ((cellsFull_spec _ _ _ _ _ _ ((hspec i B hB).1 B' hnext)).1.1).trans hGB
  · intro hlt
    obtain ⟨B', hB'⟩ : ∃ B', (b0 :: rest)[i + 1]? = some B' :=
      ⟨_, List.getElem?_eq_getElem hlt⟩
    exact ((cellsFull_spec _ _ _ _ _ _ ((hspec i B hB).1 B' hB')).1.2.1).trans hGB

/-- **The bridge**: `dpCheck C = true`, with `P` a `DPData` whose literals are read off `C`
(`b` exactly, `Ĝ` inside the enclosures, `s` and `Δ` as one-sided bounds, `n, J, j_s` equal) and
whose `a, c, 𝒟` are at least as restrictive as `C`'s, gives
`target/2^p ≤ s + cost(p) − Δ` for every path `p` of `P`. -/
theorem dpCheck_sound {d : ℕ} (C : DPCert) (hC : dpCheck C = true) (P : DPData)
    (hn : P.n = C.bands.length) (hJ : P.J = C.J) (hjs : P.js = C.js)
    (hb : ∀ (i : ℕ) (B : Band), C.bands[i]? = some B → P.b i = (B.b : ℝ) / 2 ^ C.p)
    (hG : ∀ (i j : ℕ) (B : Band) (g : Int × Int), C.bands[i]? = some B → B.G[j]? = some g →
      (g.1 : ℝ) / 2 ^ C.p ≤ P.Ghat i j ∧ P.Ghat i j ≤ (g.2 : ℝ) / 2 ^ C.p)
    (ha : ∀ (i : ℕ) (B : Band), 1 ≤ i → C.bands[i]? = some B → B.a ≤ P.a d i)
    (hc : ∀ (i : ℕ) (B : Band), 1 ≤ i → C.bands[i]? = some B → P.c i ≤ B.c)
    (hD : ∀ (i : ℕ) (B : Band), 1 ≤ i → C.bands[i]? = some B → i ∈ P.D → B.inD = true)
    (hDn : C.bands.length ∈ P.D → C.lastInD = true)
    (hs : (C.s : ℝ) / 2 ^ C.p ≤ P.s) (hΔ : P.Delta d ≤ (C.deltaHi : ℝ) / 2 ^ C.p) :
    ∀ p : P.Path d, (C.target : ℝ) / 2 ^ C.p ≤ P.s + P.cost p - P.Delta d := by
  intro p
  unfold dpCheck at hC
  rcases hbands : C.bands with _ | ⟨b0, rest⟩
  · rw [hbands] at hC; simp at hC
  rw [hbands] at hC
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hC
  obtain ⟨⟨hlen0, hp0⟩, hw⟩ := hC
  rcases hp0' : b0.P[C.js]? with _ | p0
  · rw [hp0'] at hp0; simp at hp0
  rw [hp0'] at hp0
  simp only [decide_eq_true_eq] at hp0
  have hw' : walk (tpOf C.p) C.lastInD b0 rest = true := hw
  have h2p : (0 : ℝ) < 2 ^ C.p := by positivity
  have hlens := lengths_of_walk (tpOf C.p) C.lastInD b0 rest hw' C.J hlen0
  have hspec := walk_spec (tpOf C.p) C.lastInD b0 rest hw'
  have hlenrow : (b0 :: rest).length = P.n := by rw [hn, hbands]
  -- lookups on the grid
  have look : ∀ (i : ℕ) (B : Band), (b0 :: rest)[i]? = some B → ∀ j ≤ P.J,
      ∃ g pj, B.G[j]? = some g ∧ B.P[j]? = some pj := by
    intro i B hB j hj
    obtain ⟨hG, hP, -⟩ := hlens i B hB
    exact ⟨_, _, List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)⟩
  have lookS : ∀ (i : ℕ) (B : Band), (b0 :: rest)[i]? = some B → i + 1 < P.n → ∀ j ≤ P.J,
      ∃ sj, B.S[j]? = some sj := by
    intro i B hB hi j hj
    obtain ⟨-, -, hS⟩ := hlens i B hB
    exact ⟨_, List.getElem?_eq_getElem (by rw [hS (by omega)]; omega)⟩
  have lookB : ∀ i < P.n, ∃ B, (b0 :: rest)[i]? = some B := fun i hi =>
    ⟨_, List.getElem?_eq_getElem (by omega)⟩
  -- the real Bellman inequalities on the grid
  have hE : ∀ i < P.n, ∀ j ≤ P.J, DC C (i + 1) → PotR C i j ≤ P.b i * (1 - P.Ghat i j) := by
    intro i hi j hj hDi
    obtain ⟨B, hB⟩ := lookB i hi
    obtain ⟨g, pj, hg, hpj⟩ := look i B hB j hj
    have hBC : C.bands[i]? = some B := by rw [hbands]; exact hB
    rw [PotR_eq hBC hpj, hb i B hBC]
    refine E_real (hG i j B g hBC hg) ?_
    unfold DC at hDi
    rw [hbands] at hDi
    split_ifs at hDi with hin
    · have hnone : (b0 :: rest)[i + 1]? = none := List.getElem?_eq_none_iff.2 (by omega)
      exact (cellsEnd_spec _ _ ((hspec i B hB).2 hnone)).2 j g pj hg hpj hDi
    · obtain ⟨B', hB', hB'D⟩ := hDi
      have hi1 : i + 1 < P.n := by
        have := (List.getElem?_eq_some_iff.1 hB').1; omega
      obtain ⟨sj, hsj⟩ := lookS i B hB hi1 j hj
      obtain ⟨g', p', hg', hp'⟩ := look (i + 1) B' hB' j hj
      exact ((cellsFull_spec _ _ _ _ _ _ ((hspec i B hB).1 B' hB')).2 j g pj sj g' p' hg hpj hsj
        hg' hp').1 hB'D
  have hS1 : ∀ i, i + 1 < P.n → ∀ j ≤ P.J, aC C (i + 1) ≤ j → j ≤ cC C (i + 1) →
      SR C i j ≤ P.b i * P.Ghat (i + 1) j + PotR C (i + 1) j := by
    intro i hi j hj hja hjc
    obtain ⟨B, hB⟩ := lookB i (by omega)
    obtain ⟨B', hB'⟩ := lookB (i + 1) hi
    obtain ⟨g, pj, hg, hpj⟩ := look i B hB j hj
    obtain ⟨sj, hsj⟩ := lookS i B hB hi j hj
    obtain ⟨g', p', hg', hp'⟩ := look (i + 1) B' hB' j hj
    have hBC : C.bands[i]? = some B := by rw [hbands]; exact hB
    have hB'C : C.bands[i + 1]? = some B' := by rw [hbands]; exact hB'
    rw [SR_eq hBC hsj, PotR_eq hB'C hp', hb i B hBC]
    refine S1_real (hG (i + 1) j B' g' hB'C hg') ?_
    simp only [aC, cC, hB'C] at hja hjc
    have := ((cellsFull_spec _ _ _ _ _ _ ((hspec i B hB).1 B' hB')).2 j g pj sj g' p' hg hpj hsj
      hg' hp').2.1
    rw [Nat.zero_add] at this
    exact this hja hjc
  have hS2 : ∀ i, i + 1 < P.n → ∀ j < P.J, SR C i j ≤ SR C i (j + 1) := by
    intro i hi j hj
    obtain ⟨B, hB⟩ := lookB i (by omega)
    obtain ⟨B', hB'⟩ := lookB (i + 1) hi
    obtain ⟨g, pj, hg, hpj⟩ := look i B hB j hj.le
    obtain ⟨sj, hsj⟩ := lookS i B hB hi j hj.le
    obtain ⟨sj', hsj'⟩ := lookS i B hB hi (j + 1) hj
    obtain ⟨g', p', hg', hp'⟩ := look (i + 1) B' hB' j hj.le
    have hBC : C.bands[i]? = some B := by rw [hbands]; exact hB
    rw [SR_eq hBC hsj, SR_eq hBC hsj']
    have := ((cellsFull_spec _ _ _ _ _ _ ((hspec i B hB).1 B' hB')).2 j g pj sj g' p' hg hpj hsj
      hg' hp').2.2.1 sj' hsj'
    exact div_le_div_of_nonneg_right (by exact_mod_cast this) h2p.le
  have hB : ∀ i, i + 1 < P.n → ∀ j ≤ P.J, PotR C i j ≤ SR C i j - P.b i * P.Ghat i j := by
    intro i hi j hj
    obtain ⟨B, hB⟩ := lookB i (by omega)
    obtain ⟨B', hB'⟩ := lookB (i + 1) hi
    obtain ⟨g, pj, hg, hpj⟩ := look i B hB j hj
    obtain ⟨sj, hsj⟩ := lookS i B hB hi j hj
    obtain ⟨g', p', hg', hp'⟩ := look (i + 1) B' hB' j hj
    have hBC : C.bands[i]? = some B := by rw [hbands]; exact hB
    rw [SR_eq hBC hsj, PotR_eq hBC hpj, hb i B hBC]
    refine B_real (hG i j B g hBC hg) ?_
    exact ((cellsFull_spec _ _ _ _ _ _ ((hspec i B hB).1 B' hB')).2 j g pj sj g' p' hg hpj hsj
      hg' hp').2.2.2
  -- the paper's path as a certificate path
  have ha' : ∀ i, 1 ≤ i → i < P.n → aC C i ≤ P.a d i := by
    intro i h1 hi
    obtain ⟨B, hB⟩ := lookB i hi
    have hBC : C.bands[i]? = some B := by rw [hbands]; exact hB
    simp only [aC, hBC]
    exact ha i B h1 hBC
  have hc' : ∀ i, 1 ≤ i → i < P.n → P.c i ≤ cC C i := by
    intro i h1 hi
    obtain ⟨B, hB⟩ := lookB i hi
    have hBC : C.bands[i]? = some B := by rw [hbands]; exact hB
    simp only [cC, hBC]
    exact hc i B h1 hBC
  have hD' : ∀ i, 1 ≤ i → i ≤ P.n → i ∈ P.D → DC C i := by
    intro i h1 hi hiD
    unfold DC
    split_ifs with hin
    · exact hDn (hin ▸ hiD)
    · obtain ⟨B, hB⟩ := lookB i (by omega)
      have hBC : C.bands[i]? = some B := by rw [hbands]; exact hB
      exact ⟨B, hBC, hD i B h1 hBC hiD⟩
  have hjs' : P.js ≤ P.J := by
    have := (List.getElem?_eq_some_iff.1 hp0').1
    obtain ⟨-, hP0, -⟩ := hlens 0 b0 rfl
    omega
  have hpath := cost_ge_potential (n := P.n) (J := P.J) (js := P.js) (a := aC C) (c := cC C)
    (Dset := DC C) P.b P.Ghat (PotR C) (SR C) hE hS1 hS2 hB
    (toCPath (d := d) P (aC C) (cC C) (DC C) ha' hc' hD' hjs' p)
  rw [cost_toCPath] at hpath
  have hPot0 : PotR C 0 P.js = (p0 : ℝ) / 2 ^ C.p := PotR_eq (by rw [hbands]; rfl) (hjs ▸ hp0')
  rw [hPot0] at hpath
  have hp0R : (C.target : ℝ) / 2 ^ C.p ≤ (C.s : ℝ) / 2 ^ C.p + (p0 : ℝ) / 2 ^ C.p -
      (C.deltaHi : ℝ) / 2 ^ C.p := by
    rw [← add_div, ← sub_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hp0) h2p.le
  linarith

/-- **A certified row.** `dpCheck C = true` plus the semantic hypotheses of `dpCheck_sound` give
`target/2^p ≤ ∫ φ(α_E) dω` for every `E` in the class, through `dp_sound_path` (`Small/DPShadow.lean`). -/
theorem dp_row_sound {d : ℕ} (hd : 3 ≤ d) (C : DPCert) (hC : dpCheck C = true) (P : DPData)
    (ℰ : Set (Finset (E d))) (hP : P.Valid d ℰ)
    (hn : P.n = C.bands.length) (hJ : P.J = C.J) (hjs : P.js = C.js)
    (hb : ∀ (i : ℕ) (B : Band), C.bands[i]? = some B → P.b i = (B.b : ℝ) / 2 ^ C.p)
    (hG : ∀ (i j : ℕ) (B : Band) (g : Int × Int), C.bands[i]? = some B → B.G[j]? = some g →
      (g.1 : ℝ) / 2 ^ C.p ≤ P.Ghat i j ∧ P.Ghat i j ≤ (g.2 : ℝ) / 2 ^ C.p)
    (ha : ∀ (i : ℕ) (B : Band), 1 ≤ i → C.bands[i]? = some B → B.a ≤ P.a d i)
    (hc : ∀ (i : ℕ) (B : Band), 1 ≤ i → C.bands[i]? = some B → P.c i ≤ B.c)
    (hD : ∀ (i : ℕ) (B : Band), 1 ≤ i → C.bands[i]? = some B → i ∈ P.D → B.inD = true)
    (hDn : C.bands.length ∈ P.D → C.lastInD = true)
    (hs : (C.s : ℝ) / 2 ^ C.p ≤ P.s) (hΔ : P.Delta d ≤ (C.deltaHi : ℝ) / 2 ^ C.p) :
    ∀ Ecode ∈ ℰ, (C.target : ℝ) / 2 ^ C.p ≤ ∫ u, P.φ (alphaE Ecode (u : E d)) ∂(omega d) := by
  intro Ecode hE
  obtain ⟨p, hp⟩ := dp_sound_path hd P ℰ hP Ecode hE
  exact (dpCheck_sound C hC P hn hJ hjs hb hG ha hc hD hDn hs hΔ p).trans hp

end Sausage.Small.DP
