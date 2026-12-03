module

public import SausageLean.Cert.Psi1
public import SausageLean.Cert1D.PairAcute
public import SausageLean.Cert1D.GhatClosed
public import SausageLean.KeyProp

@[expose] public section

/-!
# The kernel certificate for `Γ₂ > 0` on `[γ₀, 90°]` at general `d`

The `d`-parametric checker for the certified half of the pair bound `Γ₂ > 0`; the per-`d`
instances (`d = 5, 6, 7`) belong to the full formalization.

**The reduction.** For a pair of unit vectors at angle `γ ∈ (0, π/2]` (`PairAcute.lean`,
`Mnear_pair_acute`): `𝔐({η, η′}, 2) = (K_d/π) ∫_0^{γ/2} Ĝ − γ/π`, with `Ĝ ≥ 1` everywhere
(`one_le_Ghat`) and `Ĝ = GhatCF d` on `(0, π/4]` (`GhatClosed.lean`, `Ghat_eq_cf`). So the
certificate is a Riemann lower sum of `Ĝ` on `[0, γ/2]`: boxes `[i h, (i+1) h] / 2^p`, each with
the lower end of `GhatCF`'s interval enclosure (floored at `1`; `1` on the first box, which
contains `0`, and wherever a division guard fails), accumulated as the prefix sums `T_i` at
scale `2^p` (`walk`). A `γ`-panel `[2 i h, 2 (i + P) h] / 2^p` is certified when
`K.lo · T_i > 2 (i + P) 2^{2p}` (`verdict`), which says `K_d ∫_0^{i h / 2^p} Ĝ > 2 (i + P) h / 2^p`,
the panel's right end; since `∫_0^{γ/2} Ĝ` is non-decreasing in `γ`, every `γ` in the panel then
has `𝔐 > 0`. The panels start at `2 n₀ h / 2^p ≤ γ₀` (checked through `cos(2 n₀ h / 2^p) ≥ 3/4`)
and the last one ends past `π/2` (`gamma2Guards`); `N` panels of `P` boxes.

In words: a panel is certified when the kernel's lower bound of
`K_d ∫_0^{γ_lo/2} Ĝ` is greater than the panel's right end `γ_hi`, i.e. when the lower bound of
`π · 𝔐` over the whole panel is greater than zero.
-/

open Real Sausage.Cert Sausage.Cert.DI MeasureTheory InnerProductGeometry Sausage

namespace Sausage.Cert1D

/-! ### `GhatCF` on an `m`-interval -/

/-- `GhatCF d` on the interval `X ∋ m`, guarded on its three divisions. -/
def ghatCFDI (p m d : Nat) (X : DI) : DI × Bool :=
  let c := cosC p m X
  let s := sinC p m X
  let q := sqrtNN p (cosC p m (add X X))
  let t1 := divG p (pow p q (d - 2)) (pow p c d)
  let r := divG p q c
  let t2 := divG p (sub (ofInt p 1) (pow p r.1 (d - 2))) (pow p s 2)
  (add t1.1 t2.1, t1.2 && r.2 && t2.2)

theorem mem_ghatCFDI {p m d : Nat} {X : DI} {x : ℝ} (hX : Mem p X x)
    (hg : (ghatCFDI p m d X).2 = true) : Mem p (ghatCFDI p m d X).1 (GhatCF d x) := by
  unfold ghatCFDI at hg ⊢
  simp only [Bool.and_eq_true] at hg
  unfold GhatCF
  have hc := mem_cosC (m := m) hX
  have hs := mem_sinC (m := m) hX
  have h2x : Mem p (add X X) (2 * x) := by
    have := mem_add hX hX
    rwa [two_mul]
  have hq := mem_sqrtNN (mem_cosC (m := m) h2x)
  have h1 : Mem p (ofInt p 1) 1 := by simpa using mem_ofInt p 1
  exact mem_add (mem_divG (mem_pow hq (d - 2)) (mem_pow hc d) hg.1.1)
    (mem_divG (mem_sub h1 (mem_pow (mem_divG hq hc hg.1.2) (d - 2))) (mem_pow hs 2) hg.2)

/-! ### One box -/

/-- The floor of an enclosure at `1` (scale `p`); `1` when its guard failed. -/
def boxLoOf (p : Nat) (e : DI × Bool) : Int :=
  if e.2 then imax e.1.lo (twoPow p) else twoPow p

/-- A lower bound of `Ĝ` on the box `[i h, (i + 1) h] / 2^p`, at scale `p`: the closed form's
enclosure floored at `1`; `1` on the first box (which contains `0`, where the closed form does
not apply) and wherever the guard fails. -/
def boxLo (p m d : Nat) (h : Int) (i : Nat) : Int :=
  if i = 0 then twoPow p else boxLoOf p (ghatCFDI p m d ⟨i * h, (i + 1) * h⟩)

theorem twoPow_le_boxLo (p m d : Nat) (h : Int) (i : Nat) : twoPow p ≤ boxLo p m d h i := by
  unfold boxLo boxLoOf
  split_ifs
  · exact le_rfl
  · rw [imax_eq]; exact le_max_right _ _
  · exact le_rfl

/-- **Soundness of one box**: `boxLo / 2^p ≤ Ĝ x` on the box, when the box lies in `[0, π/4]`. -/
theorem boxLo_sound {p m d : Nat} (hd : 3 ≤ d) {h : Int} (hh : 0 < h) (i : Nat)
    (hbox : ((i : ℝ) + 1) * h / 2 ^ p ≤ π / 4) {x : ℝ} (hx0 : (i : ℝ) * h / 2 ^ p ≤ x)
    (hx1 : x ≤ ((i : ℝ) + 1) * h / 2 ^ p) : (boxLo p m d h i : ℝ) / 2 ^ p ≤ Ghat d x := by
  have h2p := twoPow_cast_pos p
  have hone : (twoPow p : ℝ) / 2 ^ p ≤ Ghat d x := by
    rw [twoPow_cast, div_self h2p.ne']; exact one_le_Ghat hd x
  unfold boxLo boxLoOf
  split_ifs with hi hg
  · exact hone
  · rw [imax_eq, Int.cast_max, ← max_div_div_right h2p.le, max_le_iff]
    refine ⟨?_, hone⟩
    have hX : Mem p ⟨(i : Int) * h, ((i : Nat) + 1 : Int) * h⟩ x := by
      constructor <;> push_cast <;> assumption
    have hmem := mem_ghatCFDI (m := m) (d := d) hX hg
    have hhr : (0 : ℝ) < h := by exact_mod_cast hh
    have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hi
    have hxpos : 0 < x := lt_of_lt_of_le (by positivity) hx0
    have hx4 : x ≤ π / 4 := hx1.trans hbox
    rw [← Ghat_eq_cf hd hxpos hx4] at hmem
    exact hmem.1
  · exact hone

/-! ### Prefix sums and the panel verdict -/

/-- The invariant carried by the walk: `T ≥ 0` and `(T / 2^p) (h / 2^p) ≤ ∫_0^{n h / 2^p} Ĝ`. -/
def invT (p d : Nat) (h : Int) (n : Nat) (T : Int) : Prop :=
  0 ≤ T ∧ (T : ℝ) / 2 ^ p * ((h : ℝ) / 2 ^ p) ≤ ∫ x in (0 : ℝ)..((n : ℝ) * h / 2 ^ p), Ghat d x

theorem invT_zero (p d : Nat) (h : Int) : invT p d h 0 0 := by
  refine ⟨le_rfl, ?_⟩
  simp

/-- One box extends the invariant. -/
theorem invT_step {p m d : Nat} (hd : 3 ≤ d) {h : Int} (hh : 0 < h) {n : Nat} {T : Int}
    (hbox : ((n : ℝ) + 1) * h / 2 ^ p ≤ π / 4) (hT : invT p d h n T) :
    invT p d h (n + 1) (T + boxLo p m d h n) := by
  have h2p := twoPow_cast_pos p
  have hhr : (0 : ℝ) < h := by exact_mod_cast hh
  have hb := twoPow_le_boxLo p m d h n
  have hb0 : 0 ≤ boxLo p m d h n := (twoPow_pos p).le.trans hb
  have hT0 := hT.1
  refine ⟨by omega, ?_⟩
  have hc := continuous_Ghat hd
  have hii : ∀ a b : ℝ, IntervalIntegrable (Ghat d) volume a b :=
    fun a b => hc.intervalIntegrable a b
  have hle : (n : ℝ) * h / 2 ^ p ≤ ((n : ℝ) + 1) * h / 2 ^ p := by
    apply div_le_div_of_nonneg_right _ h2p.le
    nlinarith
  rw [Nat.cast_succ, ← intervalIntegral.integral_add_adjacent_intervals (hii _ _) (hii _ _)
    (b := (n : ℝ) * h / 2 ^ p)]
  have hmono : (∫ _ in ((n : ℝ) * h / 2 ^ p)..(((n : ℝ) + 1) * h / 2 ^ p),
      ((boxLo p m d h n : ℝ) / 2 ^ p)) ≤
      ∫ x in ((n : ℝ) * h / 2 ^ p)..(((n : ℝ) + 1) * h / 2 ^ p), Ghat d x := by
    refine intervalIntegral.integral_mono_on hle intervalIntegrable_const (hii _ _)
      fun x hx => ?_
    exact boxLo_sound hd hh n hbox hx.1 hx.2
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  have hw : ((n : ℝ) + 1) * h / 2 ^ p - (n : ℝ) * h / 2 ^ p = (h : ℝ) / 2 ^ p := by ring
  rw [hw] at hmono
  have key : ((T + boxLo p m d h n : ℤ) : ℝ) / 2 ^ p * ((h : ℝ) / 2 ^ p) =
      (T : ℝ) / 2 ^ p * ((h : ℝ) / 2 ^ p) + (h : ℝ) / 2 ^ p * ((boxLo p m d h n : ℝ) / 2 ^ p) := by
    push_cast; ring
  rw [key]
  linarith [hT.2, hmono]

/-- The panel verdict at the box index `i` (panel `[2 i h, 2 (i + P) h] / 2^p`), from the prefix
sum `T` of the boxes below `i`: `K.lo · T > 2 (i + P) · 2^{2p}`. -/
def verdict (p : Nat) (K : DI) (i P : Nat) (T : Int) : Bool :=
  ile (2 * ((i + P : Nat) : Int) * (twoPow p * twoPow p) + 1) (K.lo * T)

/-- What a certified panel says: `2 (i + P) h / 2^p < K_d ∫_0^{i h / 2^p} Ĝ`. -/
def PanelOK (p d : Nat) (K : ℝ) (h : Int) (i P : Nat) : Prop :=
  2 * (((i : ℝ) + P) * h / 2 ^ p) < K * ∫ x in (0 : ℝ)..((i : ℝ) * h / 2 ^ p), Ghat d x

theorem verdict_sound {p d : Nat} {K : DI} (hK : Mem p K (Sausage.K d)) (hKlo : 0 ≤ K.lo)
    {h : Int} (hh : 0 < h) {i P : Nat} {T : Int} (hT : invT p d h i T)
    (hv : verdict p K i P T = true) : PanelOK p d (Sausage.K d) h i P := by
  have h2p := twoPow_cast_pos p
  have hhr : (0 : ℝ) < h := by exact_mod_cast hh
  unfold verdict at hv
  have hv' := (ile_iff _ _).1 hv
  have hvr : 2 * ((i : ℝ) + P) * (2 ^ p * 2 ^ p) < (K.lo : ℝ) * T := by
    have : (((2 * ((i + P : Nat) : Int) * (twoPow p * twoPow p) + 1 : Int)) : ℝ) ≤
        ((K.lo * T : Int) : ℝ) := by exact_mod_cast hv'
    push_cast [twoPow_cast] at this
    linarith
  have hKlo' : (K.lo : ℝ) / 2 ^ p ≤ Sausage.K d := hK.1
  have hKlo0 : (0 : ℝ) ≤ (K.lo : ℝ) / 2 ^ p := div_nonneg (by exact_mod_cast hKlo) h2p.le
  have hT0 : (0 : ℝ) ≤ (T : ℝ) / 2 ^ p := div_nonneg (by exact_mod_cast hT.1) h2p.le
  have hint := hT.2
  unfold PanelOK
  calc 2 * (((i : ℝ) + P) * h / 2 ^ p)
      < (K.lo : ℝ) / 2 ^ p * ((T : ℝ) / 2 ^ p * ((h : ℝ) / 2 ^ p)) := by
        rw [show (K.lo : ℝ) / 2 ^ p * ((T : ℝ) / 2 ^ p * ((h : ℝ) / 2 ^ p)) =
          (K.lo : ℝ) * T * h / (2 ^ p * 2 ^ p * 2 ^ p) by ring,
          show 2 * (((i : ℝ) + P) * h / 2 ^ p) =
          2 * ((i : ℝ) + P) * (2 ^ p * 2 ^ p) * h / (2 ^ p * 2 ^ p * 2 ^ p) by
            field_simp]
        apply div_lt_div_of_pos_right _ (by positivity)
        exact mul_lt_mul_of_pos_right hvr hhr
    _ ≤ Sausage.K d * ∫ x in (0 : ℝ)..((i : ℝ) * h / 2 ^ p), Ghat d x := by
        apply mul_le_mul hKlo' hint (mul_nonneg hT0 (div_nonneg hhr.le h2p.le))
          ((K_pos d).le)

/-! ### The walk over the boxes -/

/-- Walk the boxes `[lo, hi)` with the prefix sum `T` on entry; the verdict is checked at every
box index `i ≥ n₀` with `(i − n₀) % P = 0` (a panel start) against the prefix sum of the boxes
below `i`. Balanced recursion with explicit fuel (depth `fuel` covers `2^fuel` boxes). -/
def walk (p m d : Nat) (K : DI) (h : Int) (n₀ P : Nat) : Nat → Nat → Nat → Int → Int × Bool
  | 0, _, _, T => (T, false)
  | fuel + 1, lo, hi, T =>
    if hi ≤ lo then (T, true)
    else if hi = lo + 1 then
      let ok := if n₀ ≤ lo ∧ (lo - n₀) % P = 0 then verdict p K lo P T else true
      (T + boxLo p m d h lo, ok)
    else
      let r1 := walk p m d K h n₀ P fuel lo ((lo + hi) / 2) T
      let r2 := walk p m d K h n₀ P fuel ((lo + hi) / 2) hi r1.1
      (r2.1, r1.2 && r2.2)

theorem walk_sound {p m d : Nat} (hd : 3 ≤ d) {K : DI} (hK : Mem p K (Sausage.K d))
    (hKlo : 0 ≤ K.lo) {h : Int} (hh : 0 < h) (n₀ P : Nat) (fuel : Nat) :
    ∀ (lo hi : Nat) (T : Int), lo ≤ hi → ((hi : ℝ) * h / 2 ^ p ≤ π / 4) → invT p d h lo T →
      (walk p m d K h n₀ P fuel lo hi T).2 = true →
      invT p d h hi (walk p m d K h n₀ P fuel lo hi T).1 ∧
        ∀ i, lo ≤ i → i < hi → n₀ ≤ i → (i - n₀) % P = 0 →
          PanelOK p d (Sausage.K d) h i P := by
  induction fuel with
  | zero => intro lo hi T _ _ _ hw; simp [walk] at hw
  | succ fuel ih =>
    intro lo hi T hlh hbox hT hw
    by_cases hle : hi ≤ lo
    · have : hi = lo := le_antisymm hle hlh
      subst this
      simp only [walk, le_refl, if_true]
      exact ⟨hT, fun i h1 h2 => by omega⟩
    · by_cases heq : hi = lo + 1
      · subst heq
        simp only [walk, if_neg hle, if_true] at hw ⊢
        have hbox' : ((lo : ℝ) + 1) * h / 2 ^ p ≤ π / 4 := by push_cast at hbox; exact hbox
        refine ⟨invT_step hd hh hbox' hT, fun i h1 h2 h3 h4 => ?_⟩
        have : i = lo := by omega
        subst this
        rw [if_pos ⟨h3, h4⟩] at hw
        exact verdict_sound hK hKlo hh hT hw
      · simp only [walk, if_neg hle, if_neg heq, Bool.and_eq_true] at hw ⊢
        have h2p := twoPow_cast_pos p
        have hhr : (0 : ℝ) < h := by exact_mod_cast hh
        have hmid1 : lo ≤ (lo + hi) / 2 := by omega
        have hmid2 : (lo + hi) / 2 ≤ hi := by omega
        have hmid : (((lo + hi) / 2 : Nat) : ℝ) * h / 2 ^ p ≤ π / 4 := by
          refine le_trans ?_ hbox
          apply div_le_div_of_nonneg_right _ h2p.le
          apply mul_le_mul_of_nonneg_right _ hhr.le
          exact_mod_cast hmid2
        obtain ⟨hT1, hP1⟩ := ih lo ((lo + hi) / 2) T hmid1 hmid hT hw.1
        obtain ⟨hT2, hP2⟩ := ih ((lo + hi) / 2) hi _ hmid2 hbox hT1 hw.2
        refine ⟨hT2, fun i h1 h2 h3 h4 => ?_⟩
        by_cases hi' : i < (lo + hi) / 2
        · exact hP1 i h1 hi' h3 h4
        · exact hP2 i (by omega) h2 h3 h4

/-! ### The covering of `[γ₀, π/2]` -/

/-- Start guard: `cos(2 n₀ h / 2^p) ≥ 3/4` ⟹ `2 n₀ h / 2^p ≤ γ₀`. -/
private lemma aux_g2_start {p m : Nat} {h : Int} {n₀ : Nat}
    (hg0 : ile (3 * twoPow p) (4 * (cosC p m ⟨2 * n₀ * h, 2 * n₀ * h⟩).lo) = true)
    (hπ : 2 * (n₀ : ℝ) * h / 2 ^ p ≤ π) (h0 : 0 ≤ 2 * (n₀ : ℝ) * h / 2 ^ p) :
    2 * (n₀ : ℝ) * h / 2 ^ p ≤ gamma0 := by
  have h2p := twoPow_cast_pos p
  have hc := mem_cosC (p := p) (m := m) (X := ⟨2 * n₀ * h, 2 * n₀ * h⟩)
    (x := 2 * (n₀ : ℝ) * h / 2 ^ p) (by constructor <;> push_cast <;> exact le_rfl)
  have h34 : (3 : ℝ) / 4 ≤ Real.cos (2 * (n₀ : ℝ) * h / 2 ^ p) := by
    refine le_trans ?_ hc.1
    have h' : ((3 * twoPow p : Int) : ℝ) ≤ ((4 * (cosC p m ⟨2 * n₀ * h, 2 * n₀ * h⟩).lo : Int) : ℝ) :=
      Int.cast_le.2 ((ile_iff _ _).1 hg0)
    push_cast [twoPow_cast] at h'
    rw [le_div_iff₀ h2p]
    linarith
  have := Real.arccos_le_arccos h34
  rw [Real.arccos_cos h0 hπ] at this
  exact this

/-- End guard: `π.hi ≤ 4 M h` ⟹ `π/2 ≤ 2 M h / 2^p`. -/
private lemma aux_g2_end {p : Nat} {h : Int} {M : Nat} (hend : ile (piI p).hi (4 * (M : Int) * h) = true) :
    π / 2 ≤ 2 * (M : ℝ) * h / 2 ^ p := by
  have h2p := twoPow_cast_pos p
  have h' : ((piI p).hi : ℝ) ≤ ((4 * (M : Int) * h : Int) : ℝ) := Int.cast_le.2 ((ile_iff _ _).1 hend)
  push_cast at h'
  have := (mem_piI p).2
  rw [le_div_iff₀ h2p] at this
  rw [le_div_iff₀ h2p]
  linarith

/-- Box guard: `4 M h ≤ π.lo` ⟹ `M h / 2^p ≤ π/4`. -/
private lemma aux_g2_box {p : Nat} {h : Int} {M : Nat} (hbox : ile (4 * (M : Int) * h) (piI p).lo = true) :
    (M : ℝ) * h / 2 ^ p ≤ π / 4 := by
  have h2p := twoPow_cast_pos p
  have h' : ((4 * (M : Int) * h : Int) : ℝ) ≤ ((piI p).lo : ℝ) := Int.cast_le.2 ((ile_iff _ _).1 hbox)
  push_cast at h'
  have := (mem_piI p).1
  rw [div_le_iff₀ h2p] at this
  rw [div_le_iff₀ h2p]
  linarith

/-- Panel finding: `γ ∈ [2 n₀ h, 2 (n₀ + N P) h] / 2^p` lies in some panel `[2 (n₀ + k P) h, 2 (n₀ + k P + P) h] / 2^p`, `k < N`. -/
private lemma aux_g2_find {p : Nat} {h : Int} (hh : 0 < h) {n₀ P N : Nat} (hP : 0 < P) (hN : 0 < N) {γ : ℝ}
    (hlo : 2 * (n₀ : ℝ) * h / 2 ^ p ≤ γ) (hhi : γ ≤ 2 * ((n₀ : ℝ) + N * P) * h / 2 ^ p) :
    ∃ k : Nat, k < N ∧ 2 * ((n₀ : ℝ) + k * P) * h / 2 ^ p ≤ γ ∧
      γ ≤ 2 * ((n₀ : ℝ) + k * P + P) * h / 2 ^ p := by
  have hW : (0 : Int) < 2 * P * h := by positivity
  have h2p := twoPow_cast_pos p
  obtain ⟨k, hk, hlo', hhi'⟩ := exists_panel (p := p) hW N (x₁ := γ - 2 * (n₀ : ℝ) * h / 2 ^ p)
    (by linarith) (by
      push_cast
      have e : (N : ℝ) * (2 * P * h) / 2 ^ p = 2 * ((n₀ : ℝ) + N * P) * h / 2 ^ p - 2 * (n₀ : ℝ) * h / 2 ^ p := by ring
      rw [e]; linarith) hN
  refine ⟨k, hk, ?_, ?_⟩
  · push_cast at hlo'
    have e : (k : ℝ) * (2 * P * h) / 2 ^ p = 2 * ((n₀ : ℝ) + k * P) * h / 2 ^ p - 2 * (n₀ : ℝ) * h / 2 ^ p := by ring
    linarith
  · push_cast at hhi'
    have e : ((k : ℝ) + 1) * (2 * P * h) / 2 ^ p = 2 * ((n₀ : ℝ) + k * P + P) * h / 2 ^ p - 2 * (n₀ : ℝ) * h / 2 ^ p := by ring
    linarith


/-- The guards: `0 < h`, `0 ≤ K.lo`, `0 < P`, `0 < N`; the panels start at or below `γ₀`
(`cos(2 n₀ h / 2^p) ≥ 3/4`, so `2 n₀ h / 2^p ≤ arccos(3/4)`); the last panel ends at or past
`π/2` (`π.hi ≤ 4 (n₀ + N P) h`); every box the walk sums lies in `[0, π/4]`
(`4 (n₀ + (N − 1) P + 1) h ≤ π.lo`; the walk runs through the last panel's start box). -/
def gamma2Guards (p m : Nat) (K : DI) (h : Int) (n₀ P N : Nat) : Bool :=
  ile 1 h && ile 0 K.lo && ile 1 P && ile 1 N &&
    ile (3 * twoPow p) (4 * (cosC p m ⟨2 * n₀ * h, 2 * n₀ * h⟩).lo) &&
    ile (piI p).hi (4 * ((n₀ + N * P : Nat) : Int) * h) &&
    ile (4 * ((n₀ + (N - 1) * P + 1 : Nat) : Int) * h) (piI p).lo

/-- **The certificate theorem**: the guards plus an accepted walk over the boxes through the
last panel's start give `0 < 𝔐({η, η′}, 2)` for every pair of distinct unit vectors at angle
`γ ∈ [γ₀, π/2]`, `d ≥ 3`. -/
theorem gamma2_cover_sound {p m d : Nat} (hd : 3 ≤ d) {K : DI} (hK : Mem p K (Sausage.K d))
    {h : Int} {n₀ P N : Nat} (hg : gamma2Guards p m K h n₀ P N = true)
    (hw : (walk p m d K h n₀ P 64 0 (n₀ + (N - 1) * P + 1) 0).2 = true)
    {η η' : E d} (hη : ‖η‖ = 1) (hη' : ‖η'‖ = 1) (hne : η ≠ η')
    (h1 : gamma0 ≤ angle η η') (h2 : angle η η' ≤ π / 2) : 0 < Mnear d {η, η'} 2 := by
  have hp := Real.pi_pos
  have h2p := twoPow_cast_pos p
  unfold gamma2Guards at hg
  simp only [Bool.and_eq_true] at hg
  obtain ⟨⟨⟨⟨⟨⟨hh, hKlo⟩, hP⟩, hN⟩, hg0⟩, hend⟩, hbox⟩ := hg
  have hh' : 0 < h := by have := (ile_iff _ _).1 hh; omega
  have hhr : (0 : ℝ) < h := by exact_mod_cast hh'
  have hKlo' : 0 ≤ K.lo := (ile_iff _ _).1 hKlo
  have hP' : 0 < P := by have := (ile_iff _ _).1 hP; omega
  have hN' : 0 < N := by have := (ile_iff _ _).1 hN; omega
  have hγ0 : 0 < angle η η' := angle_pos_of_unit_ne hη hη' hne
  -- the three guards in real form
  have hboxN := aux_g2_box hbox
  have hbox' := hboxN
  have hend' := aux_g2_end hend
  push_cast at hbox' hend'
  have hn0 : (n₀ : ℝ) * h / 2 ^ p ≤ ((n₀ : ℝ) + ((N - 1 : ℕ) : ℝ) * P + 1) * h / 2 ^ p := by
    apply div_le_div_of_nonneg_right _ h2p.le
    apply mul_le_mul_of_nonneg_right _ hhr.le
    have : (0 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) * P := by positivity
    linarith
  have h0n : (0 : ℝ) ≤ 2 * (n₀ : ℝ) * h / 2 ^ p := by positivity
  have hstart := aux_g2_start hg0 (by
    have e : 2 * (n₀ : ℝ) * h / 2 ^ p = 2 * ((n₀ : ℝ) * h / 2 ^ p) := by ring
    rw [e]; linarith) h0n
  -- the panel containing `γ`
  obtain ⟨k, hk, hi_lo, hi_hi⟩ := aux_g2_find hh' hP' hN' (hstart.trans h1) (h2.trans hend')
  -- its verdict
  obtain ⟨_, hpan⟩ := walk_sound hd hK hKlo' hh' n₀ P 64 0 (n₀ + (N - 1) * P + 1) 0
    (Nat.zero_le _) hboxN (invT_zero p d h) hw
  have hiN : n₀ + k * P < n₀ + (N - 1) * P + 1 := by
    have hk' : k ≤ N - 1 := by omega
    have : k * P ≤ (N - 1) * P := Nat.mul_le_mul_right P hk'
    omega
  have hok := hpan (n₀ + k * P) (Nat.zero_le _) hiN (Nat.le_add_right _ _)
    (by rw [Nat.add_sub_cancel_left, Nat.mul_mod_left])
  unfold PanelOK at hok
  push_cast at hok
  -- `∫_0^{i h / 2^p} Ĝ ≤ ∫_0^{γ/2} Ĝ`
  have hc := continuous_Ghat hd
  have hhalf : ((n₀ : ℝ) + k * P) * h / 2 ^ p ≤ angle η η' / 2 := by
    have e : ((n₀ : ℝ) + k * P) * h / 2 ^ p = (2 * ((n₀ : ℝ) + k * P) * h / 2 ^ p) / 2 := by
      ring
    rw [e]; linarith
  have hmono : (∫ x in (0 : ℝ)..(((n₀ : ℝ) + k * P) * h / 2 ^ p), Ghat d x) ≤
      ∫ x in (0 : ℝ)..(angle η η' / 2), Ghat d x := by
    refine intervalIntegral.integral_mono_interval le_rfl (by positivity) hhalf
      (Filter.Eventually.of_forall fun x => zero_le_one.trans (one_le_Ghat hd x))
      (hc.intervalIntegrable _ _)
  have hKpos := K_pos d
  rw [Mnear_pair_acute hd hη hη' hγ0 h2]
  have hlt : angle η η' < Sausage.K d * ∫ x in (0 : ℝ)..(angle η η' / 2), Ghat d x := by
    calc angle η η' ≤ 2 * ((n₀ : ℝ) + k * P + P) * h / 2 ^ p := hi_hi
      _ = 2 * (((n₀ : ℝ) + k * P + P) * h / 2 ^ p) := by ring
      _ < Sausage.K d * ∫ x in (0 : ℝ)..(((n₀ : ℝ) + k * P) * h / 2 ^ p), Ghat d x := hok
      _ ≤ _ := mul_le_mul_of_nonneg_left hmono hKpos.le
  have hpos := sub_pos.2 hlt
  have e : Sausage.K d / π * (∫ x in (0 : ℝ)..(angle η η' / 2), Ghat d x) - angle η η' / π =
      (Sausage.K d * (∫ x in (0 : ℝ)..(angle η η' / 2), Ghat d x) - angle η η') / π := by ring
  rw [e]
  exact div_pos hpos hp

/-! ### The shared grid of the `d = 5, 6, 7` certificates -/

/-- Box width `h = 2^39` at scale `2^48`, i.e. `2^-9` rad (a literal, for the elaborator). -/
def g2h : Int := 549755813888
/-- First panel start index: `2 n₀ h / 2^p = 370/512 = 0.72266 ≤ γ₀ = 0.72273` (`gamma2Guards`
checks it through `cos`). -/
def g2n0 : Nat := 185
/-- Boxes per `γ`-panel: panels of `2 P h / 2^p = 2^-5` rad (`1.79°`). -/
def g2P : Nat := 8
/-- Number of panels: the last ends at `2 (n₀ + N P) h / 2^p = 818/512 = 1.598 ≥ π/2`; the
walk's last box ends at `(n₀ + (N − 1) P + 1) h / 2^p = 402/512 = 0.78516 ≤ π/4`. -/
def g2N : Nat := 28

end Sausage.Cert1D
