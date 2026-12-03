module

public import Mathlib

@[expose] public section

/-!
# Basic objects: `κ_d`, `K_d`, `T_d`, `τ_d`, packings, the parallel body, the sausage bound

Everything here is either a definition
or a short proved lemma about the constants.

Modelling choices are flagged with `MODELLING:` in the docstrings.
-/

open MeasureTheory Metric Set
open scoped Pointwise RealInnerProductSpace

noncomputable section

namespace Sausage

/-- Euclidean `d`-space. MODELLING: `EuclideanSpace ℝ (Fin d)`, never `Fin d → ℝ` (whose norm is
the sup norm). -/
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### κ, the volume of the unit ball, and the derived constants `K_d`, `T_d`, `τ_d` -/

/-- `κ m`, the volume of the unit ball of `ℝ^m`, written with Mathlib's Gamma-function formula
(`EuclideanSpace.volume_ball`). `κ 0 = 1` by the same formula. -/
def kappa (m : ℕ) : ℝ := Real.sqrt Real.pi ^ m / Real.Gamma (m / 2 + 1)

/-- `K_d = κ_d / κ_{d-1}`. -/
def K (d : ℕ) : ℝ := kappa d / kappa (d - 1)

/-- `T_d = 2 / K_d = 2κ_{d−1}/κ_d` (`T_5 = 15/8`). -/
def T (d : ℕ) : ℝ := 2 / K d

/-- `τ_d = T_d^{1/d}` (`τ_5 = 1.1339666…`). MODELLING: real power `rpow`. -/
def tau (d : ℕ) : ℝ := T d ^ ((1 : ℝ) / d)

lemma kappa_pos (m : ℕ) : 0 < kappa m := by
  unfold kappa
  have : 0 < (m : ℝ) / 2 + 1 := by positivity
  exact div_pos (pow_pos (Real.sqrt_pos.2 Real.pi_pos) _) (Real.Gamma_pos_of_pos this)

lemma kappa_zero : kappa 0 = 1 := by simp [kappa]

/-- `κ` is the volume of the closed unit ball: the bridge from the definition to Mathlib. -/
lemma volume_closedBall_eq_kappa {d : ℕ} (hd : 1 ≤ d) (x : E d) :
    volume (closedBall x 1) = ENNReal.ofReal (kappa d) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [EuclideanSpace.volume_closedBall, Fintype.card_fin]
  simp [kappa]

lemma K_pos (d : ℕ) : 0 < K d := div_pos (kappa_pos _) (kappa_pos _)

lemma T_pos (d : ℕ) : 0 < T d := div_pos two_pos (K_pos d)

/-- Log-convexity of `Γ` at a midpoint: `Γ(a + 1/2)² ≤ Γ(a) Γ(a + 1)` for `a > 0`
(Mathlib's Hölder-based `Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma` at weights `1/2`). -/
private lemma aux_Gamma_sq_le {a : ℝ} (ha : 0 < a) :
    Real.Gamma (a + 1 / 2) ^ 2 ≤ Real.Gamma a * Real.Gamma (a + 1) := by
  have h := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma (s := a) (t := a + 1)
    (a := 1 / 2) (b := 1 / 2) ha (by linarith) (by norm_num) (by norm_num) (by norm_num)
  rw [show (1 / 2 : ℝ) * a + 1 / 2 * (a + 1) = a + 1 / 2 by ring] at h
  have p0 : 0 < Real.Gamma (a + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  have p1 : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha
  have p2 : 0 < Real.Gamma (a + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hsq : (Real.Gamma a ^ (1 / 2 : ℝ) * Real.Gamma (a + 1) ^ (1 / 2 : ℝ)) ^ 2
      = Real.Gamma a * Real.Gamma (a + 1) := by
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast (Real.Gamma (a + 1) ^ (1 / 2 : ℝ)),
      ← Real.rpow_mul p1.le, ← Real.rpow_mul p2.le]
    norm_num
  rw [← hsq]
  exact pow_le_pow_left₀ p0.le h 2

/-- Log-concavity of `κ`: `κ_m κ_{m+2} ≤ κ_{m+1}²`. -/
private lemma aux_kappa_sq_le (m : ℕ) : kappa m * kappa (m + 2) ≤ kappa (m + 1) ^ 2 := by
  unfold kappa
  have ha : 0 < (m : ℝ) / 2 + 1 := by positivity
  have h1 : ((m + 1 : ℕ) : ℝ) / 2 + 1 = ((m : ℝ) / 2 + 1) + 1 / 2 := by push_cast; ring
  have h2 : ((m + 2 : ℕ) : ℝ) / 2 + 1 = ((m : ℝ) / 2 + 1) + 1 := by push_cast; ring
  rw [h1, h2]
  have hG := aux_Gamma_sq_le ha
  have p1 := Real.Gamma_pos_of_pos ha
  have p2 := Real.Gamma_pos_of_pos (by linarith : 0 < (m : ℝ) / 2 + 1 + 1)
  have p3 := Real.Gamma_pos_of_pos (by linarith : 0 < (m : ℝ) / 2 + 1 + 1 / 2)
  rw [div_mul_div_comm, div_pow, ← pow_add, ← pow_mul,
    show m + (m + 2) = (m + 1) * 2 by ring]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hG

/-- Private copy of the recurrence `κ_{m+2} = 2π/(m+2) · κ_m` (the public `kappa_add_two` is
stated later in the file). -/
private lemma aux_kappa_add_two (m : ℕ) : kappa (m + 2) = 2 * Real.pi / (m + 2) * kappa m := by
  unfold kappa
  have h1 : ((m + 2 : ℕ) : ℝ) / 2 + 1 = ((m : ℝ) / 2 + 1) + 1 := by push_cast; ring
  rw [h1, Real.Gamma_add_one (by positivity), pow_add, Real.sq_sqrt Real.pi_pos.le]
  have hG : 0 < Real.Gamma ((m : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  field_simp

/-- `K` is non-increasing from `d = 1` on: `K_{n+2} ≤ K_{n+1}`. -/
private lemma aux_K_succ_le (n : ℕ) : K (n + 2) ≤ K (n + 1) := by
  unfold K
  rw [show n + 2 - 1 = n + 1 by omega, show n + 1 - 1 = n by omega,
    div_le_div_iff₀ (kappa_pos _) (kappa_pos _)]
  nlinarith [aux_kappa_sq_le n]

/-- `K_{n+2} K_{n+1} = κ_{n+2}/κ_n = 2π/(n+2)`. -/
private lemma aux_K_mul (n : ℕ) : K (n + 2) * K (n + 1) = 2 * Real.pi / (n + 2) := by
  unfold K
  rw [show n + 2 - 1 = n + 1 by omega, show n + 1 - 1 = n by omega, aux_kappa_add_two]
  have := kappa_pos n
  have := kappa_pos (n + 1)
  field_simp

/-- Private copy of `κ_1 = 2` (the public `kappa_one` is stated later in the file). -/
private lemma aux_kappa_one : kappa 1 = 2 := by
  unfold kappa
  norm_num
  rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq]
  field_simp

/-- `K_d ≤ 2` for every `d` (`K_1 = 2`, and `K_d = √π Γ((d+1)/2)/Γ(d/2+1)` is non-increasing by
log-convexity of `Γ`); equivalently the vertex weight `2 − K_d` is non-negative, which the polar
decomposition's last clause and the high-arity bound `μ_i ≥ (2 − K_d)θ_i ≥ 0` use. -/
theorem K_le_two (d : ℕ) : K d ≤ 2 := by
  rcases d with _ | _ | n
  · simp [K, kappa_zero]
  · simp [K, aux_kappa_one, kappa_zero]
  · have hm := aux_K_succ_le n
    have hp := aux_K_mul n
    have hK := K_pos (n + 2)
    have hpi := Real.pi_lt_four
    have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith
    have hsq : K (n + 2) ^ 2 ≤ 4 := by
      have h1 : K (n + 2) ^ 2 ≤ 2 * Real.pi / (n + 2) := by rw [← hp]; nlinarith
      have h2 : 2 * Real.pi / (n + 2) ≤ 4 := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      linarith
    nlinarith

lemma tau_pos (d : ℕ) : 0 < tau d := Real.rpow_pos_of_pos (T_pos d) _

lemma kappa_add_two (m : ℕ) : kappa (m + 2) = 2 * Real.pi / (m + 2) * kappa m := by
  unfold kappa
  have h1 : ((m + 2 : ℕ) : ℝ) / 2 + 1 = ((m : ℝ) / 2 + 1) + 1 := by push_cast; ring
  rw [h1, Real.Gamma_add_one (by positivity), pow_add, Real.sq_sqrt Real.pi_pos.le]
  have hG : 0 < Real.Gamma ((m : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  field_simp

lemma kappa_one : kappa 1 = 2 := by
  unfold kappa
  norm_num
  rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq]
  field_simp

/-- `K_5 = 16/15`; the buried-cell threshold `K_5/2 = 8/15`. -/
lemma K_five : K 5 = 16 / 15 := by
  unfold K
  rw [show (5 - 1 : ℕ) = 2 + 2 from rfl, show (5 : ℕ) = 3 + 2 from rfl, kappa_add_two,
    kappa_add_two, show (3 : ℕ) = 1 + 2 from rfl, kappa_add_two, show (2 : ℕ) = 0 + 2 from rfl,
    kappa_add_two, kappa_one, kappa_zero]
  have := Real.pi_pos
  field_simp
  norm_num

/-- `T_5 = 15/8`. -/
lemma T_five : T 5 = 15 / 8 := by
  unfold T; rw [K_five]; norm_num

/-- `τ_d^d = T_d` for `d ≥ 1`. -/
lemma tau_pow {d : ℕ} (hd : 1 ≤ d) : tau d ^ d = T d := by
  unfold tau
  rw [← Real.rpow_natCast, ← Real.rpow_mul (T_pos d).le]
  have : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  rw [one_div, inv_mul_cancel₀ this, Real.rpow_one]

/-- Growth step for `tau_sub_one_le`: `2(n+2) ≤ 3.14 · 1.285956^{n+1}` for `n ≥ 5`
(`1.285956 = 1.134²`; at `n = 5` the right side is `14.19…`). -/
private lemma aux_growth {n : ℕ} (hn : 5 ≤ n) :
    2 * ((n : ℝ) + 2) ≤ 3.14 * (1.285956 : ℝ) ^ (n + 1) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h5 : (5 : ℝ) ≤ n := by exact_mod_cast hn
    rw [pow_succ]
    push_cast
    nlinarith

/-- `T_d ≤ 1.134^d` for `d ≥ 6`, from `K_d² ≥ K_d K_{d+1} = 2π/(d+1)` (log-convexity). -/
private lemma aux_T_le_of_six {n : ℕ} (hn : 5 ≤ n) : T (n + 1) ≤ (1.134 : ℝ) ^ (n + 1) := by
  have hm := aux_K_succ_le n
  have hp := aux_K_mul n
  have hK := K_pos (n + 1)
  have hK2 := K_pos (n + 2)
  have hg := aux_growth hn
  have hpi := Real.pi_gt_d2
  have hn0 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  set R : ℝ := (1.285956 : ℝ) ^ (n + 1) with hR
  have hR0 : 0 < R := by positivity
  have hsq : ((1.134 : ℝ) ^ (n + 1)) ^ 2 = R := by
    rw [hR, ← pow_mul, mul_comm, pow_mul]; norm_num
  -- `K_{n+1}² ≥ 2π/(n+2)`
  have hKsq : 2 * Real.pi / (n + 2) ≤ K (n + 1) ^ 2 := by rw [← hp]; nlinarith
  have hKsq' : 2 * Real.pi ≤ K (n + 1) ^ 2 * (n + 2) := by
    rwa [div_le_iff₀ hn0] at hKsq
  -- `4 ≤ R K²`
  have key : 4 ≤ R * K (n + 1) ^ 2 := by
    have h1 : 2 * ((n : ℝ) + 2) * 2 ≤ R * (2 * Real.pi) := by nlinarith
    have h2 : R * (2 * Real.pi) ≤ R * (K (n + 1) ^ 2 * (n + 2)) :=
      mul_le_mul_of_nonneg_left hKsq' hR0.le
    nlinarith
  have hT2 : T (n + 1) ^ 2 ≤ ((1.134 : ℝ) ^ (n + 1)) ^ 2 := by
    rw [hsq, T, div_pow, div_le_iff₀ (by positivity)]
    linarith
  exact (pow_le_pow_iff_left₀ (T_pos _).le (by positivity) two_ne_zero).1 hT2

/-- **The all-`d` fact the hole threshold needs:**
`τ_d − 1 ≤ 0.134 < 2/√3 − 1 = 0.1547…` for every `d ≥ 5`. The proof is uniform in
`d`: exact at `d = 5`
(`T_5 = 15/8 ≤ 1.134^5`, margin `2.8·10⁻⁴` in `T`), and for `d ≥ 6` from log-convexity of `Γ`
(`K_d² ≥ K_d K_{d+1} = 2π/(d+1)`, so `T_d² ≤ 2(d+1)/π ≤ 1.134^{2d}`). -/
theorem tau_sub_one_le {d : ℕ} (hd : 5 ≤ d) : tau d - 1 ≤ 0.134 := by
  have hT : T d ≤ (1.134 : ℝ) ^ d := by
    obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
    rcases Nat.lt_or_ge n 5 with h | h
    · obtain rfl : n = 4 := by omega
      rw [T_five]; norm_num
    · exact aux_T_le_of_six h
  have h : tau d ≤ 1.134 := by
    rw [← tau_pow (by omega : 1 ≤ d)] at hT
    exact (pow_le_pow_iff_left₀ (tau_pos d).le (by norm_num) (by omega)).1 hT
  linarith

/-- `2/√3 − 1 > 0.134`, the other half of the same fact; pure arithmetic. -/
theorem two_div_sqrt_three_sub_one_gt : (0.134 : ℝ) < 2 / Real.sqrt 3 - 1 := by
  have h3 : Real.sqrt 3 < 1.7321 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hpos : 0 < Real.sqrt 3 := by positivity
  have : (2 : ℝ) / 1.7321 < 2 / Real.sqrt 3 := by
    apply div_lt_div_of_pos_left (by norm_num) hpos h3
  have h' : (1.134 : ℝ) < 2 / 1.7321 := by norm_num
  linarith

/-! ### Packings and the parallel body -/

/-- A finite packing of unit balls: distinct centres are at distance at least 2.
MODELLING: the balls are closed and may touch; `C` is a `Finset`, so centres are distinct by
construction (a multiset of centres would be a different, degenerate, object). -/
def IsPacking {d : ℕ} (C : Finset (E d)) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 2 ≤ dist x y

/-- The parallel body `conv C ⊕ B^d`, as a pointwise Minkowski sum.
MODELLING: Mathlib has no `⊕` for convex bodies; the pointwise sum `+` of sets is used, and
`hullBody_eq_cthickening` identifies it with `Metric.cthickening 1 (conv C)`. -/
def hullBody {d : ℕ} (C : Finset (E d)) : Set (E d) :=
  convexHull ℝ (C : Set (E d)) + closedBall (0 : E d) 1

lemma isCompact_convexHull {d : ℕ} (C : Finset (E d)) :
    IsCompact (convexHull ℝ (C : Set (E d))) :=
  C.finite_toSet.isCompact_convexHull ℝ

lemma hullBody_eq_cthickening {d : ℕ} (C : Finset (E d)) :
    hullBody C = cthickening 1 (convexHull ℝ (C : Set (E d))) :=
  (isCompact_convexHull C).add_closedBall_zero zero_le_one

lemma isCompact_hullBody {d : ℕ} (C : Finset (E d)) : IsCompact (hullBody C) :=
  (isCompact_convexHull C).add (isCompact_closedBall _ _)

lemma convex_hullBody {d : ℕ} (C : Finset (E d)) : Convex ℝ (hullBody C) :=
  (convex_convexHull ℝ (C : Set (E d))).add (convex_closedBall _ _)

/-- A point is in the parallel body iff its distance to the hull is at most 1. -/
lemma mem_hullBody_iff {d : ℕ} (C : Finset (E d)) (hn : C.Nonempty) (x : E d) :
    x ∈ hullBody C ↔ infDist x (convexHull ℝ (C : Set (E d))) ≤ 1 := by
  have hne : (convexHull ℝ (C : Set (E d))).Nonempty := by
    obtain ⟨c, hc⟩ := hn
    exact ⟨c, subset_convexHull ℝ _ (by exact_mod_cast hc)⟩
  rw [hullBody_eq_cthickening, mem_cthickening_iff, infDist,
    ENNReal.le_ofReal_iff_toReal_le (infEDist_ne_top hne) zero_le_one]

/-- The volume of the parallel body is finite, so `volume.real` loses nothing. -/
lemma volume_hullBody_lt_top {d : ℕ} (C : Finset (E d)) : volume (hullBody C) < ⊤ :=
  (isCompact_hullBody C).measure_lt_top

/-- The sausage bound `2(n−1)κ_{d−1} + κ_d`.
MODELLING: `n − 1` is taken in `ℝ` (cast first), so `n = 0` would give `κ_d − 2κ_{d−1}`; the
theorem assumes `C` nonempty, so this never matters. -/
def sausageBound (d n : ℕ) : ℝ := 2 * ((n : ℝ) - 1) * kappa (d - 1) + kappa d

/-- The centres form a sausage: collinear, consecutively at distance exactly 2.
MODELLING: stated as "the image of `{0, …, n−1}` under `i ↦ a + 2i·v` for a unit `v`". For
`n = 1` any unit `v` works, which needs `d ≥ 1`. -/
def IsSausage {d : ℕ} (C : Finset (E d)) : Prop :=
  ∃ a v : E d, ‖v‖ = 1 ∧
    C = (Finset.range C.card).image (fun i : ℕ => a + (2 * (i : ℝ)) • v)

/-- Non-vacuity probe for the definitions: at `n = 1` the bound is attained exactly. -/
lemma volume_hullBody_singleton {d : ℕ} (hd : 1 ≤ d) (a : E d) :
    volume.real (hullBody ({a} : Finset (E d))) = sausageBound d 1 := by
  have h : hullBody ({a} : Finset (E d)) = closedBall a 1 := by
    simp [hullBody, convexHull_singleton]
  rw [h, Measure.real, volume_closedBall_eq_kappa hd, ENNReal.toReal_ofReal (kappa_pos d).le]
  simp [sausageBound]

end Sausage
