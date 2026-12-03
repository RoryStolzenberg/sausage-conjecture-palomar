module

public import SausageLean.Kernel
public import SausageLean.Analytic
public import SausageLean.NearFar
public import SausageLean.NearPart
public import SausageLean.Deep.NearSixSeven

@[expose] public section

/-!
# Deep-hull cells and the far kernel `χ`

The deep-hull reduction, with every step's hypotheses stated:

* **The far kernel** `χ_{h,d}(β) := (min(√2, max(csc β, h))^d − T_d)·1[β > 45°]`, `csc := 1` from
  `90°` on — `chi`.
* **The near integral of a facet claimant `b`**: in wall coordinates `x = f_b + p`, `p ⊥ ŷ_b`,
  `I_b := ∫_{F_b ∩ {|p| ≤ 1}} (1 − T_d (ℓ_b² + |p|²)^{−d/2}) dA(p)` — `nearIntegral`,
  the `(d−1)`-dimensional Lebesgue integral over the subspace `ŷ_b^⊥`.
* **The near/far split** `nearfar_split`:
  `κ_d (E[ρ_i^d] − T_d) ≥ Σ_b (ℓ_b/d) I_b + κ_d E_u[χ_{h_i,d}(α_{𝒴_i}(u))]`, `X = 𝒴_i`, for every
  cell of a packing, bounded or not. `NearFar.lean` proves it by a volume route that needs no
  truncation of unbounded cells: the far directions are the complement of the near ones and the
  exit argument never uses boundedness.
* **Sign of the far kernel** `chi_nonneg_of_deep`: `h ≥ τ_d ⟹ χ_{h,d} ≥ 0` pointwise (proved).
* **Near part, `d ≥ 8`**: `I_b ≥ 0`; its `d`-inequality
  `(4/3)^{(d−2)/2} ≥ T_d` is `T_le_four_thirds_pow` (`Analytic.lean`); proved in `NearPart.lean`.
  **Near part, `d = 6, 7`** (Rogers simplices) is proved in
  `Deep/NearSixSeven.lean`. **Near part, `d = 5`** is the proposition `NearPartFive`, a
  hypothesis here: its proof in the full formalization is a `d = 5` certificate, whose modules
  import this one.
* **The deep-hull theorem** `deephull_nonneg`: `h_i ≥ τ_d ⟹ μ_i ≥ 0`, any far set, any arity, given
  `NearPartFive`.
-/

open MeasureTheory Metric Set InnerProductGeometry
open scoped RealInnerProductSpace Real

noncomputable section

namespace Sausage

/-! ### The far kernel `χ`, the wall foot and the near integral `I_b`: `NearFar.lean` -/

/-- **The near/far split**: for every
cell of a packing in `d ≥ 2`,
`κ_d (E[ρ_i^d] − T_d) ≥ Σ_{b ∈ 𝒴_i} (ℓ_b/d) I_b + κ_d ∫ χ_{h_i,d}(α_{𝒴_i}(u)) dω(u)`.
The code is `X = 𝒴_i` exactly (a proper subset is not allowed; a superset would
be, and is not needed). Proved as `nearfar_split_aux` (`NearFar.lean`). -/
theorem nearfar_split {d : ℕ} (hd : 2 ≤ d) {C : Finset (E d)} (hC : IsPacking C) {c : E d}
    (hc : c ∈ C) :
    (∑ b ∈ claimants C c, (dist b c / 2 / d) * nearIntegral d C c b) +
      kappa d * (∫ u, chi d (hDepth C c) (alphaE (claimantDirs C c) (u : E d)) ∂(omega d))
      ≤ kappa d * ((∫ u, rho C c (u : E d) ^ d ∂(omega d)) - T d) :=
  nearfar_split_aux hd hC hc

/-! ### The near part is non-negative -/

/-- **Near part, `d ≥ 8`**: `I_b ≥ 0` for every
facet of every cell. The facet contains the foot-disc of radius `ρ₂(ℓ) = √(4/3 − ℓ²)` when it
contains its foot (a point on two walls is at distance `≥ 2/√3`), the radial profile `N_d`
is decreasing-then-increasing, and `N_d(ρ₂(ℓ); ℓ) ≥ 0` for `ℓ ∈ [1, τ_d]` once
`(4/3)^{(d−2)/2} ≥ T_d` (`T_le_four_thirds_pow`); the trivial case `ℓ ≥ τ_d` is pointwise.
Proved as `near_part_nonneg_of_eight_aux` (`NearPart.lean`). -/
theorem near_part_nonneg_of_eight {d : ℕ} (hd : 8 ≤ d) {C : Finset (E d)} (hC : IsPacking C)
    {c : E d} (hc : c ∈ C) {b : E d} (hb : b ∈ claimants C c) : 0 ≤ nearIntegral d C c b :=
  near_part_nonneg_of_eight_aux hd hC hc hb

/-- **Near part, `d = 6, 7`** (per Rogers simplex; closed by `√6 > 35/16` and
`16/9 > T_6 · 329/384`): `I_b ≥ 0`. Proved in `Deep/NearSixSeven.lean` (Rogers' flag
dissection). -/
theorem near_part_nonneg_six_seven {d : ℕ} (hd : 6 ≤ d) (hd' : d ≤ 7) {C : Finset (E d)}
    (hC : IsPacking C) {c : E d} (hc : c ∈ C) {b : E d} (hb : b ∈ claimants C c) :
    0 ≤ nearIntegral d C c b :=
  Deep.near_part_nonneg_six_seven_proof hd hd' hC hc hb

/-- **The near part at `d = 5`**, as a proposition: `I_b ≥ 0` for every facet claimant of every
cell of every packing in `ℝ⁵`. In the paper it is the `d = 5` case of a hand argument (the
Rogers decomposition with two hand lemmas) combined with a `d = 5` certificate, extended to
every cell. The full formalization proves it from a `d = 5` certificate run by a different route
(Rogers' flag dissection and a per-simplex bound). The certificate's modules import this one, so
the theorems below take it as the hypothesis `h5 : NearPartFive`, and the main theorem
supplies it once. -/
abbrev NearPartFive : Prop :=
  ∀ {C : Finset (E 5)}, IsPacking C → ∀ {c : E 5}, c ∈ C → ∀ {b : E 5}, b ∈ claimants C c →
    0 ≤ nearIntegral 5 C c b

/-- The near part is non-negative at every `d ≥ 5` (dispatch over the three near-part cases), with the
`d = 5` case the hypothesis `h5`. -/
theorem near_part_nonneg (h5 : NearPartFive) {d : ℕ} (hd : 5 ≤ d) {C : Finset (E d)}
    (hC : IsPacking C) {c : E d} (hc : c ∈ C) {b : E d} (hb : b ∈ claimants C c) :
    0 ≤ nearIntegral d C c b := by
  rcases Nat.lt_or_ge d 8 with h8 | h8
  · rcases Nat.lt_or_ge d 6 with h6 | h6
    · obtain rfl : d = 5 := by omega
      exact h5 hC hc hb
    · exact near_part_nonneg_six_seven h6 (by omega) hC hc hb
  · exact near_part_nonneg_of_eight h8 hC hc hb

/-! ### The deep-hull theorem -/

/-- A deep-hull cell is bounded (`h_i ≥ τ_d > 1` forces `ζ_i > 0`; recession cone = normal cone). -/
theorem isBounded_of_deepHull {d : ℕ} (hd : 2 ≤ d) (C : Finset (E d)) {c : E d} (hc : c ∈ C)
    (h : DeepHull C c) : Bornology.IsBounded (voronoiCell C c) := by
  by_contra hnb
  have hζ := zetaCell_nonpos_of_not_isBounded (by omega) C hc hnb
  have hτ := one_lt_tau hd
  unfold DeepHull hDepth at h
  have hL : 0 ≤ Lmin C c := Lmin_nonneg C c
  nlinarith [mul_nonneg hL (neg_nonneg.2 hζ)]

/-- **The deep-hull theorem**: `h_i ≥ τ_d ⟹ μ_i ≥ 0`, any far set, any arity, with the near part at `d = 5`
the hypothesis `h5`. Proof: the near/far split with the near parts `≥ 0` and the far
kernel `≥ 0` pointwise, so `E[ρ_i^d] ≥ T_d`, then the polar decomposition's last clause. -/
theorem deephull_nonneg (h5 : NearPartFive) {d : ℕ} (hd : 5 ≤ d) {C : Finset (E d)}
    (hC : IsPacking C) {c : E d} (hc : c ∈ C) (h : DeepHull C c) : 0 ≤ mu C c := by
  have hsplit := nearfar_split (by omega) hC hc
  have hnear : 0 ≤ ∑ b ∈ claimants C c, (dist b c / 2 / d) * nearIntegral d C c b :=
    Finset.sum_nonneg fun b hb =>
      mul_nonneg (by positivity) (near_part_nonneg h5 hd hC hc hb)
  have hfar : 0 ≤ ∫ u, chi d (hDepth C c) (alphaE (claimantDirs C c) (u : E d)) ∂(omega d) :=
    integral_nonneg fun u => chi_nonneg_of_deep (by omega) h _
  have hκ := kappa_pos d
  have : 0 ≤ kappa d * ((∫ u, rho C c (u : E d) ^ d ∂(omega d)) - T d) := by
    nlinarith [mul_nonneg hκ.le hfar]
  exact mu_nonneg_of_integral_ge (by omega) C hc (by nlinarith)

end Sausage
