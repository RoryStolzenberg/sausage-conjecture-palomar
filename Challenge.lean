module

public import Mathlib

@[expose] public section

/-!
# Fejes Tóth's sausage conjecture in dimension 24

Let `C ⊂ ℝ^d` be the set of centres of `n ≥ 1` non-overlapping unit balls, that is
`‖x − y‖ ≥ 2` for distinct `x, y ∈ C`, and let `B^d` be the closed unit ball. L. Fejes Tóth
(1975) conjectured that for every `d ≥ 5`

  `vol_d(conv C + B^d) ≥ 2(n − 1) κ_{d−1} + κ_d`,

where `κ_m` is the volume of the unit ball in `ℝ^m`, and that equality holds only if the centres
are equally spaced on a line at distance 2 (a *sausage*). The right-hand side is the volume of
`conv C + B^d` when `C` is a sausage, so the conjecture says that among all packings of `n` unit
balls in `ℝ^d`, `d ≥ 5`, the sausage minimises the volume of the convex hull of the balls.

Betke and Henk (1998) proved the conjecture, in its inequality form, for `d ≥ 42`; Chun (2026),
in joint work with Henk, proved it with its equality case for `d ≥ 40`.

This file states the conjecture in dimension `d = 24`: the inequality (`sausage_inequality`) and
the equality case (`sausage_equality_iff`). The dimension is a hypothesis `d = 24` of each theorem,
so the two statements are the general ones with `5 ≤ d` replaced by `d = 24`. The file imports
Mathlib and nothing else. Volumes are Lebesgue measure on `EuclideanSpace ℝ (Fin d)`, taken as
real numbers (`volume.real`); `conv C + B^d` is compact, so its measure is finite.

References:
* L. Fejes Tóth, Research problem 13, Period. Math. Hungar. 6 (1975) 197–199,
  DOI 10.1007/BF02018822.
* U. Betke, M. Henk, Finite packings of spheres, Discrete Comput. Geom. 19 (1998) 197–227,
  DOI 10.1007/PL00009341.
* J. H. Chun, On finite sphere packings and coverings, doctoral thesis, TU Berlin (2026),
  DOI 10.14279/depositonce-25312.
-/

open MeasureTheory Metric Set
open scoped Pointwise RealInnerProductSpace

noncomputable section

namespace Standalone

/-! ## §1. Definitions -/

/-- Euclidean `d`-space `ℝ^d`. -/
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- `κ_m`, the volume of the unit ball in `ℝ^m`, by the Gamma-function
formula `κ_m = π^{m/2} / Γ(m/2 + 1)`. -/
def kappa (m : ℕ) : ℝ := Real.sqrt Real.pi ^ m / Real.Gamma (m / 2 + 1)

/-- A packing of unit balls with centre set `C`: `‖c_i − c_j‖ ≥ 2` for `i ≠ j`.
A `Finset`, so the `n = |C|` centres are distinct. -/
def IsPacking {d : ℕ} (C : Finset (E d)) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 2 ≤ dist x y

/-- The body `conv C + B^d`, `B^d` the closed unit ball. -/
def hullBody {d : ℕ} (C : Finset (E d)) : Set (E d) :=
  convexHull ℝ (C : Set (E d)) + closedBall (0 : E d) 1

/-- The sausage volume `2(n − 1)κ_{d−1} + κ_d`, with `n − 1` computed in `ℝ`. -/
def sausageBound (d n : ℕ) : ℝ := 2 * ((n : ℝ) - 1) * kappa (d - 1) + kappa d

/-- `C` is a sausage: its centres lie on a line with consecutive centres at distance 2; a single
ball is a sausage. Written as `C = {a + 2i·v : 0 ≤ i < |C|}` for a point `a`
and a unit vector `v`. -/
def IsSausage {d : ℕ} (C : Finset (E d)) : Prop :=
  ∃ a v : E d, ‖v‖ = 1 ∧
    C = (Finset.range C.card).image (fun i : ℕ => a + (2 * (i : ℝ)) • v)

/-! ## §2. The two statements -/

namespace Challenge

/-- **The sausage inequality in dimension 24.** Let `d = 24`, and let `C` be the centre set of a
packing of `n ≥ 1` unit balls in `ℝ^d`. Then `vol(conv C + B^d) ≥ 2(n − 1)κ_{d−1} + κ_d`. -/
theorem sausage_inequality {d : ℕ} (hd : d = 24) (C : Finset (E d)) (hC : IsPacking C)
    (hn : C.Nonempty) :
    sausageBound d C.card ≤ volume.real (hullBody C) :=
  sorry -- THE CHALLENGE

/-- **The equality case in dimension 24.** Under the same hypotheses, equality holds if and only
if `C` is a sausage. -/
theorem sausage_equality_iff {d : ℕ} (hd : d = 24) (C : Finset (E d)) (hC : IsPacking C)
    (hn : C.Nonempty) :
    volume.real (hullBody C) = sausageBound d C.card ↔ IsSausage C :=
  sorry -- THE CHALLENGE

end Challenge

end Standalone
