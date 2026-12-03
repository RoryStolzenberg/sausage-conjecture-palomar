module

public import Mathlib

@[expose] public section

/-!
# The definitions of `Challenge.lean`, for the solution to import

The same lines as the definitions section of `Challenge.lean`, without the two statements, so that
`Solution.lean` can import the definitions without the challenge's `sorry` theorems. Comparator
checks that every definition the statements use is identical in the challenge and the solution.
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

end Standalone
