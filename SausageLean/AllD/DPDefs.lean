module

public import SausageLean.Kernel

@[expose] public section

/-!
# The DP lower bound at `8 ≤ d ≤ 41`: the pair set and the uniform floor

The two definitions that the DP lower bound at `8 ≤ d ≤ 41` is stated with: the pairs
`(d, k) ∈ 𝒫` with `8 ≤ d ≤ 41`, and the uniform floor `2.6·10⁻⁴` that replaces `ε_{d,k}`. The
statement itself, `AllD.dp_bounds_mid`, belongs to the full formalization, whose statement file
imports this file.

The certificate rows of that bound (and of the uniform-floor statements at `d ≤ 7`) state their
bounds with these definitions and import this file, not the statement file: a change to a
statement there then leaves every built certificate row valid. Nothing here is a `sorry`.
-/

noncomputable section

namespace Sausage.AllD

/-- The pairs `(d, k) ∈ 𝒫` with `8 ≤ d ≤ 41`: `𝒫` is the paper's "set of pairs `(d, k)`
with `5 ≤ d ≤ 41` and `4 ≤ k ≤ m* − 1`", excluding only pairs at `d ≤ 7`. -/
def dpPairMid (d k : ℕ) : Prop := 8 ≤ d ∧ d ≤ 41 ∧ 4 ≤ k ∧ k ≤ mstar d - 1

/-- The uniform floor of the DP lower bound: "Here `ε_{d,k} ≥ 2.6·10⁻⁴` for every pair". The
paper's table of DP bounds only reports the least computed value per group, and the proof of the
key proposition uses only `ε > 0`. -/
def epsDPfloor : ℝ := 2.6e-4

theorem epsDPfloor_pos : 0 < epsDPfloor := by
  unfold epsDPfloor; norm_num

end Sausage.AllD
