module

public import SausageLean.Small.List

@[expose] public section

/-!
# The pair classes and margins of the Key Proposition at `d ≤ 7`

These definitions are fixed against the paper's statements; each docstring quotes the paper's
wording. The lemmas they serve are proved in the full formalization:

* the DP lower bounds, (a) on `𝒫 ∩ {d ≤ 7}` and (b) (`d = 5`, `6 ≤ k ≤ 11`, at `L₀(k)`): the
  pair classes `dpPair` and `L0five` and the group values `epsDP` of the paper's table of DP
  margins. The statements themselves are `AllD.dp_bounds_main` and `AllD.dp_bounds_five`, with
  the uniform floor `2.6·10⁻⁴` the lemma claims;
* `smallCell`, the four small cells, proved as `small_flat_pos` / `small_pointed_pos`;
* `L0five` also bounds the `d = 5` norm lemma, proved as `Census.Gen5Disp.five_norms_proof`
  from the 402 census row certificates.

The DP rows at `d ≥ 8` are not stated here.
-/

open MeasureTheory Metric Set InnerProductGeometry
open scoped RealInnerProductSpace Real

noncomputable section

namespace Sausage

/-! ### The pair classes of the DP lower bounds and the quoted margins -/

/-- **`𝒫` restricted to `d ≤ 7`**: "the set of pairs
`(d, k)` with `5 ≤ d ≤ 41` and `4 ≤ k ≤ m* − 1`, excluding `(5,4)`, `(5,5)`, `(6,4)`, `(7,4)` and
the pairs `(5,k)` with `6 ≤ k ≤ 11`" — with `m*_5 = 36`, `m*_6 = m*_7 = 39` (`mstar`), that is
`(5, 12…35)`, `(6, 5…38)`, `(7, 5…38)`. -/
def dpPair (d k : ℕ) : Prop :=
  (d = 5 ∧ 12 ≤ k ∧ k ≤ 35) ∨ (d = 6 ∧ 5 ≤ k ∧ k ≤ 38) ∨ (d = 7 ∧ 5 ≤ k ∧ k ≤ 38)

/-- The four small cells: `(d, k) ∈ {(5,4), (5,5), (6,4), (7,4)}`. -/
def smallCell (d k : ℕ) : Prop :=
  (d = 5 ∧ k = 4) ∨ (d = 5 ∧ k = 5) ∨ (d = 6 ∧ k = 4) ∨ (d = 7 ∧ k = 4)

/-- **`L₀(k)`** of the DP lower bounds (b): "`L₀ = 2.04` if
`k ∈ {10, 11}`, `L₀ = 2.10` if `7 ≤ k ≤ 9`, `L₀ = 2.2` if `k = 6`". Junk `2.2` below `6`, `2.04`
above `11`. -/
def L0five (k : ℕ) : ℝ := if k ≤ 6 then 2.2 else if k ≤ 9 then 2.1 else 2.04

theorem two_lt_L0five (k : ℕ) : 2 < L0five k := by
  unfold L0five; split_ifs <;> norm_num

/-- **The group floors of the paper's table of DP margins** at
`d ≤ 7`: "the least `ε_{d,k}` in the group, rounded down". The paper's lemma asserts a per-pair
`ε_{d,k}` and lists only these group minima; a certificate row may be stated against the floor
of the pair's group (`AllD.dp_floor_of_group` turns it into the uniform-floor statement).
Rows:
`d = 7`: `k = 5–7`: `0.0278`; `k = 8`: `0.0876`; `k = 9–16`: `0.0124`; `k = 17–38`: `0.0202`.
`d = 6`: `k = 5, 6`: `0.00041`; `k = 7, 8`: `0.0154`; `k = 9`: `0.00026`; `k = 10–15`: `0.0040`;
`k = 16–38`: `0.0098`.
`d = 5`: `k = 12`: `0.0024`; `k = 13–15`: `0.0058`; `k = 16–35`: `0.00082`; and, at `L₀(k)`,
`k = 10, 11`: `0.0067`; `k = 7–9`: `0.0027`; `k = 6`: `0.0335`. Junk `0` off these rows. -/
def epsDP (d k : ℕ) : ℝ :=
  if d = 7 then
    (if k ≤ 4 then 0 else if k ≤ 7 then 0.0278 else if k = 8 then 0.0876 else
      if k ≤ 16 then 0.0124 else if k ≤ 38 then 0.0202 else 0)
  else if d = 6 then
    (if k ≤ 4 then 0 else if k ≤ 6 then 0.00041 else if k ≤ 8 then 0.0154 else
      if k = 9 then 0.00026 else if k ≤ 15 then 0.0040 else if k ≤ 38 then 0.0098 else 0)
  else if d = 5 then
    (if k ≤ 5 then 0 else if k = 6 then 0.0335 else if k ≤ 9 then 0.0027 else
      if k ≤ 11 then 0.0067 else if k = 12 then 0.0024 else if k ≤ 15 then 0.0058 else
      if k ≤ 35 then 0.00082 else 0)
  else 0

/-- "`ε_{d,k} ≥ 2.6·10⁻⁴` for every pair" (the DP lower bounds), on the stated rows. -/
theorem epsDP_ge (d k : ℕ) (h : dpPair d k ∨ (d = 5 ∧ 6 ≤ k ∧ k ≤ 11)) :
    (0.00026 : ℝ) ≤ epsDP d k := by
  rcases h with (⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩) | ⟨rfl, h1, h2⟩
  · norm_num only [epsDP]
    split_ifs <;> first | omega | contradiction | norm_num
  · norm_num only [epsDP]
    split_ifs <;> first | omega | contradiction | norm_num
  · norm_num only [epsDP]
    split_ifs <;> first | omega | contradiction | norm_num
  · norm_num only [epsDP]
    split_ifs <;> first | omega | contradiction | norm_num

end Sausage
