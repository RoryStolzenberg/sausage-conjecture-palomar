module

public import SausageLean.NearPart

@[expose] public section

/-!
# The facet model (the per-direction setting of the near-part bound at `d ∈ {6, 7}`)

A facet of a Voronoi cell, seen from its foot in wall coordinates, is the set of `p` in the
wall `W ≅ ℝ^{d−1}` satisfying finitely many half-space rows `⟨p, m i⟩ ≤ h i` (one per other
claimant). The near base adds `‖p‖ ≤ 1`. This file fixes the abstract objects on an arbitrary
finite-dimensional inner product space `W` and an arbitrary finite index set `s`:

* `rows s m h`, `base s m h` — the facet and the near base;
* `tight m h i p` — `p` is on the `i`-th wall;
* `rowR m h i u` — how far the ray `t ↦ t u` may go before violating row `i` (clamped at `1`,
  and `1` when the row is inactive along `u`), and `exitR s m h u`, the minimum over the rows and
  `1`: the exit radius of the near base along `u` (`mem_base_smul_iff`, `Deep/Facet.lean`);
* `hfoot m h i`, `hq m h i` — the foot and the distance of the hyperplane `{⟨p, m i⟩ = h i}`
  from the origin; `cap m h ρ i` — the open cap `{u : ⟨u, m i⟩/‖m i‖ > hq i / ρ}` of unit
  directions about the hyperplane's unit normal; `capIdx s m h ρ` — the rows whose cap carries a
  bad direction (hyperplane closer than `ρ`, foot inside the facet).

The geometry (every bad direction lies in exactly one cap, where the exit radius is
`hq i / cos`) is `Deep/Facet.lean`; the bridge from `nearBase` is `Deep/Bridge.lean`.
-/

open Set

open scoped RealInnerProductSpace

noncomputable section

namespace Sausage.Deep

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
variable {ι : Type*}

/-- The facet: the intersection of the rows `⟨p, m i⟩ ≤ h i`, `i ∈ s`. -/
def rows (s : Finset ι) (m : ι → W) (h : ι → ℝ) : Set W :=
  {p | ∀ i ∈ s, ⟪p, m i⟫ ≤ h i}

/-- The near base: the facet within the closed unit ball. -/
def base (s : Finset ι) (m : ι → W) (h : ι → ℝ) : Set W :=
  {p | ‖p‖ ≤ 1 ∧ p ∈ rows s m h}

/-- `p` is on the `i`-th wall. -/
def tight (m : ι → W) (h : ι → ℝ) (i : ι) (p : W) : Prop := ⟪p, m i⟫ = h i

/-- The clamped exit radius of row `i` along `u`: `min 1 (h i / ⟨u, m i⟩)` when the row is
active along `u` (`⟨u, m i⟩ > 0`), else `1`. -/
def rowR (m : ι → W) (h : ι → ℝ) (i : ι) (u : W) : ℝ :=
  if 0 < ⟪u, m i⟫ then min 1 (h i / ⟪u, m i⟫) else 1

/-- The exit radius of the near base along `u`: the minimum of `1` and the row radii. -/
def exitR (s : Finset ι) (m : ι → W) (h : ι → ℝ) (u : W) : ℝ :=
  s.fold min 1 (fun i => rowR m h i u)

/-- The distance of the hyperplane `{⟨p, m i⟩ = h i}` from the origin (junk `0` if `m i = 0`). -/
def hq (m : ι → W) (h : ι → ℝ) (i : ι) : ℝ := h i / ‖m i‖

/-- The foot of the hyperplane `{⟨p, m i⟩ = h i}`: its point nearest the origin. -/
def hfoot (m : ι → W) (h : ι → ℝ) (i : ι) : W := (h i / ‖m i‖ ^ 2) • m i

/-- The open cap of directions about the unit normal `m i / ‖m i‖`, of cosine `hq i / ρ`. -/
def cap (m : ι → W) (h : ι → ℝ) (ρ : ℝ) (i : ι) : Set W :=
  {u | hq m h i / ρ < ⟪u, m i⟫ / ‖m i‖}

open Classical in
/-- The rows that can carry a bad direction: `m i ≠ 0`, hyperplane closer than `ρ`, foot inside
the facet. -/
def capIdx (s : Finset ι) (m : ι → W) (h : ι → ℝ) (ρ : ℝ) : Finset ι :=
  s.filter fun i => m i ≠ 0 ∧ hq m h i < ρ ∧ hfoot m h i ∈ rows s m h

theorem mem_rows_iff {s : Finset ι} {m : ι → W} {h : ι → ℝ} {p : W} :
    p ∈ rows s m h ↔ ∀ i ∈ s, ⟪p, m i⟫ ≤ h i := Iff.rfl

theorem mem_base_iff {s : Finset ι} {m : ι → W} {h : ι → ℝ} {p : W} :
    p ∈ base s m h ↔ ‖p‖ ≤ 1 ∧ p ∈ rows s m h := Iff.rfl

theorem mem_cap_iff {m : ι → W} {h : ι → ℝ} {ρ : ℝ} {i : ι} {u : W} :
    u ∈ cap m h ρ i ↔ hq m h i / ρ < ⟪u, m i⟫ / ‖m i‖ := Iff.rfl

theorem rowR_le_one (m : ι → W) (h : ι → ℝ) (i : ι) (u : W) : rowR m h i u ≤ 1 := by
  unfold rowR; split_ifs
  · exact min_le_left _ _
  · exact le_rfl

theorem exitR_le_one (s : Finset ι) (m : ι → W) (h : ι → ℝ) (u : W) : exitR s m h u ≤ 1 := by
  unfold exitR
  exact (Finset.fold_min_le 1).2 (Or.inl le_rfl)

theorem exitR_le_rowR (s : Finset ι) (m : ι → W) (h : ι → ℝ) (u : W) {i : ι} (hi : i ∈ s) :
    exitR s m h u ≤ rowR m h i u := by
  unfold exitR
  exact (Finset.fold_min_le _).2 (Or.inr ⟨i, hi, le_rfl⟩)

theorem le_exitR_iff (s : Finset ι) (m : ι → W) (h : ι → ℝ) (u : W) {c : ℝ} :
    c ≤ exitR s m h u ↔ c ≤ 1 ∧ ∀ i ∈ s, c ≤ rowR m h i u := by
  unfold exitR
  exact Finset.le_fold_min c

theorem exitR_lt_iff (s : Finset ι) (m : ι → W) (h : ι → ℝ) (u : W) {c : ℝ} :
    exitR s m h u < c ↔ 1 < c ∨ ∃ i ∈ s, rowR m h i u < c := by
  unfold exitR
  exact Finset.fold_min_lt c

end Sausage.Deep
