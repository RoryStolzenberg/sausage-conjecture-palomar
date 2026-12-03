module

public import SausageLean.Small.Layer
public import SausageLean.HighArity
public import SausageLean.FW
public import Mathlib.Probability.Distributions.Beta

@[expose] public section

/-!
# The discharge lemmas the certificate rows rest on

The part of the discharge lemmas that generated certificate rows import, kept apart
from the rest (which, in the full formalization, imports this module).

* `DPData`, `DPData.Valid` — the data and hypotheses of **DP soundness** (the discrete programme):
  the discrete programme (D1)–(D6), paths, `𝒵`, `Δ`; the lemma itself, `∫ φ(α_E) dω ≥ 𝒵 − Δ` on
  the class `ℰ`, is `dp_sound_path` / `dp_sound` in `Small/DPShadow.lean`;
* `IsRegularCode` — the regular codes `𝒮_p(γ)` that the **sub-code comparison** compares
  against; the comparison itself is `Csikos.sub_code_gram` in `Csikos/SubCode.lean`, proved along
  a path of Gram matrices (it also follows from Csikós 2001, Theorem 6.4);
* `exists_tuple_of_card` — a finset as an injective tuple.

Conventions: a `k`-code at separation `γ` is `Ecode.card = k`, unit
points, `Separated Ecode γ`; `cap η x` is the closed cap; `G` is `G_E`; `lens` is `ℓ_d`.
-/

open MeasureTheory Metric Set InnerProductGeometry
open scoped RealInnerProductSpace Real

noncomputable section

namespace Sausage

/-- A finset of `p` elements as an injective tuple with that range. -/
theorem exists_tuple_of_card {α : Type*} (S : Finset α) {p : ℕ} (h : S.card = p) :
    ∃ e : Fin p → α, Function.Injective e ∧ (∀ i, e i ∈ S) ∧ ∀ s ∈ S, ∃ i, e i = s := by
  refine ⟨fun i => (S.equivFin.symm (Fin.cast h.symm i)).1, ?_,
    fun i => (S.equivFin.symm _).2, fun s hs => ?_⟩
  · intro i j hij
    exact Fin.cast_injective _ (S.equivFin.symm.injective (Subtype.ext hij))
  · refine ⟨Fin.cast h (S.equivFin ⟨s, hs⟩), ?_⟩
    have : Fin.cast h.symm (Fin.cast h (S.equivFin ⟨s, hs⟩)) = S.equivFin ⟨s, hs⟩ := Fin.ext rfl
    simp only [this, Equiv.symm_apply_apply]

/-! ### DP soundness: the discretised minimisation -/

/-- **The data of the discrete programme**: the class parameters
`k, γ, θ₀`, the integrand `φ`, and (D1)–(D6): nodes `x₀ < … < x_n`, the step `h = π/J`,
coefficients `b_i` and `s`, the table `C̃` with its accuracy `ε`, the ceilings `ĉ_i`, the
index set `𝒟`, the lower bounds `f_i`, the start `j_s`, `ū₀`. The hypotheses on them are
`DPData.Valid`. -/
structure DPData where
  k : ℕ
  γ : ℝ
  θ0 : ℝ
  φ : ℝ → ℝ
  n : ℕ
  x : ℕ → ℝ
  J : ℕ
  b : ℕ → ℝ
  s : ℝ
  Ct : ℝ → ℝ
  ε : ℝ
  chat : ℕ → ℝ
  D : Finset ℕ
  f : ℕ → ℝ
  js : ℕ
  ubar0 : ℝ

namespace DPData

variable (P : DPData)

/-- `h = π/J`. -/
def h : ℝ := π / P.J

/-- `U_j = jh`. -/
def U (j : ℕ) : ℝ := j * P.h

/-- `Ĝ_i(j) = C̃(min{U_j + x_i, π})` (D3). -/
def Ghat (i j : ℕ) : ℝ := P.Ct (min (P.U j + P.x i) π)

/-- `c_i = min{J, ⌈ĉ_i/h⌉}` (D4). -/
def c (i : ℕ) : ℕ := min P.J ⌈P.chat i / P.h⌉₊

/-- `a_i = max{0, ⌊(C_d⁻¹(f_i) − x_i)/h⌋}` (D5), with `C_d⁻¹ = capInv`. -/
def a (d : ℕ) (i : ℕ) : ℕ := ⌊(capInv d (P.f i) - P.x i) / P.h⌋₊

/-- `u₀ = C_d⁻¹(k C_d(x₀)) − x₀` (D6 with `x₀` in place of `γ/2`; the paper's `u₀` when
`x₀ = γ/2`). `Valid.x0` only asks `0 < x₀ ≤ γ/2` (generated rows put `x₀` on the `U`-grid just
below `γ/2`): the caps of radius
`x₀` are still disjoint, so `G_E(x₀) = k C_d(x₀)` and the whole shadow-path argument goes through
with `x₀` for `γ/2` (`DPShadow.lean`). -/
def u0 (d : ℕ) : ℝ := capInv d (P.k * capMeasure d (P.x 0)) - P.x 0

/-- **A path**: an index `q ∈ {0, …, n−1}` with `q + 1 ∈ 𝒟`, and
integers `j_s = j₀ ≤ j₁ ≤ … ≤ j_q` with `a_i ≤ j_i ≤ c_i` for `1 ≤ i ≤ q`. -/
structure Path (d : ℕ) where
  q : ℕ
  hq : q < P.n
  hqD : q + 1 ∈ P.D
  j : ℕ → ℕ
  hj0 : j 0 = P.js
  hmono : ∀ i < q, j i ≤ j (i + 1)
  hbound : ∀ i, 1 ≤ i → i ≤ q → P.a d i ≤ j i ∧ j i ≤ P.c i

/-- The cost of a path:
`Σ_{i<q} b_i (Ĝ_{i+1}(j_{i+1}) − Ĝ_i(j_i)) + b_q (1 − Ĝ_q(j_q))`. -/
def cost {d : ℕ} (p : P.Path d) : ℝ :=
  ∑ i ∈ Finset.range p.q, P.b i * (P.Ghat (i + 1) (p.j (i + 1)) - P.Ghat i (p.j i)) +
    P.b p.q * (1 - P.Ghat p.q (p.j p.q))

/-- **`𝒵`**: `s` plus the least cost of a path (the backward recursion `V_i(j)` of the discrete programme
computes it and is not part of the statement). Junk `s` when no path
exists (then the class is empty by the proof). -/
def Z (d : ℕ) : ℝ := P.s + ⨅ p : P.Path d, P.cost p

/-- `g₀ = ε + (ū₀ − U_{j_s}) sup_{[x₀, x₀+ū₀]} C_d′`,
`g_i = ε + h sup_{[x_i, min{π, x_i+ĉ_i}]} C_d′`
where `C_d′ = capDensity`. -/
def g (d : ℕ) (i : ℕ) : ℝ :=
  if i = 0 then P.ε + (P.ubar0 - P.U P.js) * sSup (capDensity d '' Icc (P.x 0) (P.x 0 + P.ubar0))
  else P.ε + P.h * sSup (capDensity d '' Icc (P.x i) (min π (P.x i + P.chat i)))

/-- **`Δ = |b₀| g₀ + Σ_{i=1}^{n−1} |b_{i−1} − b_i| g_i`**. -/
def Delta (d : ℕ) : ℝ :=
  |P.b 0| * P.g d 0 + ∑ i ∈ Finset.Ico 1 P.n, |P.b (i - 1) - P.b i| * P.g d i

/-- **The hypotheses of the discrete programme** on the data, verbatim:
the class `ℰ` is a set of `k`-codes at separation `γ` each having a point `u*` with
`α_E(u*) ≥ θ₀`; `k C_d(γ/2) < 1`; `φ` bounded Borel; (D1) nodes and step — weakened to `0 < x₀ ≤ γ/2` (see
`u0`; the paper's `x₀ = γ/2` is the special case); (D2) `b_i ≤ inf φ`
on each band, `s ≤ k ∫_{[0,x₀]} φ dC_d` (= `k ∫₀^{x₀} φ C_d′`, `C_d` being absolutely
continuous with no atom at `0`); (D3) `C̃ : [0,π] → [0,1]`, `C̃(π) = 1`, `|C̃ − C_d| ≤ ε`;
(D4) `ĉ_i` at least the applicable minimum (so at least one of the three quantities), `𝒟` at
least the set of `i ≥ 1` with `k C_d(x_i) ≥ 1` and `x_i ≥ θ₀`; (D5) `f_i ∈ [0,1]` below `G_E(x_i)`
on `ℰ`; (D6) `a₀ ≤ j_s ≤ u₀/h`, `ū₀ ≥ u₀`. -/
structure Valid (d : ℕ) (ℰ : Set (Finset (E d))) : Prop where
  k_pos : 1 ≤ P.k
  γ_pos : 0 < P.γ
  γ_lt : P.γ < π
  small : P.k * capMeasure d (P.γ / 2) < 1
  θ0_mem : P.θ0 ∈ Icc 0 π
  class_code : ∀ Ecode ∈ ℰ, Ecode.card = P.k ∧ (∀ η ∈ Ecode, ‖η‖ = 1) ∧ Separated Ecode P.γ
  class_hole : ∀ Ecode ∈ ℰ, ∃ u : sphere (0 : E d) 1, P.θ0 ≤ alphaE Ecode (u : E d)
  φ_meas : Measurable P.φ
  φ_bdd : ∃ M, ∀ t, |P.φ t| ≤ M
  n_pos : 1 ≤ P.n
  x0_pos : 0 < P.x 0
  x0 : P.x 0 ≤ P.γ / 2
  xn : P.x P.n = π
  x_mono : ∀ i < P.n, P.x i < P.x (i + 1)
  J_pos : 1 ≤ P.J
  b_le : ∀ i < P.n, ∀ t ∈ Icc (P.x i) (P.x (i + 1)), P.b i ≤ P.φ t
  s_le : P.s ≤ P.k * ∫ t in (0 : ℝ)..P.x 0, P.φ t * capDensity d t
  Ct_mem : ∀ t ∈ Icc (0 : ℝ) π, P.Ct t ∈ Icc (0 : ℝ) 1
  Ct_pi : P.Ct π = 1
  Ct_close : ∀ t ∈ Icc (0 : ℝ) π, |P.Ct t - capMeasure d t| ≤ P.ε
  chat_ge : ∀ i ≤ P.n, π - P.x i ≤ P.chat i ∨
    (P.k * capMeasure d (P.x i) < 1 ∧ capInv d (P.k * capMeasure d (P.x i)) - P.x i ≤ P.chat i) ∨
    (P.x i < P.θ0 ∧ π - P.θ0 ≤ P.chat i)
  D_sup : ∀ i, 1 ≤ i → i ≤ P.n → 1 ≤ P.k * capMeasure d (P.x i) → P.θ0 ≤ P.x i → i ∈ P.D
  D_range : ∀ i ∈ P.D, 1 ≤ i ∧ i ≤ P.n
  f_mem : ∀ i ≤ P.n, P.f i ∈ Icc (0 : ℝ) 1
  f_le : ∀ i ≤ P.n, ∀ Ecode ∈ ℰ, P.f i ≤ G Ecode (P.x i)
  js_ge : P.a d 0 ≤ P.js
  js_le : (P.js : ℝ) ≤ P.u0 d / P.h
  ubar0_ge : P.u0 d ≤ P.ubar0

/-- `x_i ≥ x_0 > 0` for `i ≤ n`. -/
theorem x_nonneg {d : ℕ} {ℰ : Set (Finset (E d))} (hP : P.Valid d ℰ) {i : ℕ} (hi : i ≤ P.n) :
    0 ≤ P.x i := by
  have hmono : ∀ m, m ≤ P.n → P.x 0 ≤ P.x m := by
    intro m
    induction m with
    | zero => intro _; exact le_rfl
    | succ m ih => intro h; exact (ih (by omega)).trans (hP.x_mono m (by omega)).le
  have := hmono i hi
  linarith [hP.x0_pos]

/-- `Ĝ_i(j) ∈ [0, 1]` for `i ≤ n` (the table is evaluated inside `[0, π]`). -/
theorem Ghat_mem {d : ℕ} {ℰ : Set (Finset (E d))} (hP : P.Valid d ℰ) {i : ℕ} (hi : i ≤ P.n)
    (j : ℕ) : P.Ghat i j ∈ Icc (0 : ℝ) 1 := by
  unfold Ghat
  apply hP.Ct_mem
  refine ⟨le_min ?_ Real.pi_pos.le, min_le_right _ _⟩
  have : 0 ≤ P.U j := by unfold U h; positivity
  linarith [P.x_nonneg hP hi]

/-- The costs are bounded below (by `−2 Σ_{i<n} |b_i|`), so `𝒵` is a genuine infimum. -/
theorem cost_bddBelow {d : ℕ} {ℰ : Set (Finset (E d))} (hP : P.Valid d ℰ) :
    BddBelow (Set.range fun p : P.Path d => P.cost p) := by
  refine ⟨-(2 * ∑ i ∈ Finset.range P.n, |P.b i|), ?_⟩
  rintro _ ⟨p, rfl⟩
  unfold cost
  have hq : p.q < P.n := p.hq
  have hterm : ∀ i ∈ Finset.range p.q,
      -|P.b i| ≤ P.b i * (P.Ghat (i + 1) (p.j (i + 1)) - P.Ghat i (p.j i)) := by
    intro i hi
    have hi' := Finset.mem_range.1 hi
    have h1 := P.Ghat_mem hP (i := i + 1) (by omega) (p.j (i + 1))
    have h2 := P.Ghat_mem hP (i := i) (by omega) (p.j i)
    have hd1 : |P.Ghat (i + 1) (p.j (i + 1)) - P.Ghat i (p.j i)| ≤ 1 :=
      abs_sub_le_iff.2 ⟨by linarith [h1.2, h2.1], by linarith [h1.1, h2.2]⟩
    have := neg_abs_le (P.b i * (P.Ghat (i + 1) (p.j (i + 1)) - P.Ghat i (p.j i)))
    rw [abs_mul] at this
    nlinarith [abs_nonneg (P.b i)]
  have hlast : -|P.b p.q| ≤ P.b p.q * (1 - P.Ghat p.q (p.j p.q)) := by
    have h1 := P.Ghat_mem hP (i := p.q) hq.le (p.j p.q)
    have hd1 : |1 - P.Ghat p.q (p.j p.q)| ≤ 1 :=
      abs_sub_le_iff.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩
    have := neg_abs_le (P.b p.q * (1 - P.Ghat p.q (p.j p.q)))
    rw [abs_mul] at this
    nlinarith [abs_nonneg (P.b p.q)]
  have hsum : -(∑ i ∈ Finset.range P.n, |P.b i|) ≤
      ∑ i ∈ Finset.range p.q, P.b i * (P.Ghat (i + 1) (p.j (i + 1)) - P.Ghat i (p.j i)) := by
    calc -(∑ i ∈ Finset.range P.n, |P.b i|) ≤ -(∑ i ∈ Finset.range p.q, |P.b i|) := by
          apply neg_le_neg
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hq.le)
            fun i _ _ => abs_nonneg _
      _ = ∑ i ∈ Finset.range p.q, -|P.b i| := by rw [Finset.sum_neg_distrib]
      _ ≤ _ := Finset.sum_le_sum hterm
  have hq' : |P.b p.q| ≤ ∑ i ∈ Finset.range P.n, |P.b i| :=
    Finset.single_le_sum (fun i _ => abs_nonneg (P.b i)) (Finset.mem_range.2 hq)
  linarith

end DPData

/-! DP soundness itself — `dp_sound_path` (the shadow-path form) and `dp_sound` — is proved in
`Small/DPShadow.lean`, which builds the shadow path from the constraints (i)–(iv). -/

/-! ### Regular codes: the comparison class for sub-codes -/

/-- A `p`-code all of whose pairwise inner products equal `cos γ`: `𝒮_p(γ)`.
Any two are congruent, so `G` is the same on all of them; the
statements below quantify over every such code rather than choosing one. -/
def IsRegularCode {d : ℕ} (F : Finset (E d)) (p : ℕ) (γ : ℝ) : Prop :=
  F.card = p ∧ (∀ η ∈ F, ‖η‖ = 1) ∧ ∀ η ∈ F, ∀ η' ∈ F, η ≠ η' → ⟪η, η'⟫ = Real.cos γ

end Sausage
