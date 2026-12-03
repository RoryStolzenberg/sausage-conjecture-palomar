module

public import SausageLean.LevyDefs
public import SausageLean.LevyProof.Main

@[expose] public section

/-!
# Lévy's spherical isoperimetric inequality (FLM 1977, Theorem 2.1)

The proof is `LevyProof/`;
this file re-exports it with the paper-facing corollary `levy_code`.
Definitions and the cap geometry live in `LevyDefs.lean`. The external source is
Figiel–Lindenstrauss–Milman, *The dimension of almost spherical sections of convex bodies*,
Acta Math. 139 (1977) 53–94, page 56. The statement, verbatim (OCR
cleaned; `μ_{n−1}` is "the unique rotation invariant measure on `S^{n−1}` normalized by
`μ_{n−1}(S^{n−1}) = 1`", `d` "the usual geodesic distance, i.e. `d(x, y)` is the angle between
the lines joining `x` and `y` to the origin", caps are "the intersection of `S^{n−1}` with half
spaces of `R^n` … exactly the balls with respect to the metric `d`", and
"`A_ε` [is] the set `{x ∈ S^{n−1}; d(x, A) ≤ ε}`"):

> THEOREM 2.1 [33]. Let `A` be a closed subset of `S^{n−1}` and let `B` be a cap of `S^{n−1}` so
> that `μ_{n−1}(A) = μ_{n−1}(B)`. Then for every `ε > 0`, `μ_{n−1}(A_ε) ≥ μ_{n−1}(B_ε)`.
>
> Observe that if `B` is the cap `B(x, r)` then `B_ε` is the cap `B(x, r + ε)`. … A proof of
> Theorem 2.1 will be presented in the appendix.

(FLM p. 56; the proof is their Appendix §8, p. 90; `[33]` is Lévy 1951,
not consulted here.)

Where the paper uses it (the growth constraint (LV) and the Lévy comparison): on `{α_E ≤ x}` for
a finite code `E` and on `X ⊕ 45°` — both finite unions of equal closed caps. The corollary
`levy_code` is that form.

Modelling: `thick A ε := {x : ∃ a ∈ A, ∠(x, a) ≤ ε}`. For closed (hence compact) `A` the infimum
`d(x, A)` is attained, so this is FLM's `A_ε`; the theorem is stated for closed nonempty `A`, the
sets FLM's proof works with (Appendix, p. 90).
-/

open MeasureTheory Metric Set InnerProductGeometry
open scoped RealInnerProductSpace Real

noncomputable section

namespace Sausage

/-- **Lévy's spherical isoperimetric inequality** (FLM 1977 Thm 2.1, p. 56, quoted verbatim in
the module docstring): for closed `A ⊆ S^{d−1}` and a cap `B = Cap(e, r)` of the same `ω`-measure,
`ω(A_ε) ≥ ω(B_ε)` for every `ε > 0`. `d ≥ 2` so that the sphere is connected and the cap
measure is the formula of FLM (2.1). Proved as
`LevyProof.levy_isoperimetric_proof`, two-point symmetrisation in FLM's Lemma 8.1 compactness
skeleton.
`A` is nonempty, as in FLM's
Appendix ("closed non-empty subsets", p. 90). Without it `A = ∅`, `r = 0` refutes the statement:
`ω(cap e 0) = 0 = ω(∅)`, but `thick (cap e 0) ε = cap e ε` has positive measure and `thick ∅ ε = ∅`.
Every use applies it to `{α_E ≤ x}` with `E ≠ ∅`, `x ≥ 0`, which contains `E`. -/
theorem levy_isoperimetric {d : ℕ} (hd : 2 ≤ d) {A : Set (sphere (0 : E d) 1)} (hA : IsClosed A)
    (hne : A.Nonempty) {e : E d} (he : ‖e‖ = 1) {r : ℝ} (hr0 : 0 ≤ r) (hrπ : r ≤ π)
    (hmeas : omega d (cap e r) = omega d A) {ε : ℝ} (hε : 0 < ε) :
    omega d (thick (cap e r) ε) ≤ omega d (thick A ε) :=
  LevyProof.levy_isoperimetric_proof hd hA hne he hr0 hrπ hmeas hε

/-- `levy_code` with the missing hypothesis `Ecode.Nonempty` (proved): apply Lévy to the closed set `A = {α_E ≤ x}`, then `thick_cap`,
`thick_sublevel_alphaE` and `omega_cap`. -/
private lemma aux_levy_code {d : ℕ} (hd : 2 ≤ d) (Ecode : Finset (E d))
    (hne : Ecode.Nonempty) (hE : ∀ η ∈ Ecode, ‖η‖ = 1)
    {x : ℝ} (hx : 0 ≤ x) {e : E d} (he : ‖e‖ = 1) {r : ℝ} (hr0 : 0 ≤ r) (hrπ : r ≤ π)
    (hmeas : capMeasure d r = G Ecode x) {ε : ℝ} (hε : 0 < ε) (hrε : r + ε ≤ π) :
    capMeasure d (r + ε) ≤ G Ecode (x + ε) := by
  set A := {u : sphere (0 : E d) 1 | alphaE Ecode (u : E d) ≤ x} with hA
  have hmeasω : omega d (cap e r) = omega d A := by
    have h : (omega d).real (cap e r) = (omega d).real A := by
      rw [omega_cap hd he hr0 hrπ, hmeas, G]
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 h
  have hAne : A.Nonempty := by
    obtain ⟨η, hη⟩ := hne
    refine ⟨⟨η, by simpa using hE η hη⟩, ?_⟩
    change alphaE Ecode η ≤ x
    have hη0 : η ≠ 0 := by
      intro h0; have := hE η hη; simp [h0] at this
    unfold alphaE
    split_ifs with h
    · refine (Finset.inf'_le _ hη).trans ?_
      rw [InnerProductGeometry.angle_self hη0]
      exact hx
    · exact absurd ⟨η, hη⟩ h
  have hlevy := levy_isoperimetric hd (isClosed_sublevel_alphaE Ecode x) hAne he hr0 hrπ hmeasω hε
  rw [thick_cap hd he hr0 hε.le, thick_sublevel_alphaE hd Ecode hne hE hx hε.le]
    at hlevy
  have hreal := ENNReal.toReal_mono (measure_ne_top _ _) hlevy
  rw [← omega_cap hd he (by linarith) hrε, G]
  exact hreal

/-- **Lévy on finite unions of equal caps** — the form (LV) that the growth constraint and the Lévy
comparison use (`G(y) ≥ σ_cap(ϑ(G(x)) + y − x)` for `x < y`): if a cap of radius `r` has the
measure `G_E(x)`, then `G_E(x + ε) ≥ C_d(r + ε)`. Follows from `levy_isoperimetric`,
`thick_cap`, `thick_sublevel_alphaE`, `omega_cap`. -/
theorem levy_code {d : ℕ} (hd : 2 ≤ d) (Ecode : Finset (E d)) (hne : Ecode.Nonempty)
    (hE : ∀ η ∈ Ecode, ‖η‖ = 1)
    {x : ℝ} (hx : 0 ≤ x) {e : E d} (he : ‖e‖ = 1) {r : ℝ} (hr0 : 0 ≤ r) (hrπ : r ≤ π)
    (hmeas : capMeasure d r = G Ecode x) {ε : ℝ} (hε : 0 < ε) (hrε : r + ε ≤ π) :
    capMeasure d (r + ε) ≤ G Ecode (x + ε) :=
  -- `Ecode.Nonempty` is needed: the empty code
  -- has `G_∅ ≡ 0` below `π` (`aux_levy_code_counterexample`). The paper applies (LV) to nonempty
  -- codes only. Rests on `levy_isoperimetric`, proved.
  aux_levy_code hd Ecode hne hE hx he hr0 hrπ hmeas hε hrε

end Sausage
