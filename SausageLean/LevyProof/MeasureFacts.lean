module

public import SausageLean.LevyProof.Angular

@[expose] public section

/-!
# Lévy's inequality, layer 2: facts about `ω`

Continuity of `ω` along angular
neighbourhoods (`η ↓ ε`), invariance under linear isometries as a preimage identity, the open
cap and its measure, the limit `ω(Cap(x₀, s − η)) → ω(Cap(x₀, s))`, and `ω(Cap(a, s))`
independent of the centre.
-/

open MeasureTheory Metric Set InnerProductGeometry Filter Topology
open scoped RealInnerProductSpace Real ENNReal

noncomputable section

namespace Sausage

namespace LevyProof

variable {d : ℕ}

lemma measurableSet_thick {A : Set (X d)} (hA : IsClosed A) (ε : ℝ) :
    MeasurableSet (thick A ε) :=
  (isClosed_thick hA ε).measurableSet

/-- Continuity from above: `ω(A_η ∩ C) → ω(A_ε ∩ C)` as `η ↓ ε`, for closed nonempty `A`. -/
lemma tendsto_omega_thick_inter {A : Set (X d)} (hA : IsClosed A) (hne : A.Nonempty)
    (C : Set (X d)) (hC : MeasurableSet C) (ε : ℝ) :
    Tendsto (fun η => omega d (thick A η ∩ C)) (𝓝[>] ε) (𝓝 (omega d (thick A ε ∩ C))) := by
  have h := tendsto_measure_biInter_gt (μ := omega d) (s := fun η => thick A η ∩ C) (a := ε)
    (fun r _ => ((measurableSet_thick hA r).inter hC).nullMeasurableSet)
    (fun i j _ hij => inter_subset_inter_left _ (thick_mono Subset.rfl hij))
    ⟨ε + 1, by linarith, measure_ne_top _ _⟩
  have hI : ⋂ η > ε, (thick A η ∩ C) = thick A ε ∩ C := by
    rw [← iInter_thick_gt hA hne ε]
    ext x
    simp only [mem_iInter, mem_inter_iff]
    constructor
    · intro h
      exact ⟨fun η hη => (h η hη).1, (h (ε + 1) (by linarith)).2⟩
    · intro h η hη
      exact ⟨h.1 η hη, h.2⟩
  rwa [hI] at h

lemma tendsto_omega_thick {A : Set (X d)} (hA : IsClosed A) (hne : A.Nonempty) (ε : ℝ) :
    Tendsto (fun η => omega d (thick A η)) (𝓝[>] ε) (𝓝 (omega d (thick A ε))) := by
  simpa using tendsto_omega_thick_inter hA hne univ MeasurableSet.univ ε

/-- For every `t > ω(A_ε ∩ C)` some strictly larger radius still has `ω(A_η ∩ C) < t`. -/
lemma exists_gt_omega_thick_inter_lt {A : Set (X d)} (hA : IsClosed A) (hne : A.Nonempty)
    {C : Set (X d)} (hC : MeasurableSet C) {ε : ℝ} {t : ℝ≥0∞}
    (ht : omega d (thick A ε ∩ C) < t) : ∃ η > ε, omega d (thick A η ∩ C) < t := by
  have h := (tendsto_omega_thick_inter hA hne C hC ε).eventually_lt_const ht
  obtain ⟨η, h1, h2⟩ := (h.and self_mem_nhdsWithin).exists
  exact ⟨η, h2, h1⟩

/-- `ω` is invariant under linear isometries, as a preimage identity for the induced map of the
sphere (from `omega_map_linearIsometryEquiv`). -/
lemma omega_preimage_isometry (f : E d ≃ₗᵢ[ℝ] E d) {S : Set (X d)} (hS : MeasurableSet S) :
    omega d ((fun u : X d => (⟨f u, by simp⟩ : X d)) ⁻¹' S) = omega d S := by
  have hF : Measurable (fun u : X d => (⟨f u, by simp⟩ : X d)) :=
    ((f.continuous.comp continuous_subtype_val).subtype_mk _).measurable
  rw [← Measure.map_apply hF hS, omega_map_linearIsometryEquiv]

/-- `C_d` is continuous (a primitive of a continuous function, divided by a constant). -/
lemma continuous_capMeasure (d : ℕ) : Continuous (capMeasure d) := by
  unfold capMeasure
  exact (intervalIntegral.continuous_primitive
    (fun a b => (Real.continuous_sin.pow _).intervalIntegrable a b) 0).div_const _

lemma cap_eq_univ_of_pi_le {x₀ : E d} {s : ℝ} (hs : π ≤ s) : cap x₀ s = univ :=
  eq_univ_of_forall fun u => (angle_le_pi (u : E d) x₀).trans hs

lemma measurableSet_cap (x₀ : E d) (s : ℝ) : MeasurableSet (cap x₀ s) :=
  (isClosed_cap x₀ s).measurableSet

/-- The cap measure does not depend on the centre (`omega_cap` on both sides). -/
lemma omega_cap_congr (hd : 2 ≤ d) {a b : E d} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) {s : ℝ}
    (hs : 0 ≤ s) : omega d (cap a s) = omega d (cap b s) := by
  rcases le_or_gt s π with hsπ | hsπ
  · have h : (omega d).real (cap a s) = (omega d).real (cap b s) := by
      rw [omega_cap hd ha hs hsπ, omega_cap hd hb hs hsπ]
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 h
  · rw [cap_eq_univ_of_pi_le hsπ.le, cap_eq_univ_of_pi_le (x₀ := b) hsπ.le]

/-- `ω(Cap(x₀, s)) ≤ m` follows from `ω(Cap(x₀, s − η)) ≤ m` for all small `η > 0`
(continuity of `C_d`; `s > 0`). -/
lemma omega_cap_le_of_forall_sub_le (hd : 2 ≤ d) {x₀ : E d} (hx₀ : ‖x₀‖ = 1) {s : ℝ}
    (hs : 0 < s) {m : ℝ≥0∞} {η₀ : ℝ} (hη₀ : 0 < η₀)
    (h : ∀ η, 0 < η → η < η₀ → omega d (cap x₀ (s - η)) ≤ m) :
    omega d (cap x₀ s) ≤ m := by
  rcases lt_or_ge π s with hπs | hsπ
  · -- `s > π`: the cap is already the whole sphere, as is `Cap(x₀, s − η)` for small `η`
    set η := min (η₀ / 2) ((s - π) / 2) with hη
    have hη1 : 0 < η := lt_min (by linarith) (by linarith)
    have hη2 : η < η₀ := (min_le_left _ _).trans_lt (by linarith)
    have hη3 : π ≤ s - η := by
      have := min_le_right (η₀ / 2) ((s - π) / 2)
      linarith
    have := h η hη1 hη2
    rwa [cap_eq_univ_of_pi_le hη3, ← cap_eq_univ_of_pi_le (x₀ := x₀) hπs.le] at this
  · by_contra hcon
    replace hcon := not_le.1 hcon
    have hm : m ≠ ⊤ := ne_top_of_lt hcon
    have hreal : m.toReal < capMeasure d s := by
      rw [← omega_cap hd hx₀ hs.le hsπ, measureReal_def]
      exact (ENNReal.toReal_lt_toReal hm (measure_ne_top _ _)).2 hcon
    obtain ⟨δ, hδ, hcont⟩ := Metric.continuous_iff.1 (continuous_capMeasure d) s
      (capMeasure d s - m.toReal) (by linarith)
    set η := min (η₀ / 2) (min (δ / 2) (s / 2)) with hη
    have hη1 : 0 < η := lt_min (by linarith) (lt_min (by linarith) (by linarith))
    have hη2 : η < η₀ := (min_le_left _ _).trans_lt (by linarith)
    have hη3 : η < δ := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith)
    have hη4 : η < s := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by linarith)
    have h1 := h η hη1 hη2
    have h2 : capMeasure d (s - η) ≤ m.toReal := by
      rw [← omega_cap hd hx₀ (by linarith) (by linarith), measureReal_def]
      exact ENNReal.toReal_mono hm h1
    have h3 := hcont (s - η) (by rw [Real.dist_eq]; rw [abs_lt]; constructor <;> linarith)
    rw [Real.dist_eq, abs_lt] at h3
    linarith [h3.1]

/-! ### The open cap -/

/-- The open cap `{u : ∠(u, x₀) < r}`. -/
def ocap (x₀ : E d) (r : ℝ) : Set (X d) := {u | angle (u : E d) x₀ < r}

lemma isOpen_ocap {x₀ : X d} (r : ℝ) : IsOpen (ocap (x₀ : E d) r) :=
  isOpen_lt (continuous_angle_left x₀) continuous_const

lemma measurableSet_ocap {x₀ : X d} (r : ℝ) : MeasurableSet (ocap (x₀ : E d) r) :=
  (isOpen_ocap r).measurableSet

lemma ocap_subset_cap (x₀ : E d) (r : ℝ) : ocap x₀ r ⊆ cap x₀ r :=
  fun u h => (show angle (u : E d) x₀ < r from h).le

lemma cap_subset_ocap {x₀ : E d} {r r' : ℝ} (h : r < r') : cap x₀ r ⊆ ocap x₀ r' :=
  fun u hu => lt_of_le_of_lt (show angle (u : E d) x₀ ≤ r from hu) h

end LevyProof

end Sausage
