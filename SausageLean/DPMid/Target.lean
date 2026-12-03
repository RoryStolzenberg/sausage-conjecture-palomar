module

public import SausageLean.DPMid.FW
public import SausageLean.EndCell
public import SausageLean.AllD.DPDefs

@[expose] public section

/-!
# The target of a row, and the row's instance of `dp_bounds_mid`

`dp_bounds_mid` (a statement of the full formalization) states `(1 + 2.6·10⁻⁴) T_d ≤ ∫ w₂(α_E) dω`.
This file imports only its definitions (`AllD/DPDefs.lean`), so the rows do not depend on the
statement. A row
certifies `target/2^PM ≤ ∫ w₂(α_E) dω` (`row_bound`); `targetCheck` certifies
`(1 + 2.6·10⁻⁴) T_d ≤ target/2^PM` through `T_d = 2/K_d`, `K_d = ∫_0^π sin^d = Jsin d 0 π`
(`K_eq_integral_sin_pow`), enclosed by the same evaluator as `∫_0^π sin^{d−2}` (`zEncl`).

In words: `targetCheck d target` holds when `2 (1 + 2.6·10⁻⁴) · 2^PM` is at
most `target` times the lower end of the enclosure of `K_d`, i.e. when the shipped target is at
least the paper's `(1 + ε) T_d`.
-/

namespace Sausage.AllD.DPMid

open Sausage Sausage.Cert Sausage.Cert.DI Sausage.Small.DP Real Set MeasureTheory

theorem K_eq_Jsin {d : ℕ} (hd : 1 ≤ d) : K d = Jsin d 0 π := by
  rw [K_eq_integral_sin_pow hd, integral_sin_pow_eq_Jsin]

/-- `(1 + 26/100000) · 2 · 2^PM ≤ target · K_d.lo` with `K_d` enclosed at scale `2^64`. -/
def targetCheck (d : ℕ) (target : Int) : Bool :=
  decide (0 < (zEncl (d + 2)).lo) &&
    ile (100026 * 2 * twoPow PM * twoPow 64) (target * (zEncl (d + 2)).lo * 100000)

theorem target_ge_of_check {d : ℕ} (hd : 1 ≤ d) {target : Int} (h : targetCheck d target = true) :
    (1 + AllD.epsDPfloor) * T d ≤ (target : ℝ) / 2 ^ PM := by
  unfold targetCheck at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, ile_iff] at h
  obtain ⟨hpos, hle⟩ := h
  have hK := mem_zEncl (d + 2)
  rw [show d + 2 - 2 = d by omega, ← K_eq_Jsin hd] at hK
  set lo := (zEncl (d + 2)).lo
  have h64 : (0 : ℝ) < 2 ^ 64 := by positivity
  have hPM : (0 : ℝ) < 2 ^ PM := by positivity
  have hlo : (0 : ℝ) < lo := by exact_mod_cast hpos
  have hKlo : (lo : ℝ) / 2 ^ 64 ≤ K d := hK.lo_le
  have hKpos := K_pos d
  have hle' : (200052 : ℝ) * 2 ^ PM * 2 ^ 64 ≤ target * lo * 100000 := by
    have := (Int.cast_le (R := ℝ)).2 hle
    push_cast at this
    simpa [twoPow_cast] using this
  have htpos : (0 : ℝ) < target := by
    by_contra hneg
    push Not at hneg
    have : (target : ℝ) * lo * 100000 ≤ 0 := by
      have := mul_nonpos_of_nonpos_of_nonneg hneg hlo.le
      nlinarith
    have : (0 : ℝ) < 200052 * 2 ^ PM * 2 ^ 64 := by positivity
    linarith
  unfold T AllD.epsDPfloor
  rw [← mul_div_assoc, div_le_div_iff₀ hKpos hPM]
  have hK' : (target : ℝ) * (lo / 2 ^ 64) ≤ target * K d := mul_le_mul_of_nonneg_left hKlo htpos.le
  have : (1 + 2.6e-4 : ℝ) * 2 * 2 ^ PM ≤ target * (lo / 2 ^ 64) := by
    rw [mul_div_assoc', le_div_iff₀ h64]
    norm_num
    nlinarith
  linarith

/-- **A certified row is an instance of `dp_bounds_mid`.** The family, the row, its certificate,
the FW table and the target, each through its gate. -/
theorem dp_row_of_checks {F : FamG} {R : RowG} {W : FwG} {C : DPCertBar} {d k : ℕ}
    (hd : F.d = d) (hk : R.k = k) (hL : F.Lnum = 2 * (F.Lden : Int))
    (hF : F.famCheck = true) (hR : R.rowCheck F = true) (hB : bandsMatch F R C = true)
    (hCbar : C.Cbar = F.Cbar) (hC : dpCheckBar C = true) (hT : W.tabCheck = true)
    (hW : fwRowCheck F R W = true) (htgt : targetCheck d R.target = true) :
    ∀ Ecode : Finset (E d), Ecode.card = k → (∀ η ∈ Ecode, ‖η‖ = 1) →
      Separated Ecode gamma0 → zeta Ecode ≤ tHole 2 →
      (1 + AllD.epsDPfloor) * T d ≤ ∫ u, wKernel d 2 (alphaE Ecode (u : E d)) ∂(omega d) := by
  subst hd hk
  have hFF := FamG.famFacts_of_check hF
  obtain ⟨hRF, hlen⟩ := RowG.rowFacts_of_check hF hR
  have hL2 : F.L = 2 := by
    have hden : (0 : ℝ) < F.Lden := by exact_mod_cast FamG.Lden_pos hFF.shape
    unfold FamG.L
    rw [div_eq_iff hden.ne']
    exact_mod_cast hL
  have hd1 : 1 ≤ F.d := by have := FamG.three_le_d hFF.shape; omega
  intro Ecode hcard hunit hsep hζ
  have hE : Ecode ∈ rowClass F.d R.k F.L := ⟨hcard, hunit, hsep, by rw [hL2]; exact hζ⟩
  have h := row_bound hFF hRF hlen hB hCbar hC (floors_of_fw hFF hRF hT hW) Ecode hE
  rw [hL2] at h
  exact (target_ge_of_check hd1 htgt).trans h

end Sausage.AllD.DPMid
