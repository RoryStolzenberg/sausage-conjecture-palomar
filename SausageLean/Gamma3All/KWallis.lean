module

public import SausageLean.Analytic
public import SausageLean.Cert.Dyadic

@[expose] public section

/-!
# A `d`-generic enclosure of `K_d` for the `Γ₃ > 0` certificates

`K_d = κ_d / κ_{d−1}` obeys `K_{n+3} = (n+2)/(n+3) · K_{n+1}`, which is `K_mul_succ`
(`K_{n+2} K_{n+1} = 2π/(n+2)`) taken at `n` and `n + 1` and divided. With
`K_1 = 2` and `K_2 = π/2` this makes `K_d` an explicit rational at odd `d` and an explicit
rational times `π` at even `d` (`kWallis`, `K_eq_kWallis`), so `KgenDI p d` encloses `K_d` at
scale `2^p` for every `d ≥ 1` (`mem_KgenDI`). Each per-`d` certificate evaluates `KgenDI` once
and passes a literal superset of it to the checker (`inclDI`, `mem_of_inclDI`), so no box
recomputes `K_d`.

The same construction serves the `Φ > 0` certificates; it is restated here so that the
`Γ₃ > 0` certificates import nothing beyond the analytic constants and the dyadic
interval arithmetic.

In words: `inclDI I J` holds when `J`'s lower end is at most `I`'s and `J`'s
upper end is at least `I`'s, i.e. when `J` contains `I`.
-/

open Real Sausage Sausage.Cert Sausage.Cert.DI

namespace Sausage.Gamma3All

/-- `(num, den)` with `K_d = num/den` at odd `d` and `K_d = (num/den) π` at even `d ≥ 2`
(the value at `d = 0` is not used). -/
def kWallis : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | 1 => (2, 1)
  | 2 => (1, 2)
  | n + 3 => ((kWallis (n + 1)).1 * (n + 2), (kWallis (n + 1)).2 * (n + 3))

theorem kWallis_den_pos : ∀ d, 0 < (kWallis d).2
  | 0 => by simp [kWallis]
  | 1 => by simp [kWallis]
  | 2 => by simp [kWallis]
  | n + 3 => by
    simp only [kWallis]
    exact Nat.mul_pos (kWallis_den_pos (n + 1)) (by omega)

theorem K_one : K 1 = 2 := by
  have h := K_mul_succ 0
  rw [K_two] at h
  have hpi := Real.pi_pos
  norm_num at h
  field_simp at h
  linarith

/-- `K_{n+3} = (n+2)/(n+3) · K_{n+1}`. -/
theorem K_add_three (n : ℕ) : K (n + 3) = ((n : ℝ) + 2) / ((n : ℝ) + 3) * K (n + 1) := by
  have h1 := K_mul_succ (n + 1)
  have h0 := K_mul_succ n
  have hK2 := K_pos (n + 2)
  push_cast at h1 h0
  rw [show n + 1 + 2 = n + 3 by ring, show n + 1 + 1 = n + 2 by ring] at h1
  have e1 : K (n + 3) = 2 * π / ((n : ℝ) + 1 + 2) / K (n + 2) := eq_div_of_mul_eq hK2.ne' h1
  have e0 : K (n + 1) = 2 * π / ((n : ℝ) + 2) / K (n + 2) :=
    eq_div_of_mul_eq hK2.ne' (by rw [mul_comm]; exact h0)
  rw [e1, e0]
  have : (n : ℝ) + 3 ≠ 0 := by positivity
  have : (n : ℝ) + 2 ≠ 0 := by positivity
  field_simp
  ring

/-- **`K_d` in closed form**, every `d ≥ 1`. -/
theorem K_eq_kWallis : ∀ d, 1 ≤ d →
    K d = ((kWallis d).1 : ℝ) / ((kWallis d).2 : ℝ) * (if d % 2 = 1 then 1 else π)
  | 0, h => absurd h (by omega)
  | 1, _ => by simp [kWallis, K_one]
  | 2, _ => by simp [kWallis, K_two]; ring
  | n + 3, _ => by
    rw [K_add_three, K_eq_kWallis (n + 1) (by omega)]
    simp only [kWallis, show (n + 3) % 2 = (n + 1) % 2 by omega]
    have h1 : (((kWallis (n + 1)).2 : ℕ) : ℝ) ≠ 0 := by
      have := kWallis_den_pos (n + 1); positivity
    push_cast
    field_simp

/-- `K_d` at scale `2^p`: the Wallis rational, times the enclosure of `π` at even `d`. -/
def KgenDI (p d : ℕ) : DI :=
  if d % 2 = 1 then ofRat p (kWallis d).1 (kWallis d).2
  else mul p (piI p) (ofRat p (kWallis d).1 (kWallis d).2)

theorem mem_KgenDI (p : ℕ) {d : ℕ} (hd : 1 ≤ d) : Mem p (KgenDI p d) (K d) := by
  have hq := mem_ofRat p ((kWallis d).1 : Int) (kWallis_den_pos d)
  push_cast at hq
  rw [K_eq_kWallis d hd]
  unfold KgenDI
  split_ifs with h
  · simpa using hq
  · rw [mul_comm]
    exact mem_mul (mem_piI p) hq

/-- `J ⊇ I`. -/
def inclDI (I J : DI) : Bool := ile J.lo I.lo && ile I.hi J.hi

theorem mem_of_inclDI {p : ℕ} {I J : DI} {x : ℝ} (hx : Mem p I x) (h : inclDI I J = true) :
    Mem p J x := by
  unfold inclDI at h
  simp only [Bool.and_eq_true, ile_iff] at h
  have h2p := twoPow_cast_pos p
  refine ⟨le_trans ?_ hx.1, le_trans hx.2 ?_⟩
  · exact div_le_div_of_nonneg_right (by exact_mod_cast h.1) h2p.le
  · exact div_le_div_of_nonneg_right (by exact_mod_cast h.2) h2p.le

end Sausage.Gamma3All
