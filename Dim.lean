module

public import Gamma3All.D24
public import PhiLow.D24
public import MidRow.DispD24

@[expose] public section

/-!
# The dimension

`D` is the dimension of this entry. Apart from the hypothesis on `d` in the statements of
`Challenge.lean` and `Solution.lean`, and the certificate modules, each generated for one
dimension, this is the only file that names it. The assembly `FixedDim/Spine.lean` is written
for any `D ≥ 8` and takes from this file the three dimension-specific certificates below, restated
with `D` in place of the numeral:

* `triple_cert`, the triple-arity certificate `F_D > 0` on `[γ₀, π]`;
* `phi_cert`, the low-range `Φ` certificate, `Φ_D > 0` on `[arccos t(2), R_max(m*_D, γ₀)]`;
* `dp_ks` and `dp_cleared`, the arities `k` whose middle-range DP row is kernel-checked, and the
  DP bound for each of them. The spine checks that `dp_ks` contains every `k ∈ [4, m*_D − 1]`.

Each restatement is checked against the imported certificate when this file is compiled, so the
value of `D` and the three imports must name the same dimension.
-/

open MeasureTheory Real

namespace Sausage.FixedDim

/-- The dimension. -/
abbrev D : ℕ := 24

/-- The triple-arity certificate at `d = D`: `F_D > 0` on `[γ₀, π]`. -/
theorem triple_cert : ∀ γ : ℝ, gamma0 ≤ γ → γ ≤ π → 0 < Cert1D.Fgam D γ :=
  Gamma3All.D24.F_pos

/-- The low-range `Φ` certificate at `d = D`. -/
theorem phi_cert {R : ℝ} (h1 : Real.arccos (tHole 2) ≤ R) (h2 : R ≤ Rmax D (mstar D) gamma0) :
    0 < Phi D R :=
  AllD.PhiCert.Low.D24.pos h1 h2

/-- The arities at `d = D` whose middle-range DP row is kernel-checked. -/
abbrev dp_ks : List ℕ := AllD.DPMid.Disp.D24.ks

/-- The middle-range DP bound at `d = D`, for every arity in `dp_ks`. -/
theorem dp_cleared {k : ℕ} (hk : k ∈ dp_ks) (Ecode : Finset (E D)) (hcard : Ecode.card = k)
    (hE : ∀ η ∈ Ecode, ‖η‖ = 1) (hsep : Separated Ecode gamma0) (hζ : zeta Ecode ≤ tHole 2) :
    (1 + AllD.epsDPfloor) * T D ≤ ∫ u, wKernel D 2 (alphaE Ecode (u : E D)) ∂(omega D) :=
  AllD.DPMid.Disp.D24.cleared hk Ecode hcard hE hsep hζ

end Sausage.FixedDim
