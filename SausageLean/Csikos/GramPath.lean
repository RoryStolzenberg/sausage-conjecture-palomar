module

public import Mathlib

@[expose] public section

/-!
# Gram-matrix paths: realisation, congruence, local smooth realisation, continuity

The first-variation proofs of the Csikós-type monotonicity statements (the code-contraction lemma,
the profile-rate lemma, the layer-variation lemma, the Csikós-type union theorem) move a
configuration of `k` points along the straight segment of Gram matrices

  `A(s) = (1 - s) • H₀ + s • H₁`,  `s ∈ [0, 1]`  (`gramSeg`),

between the Gram matrices `H₀`, `H₁` of the two end configurations. This file is the
linear-algebra and topology half of that argument. It holds in any finite-dimensional real
inner product space `V`, for any finite index type `ι` with `card ι ≤ finrank ℝ V` where a
realisation is needed, so the same statements serve `ℝ^d` and the lift to `ℝ^{d+2}` used by
the Csikós-type union theorem.

It replaces the analytic realisation of the paper's proof of the Csikós-type union theorem
(Rellich's theorem, Kato 1995, Chapter II, Theorem 6.1) by an exact local realisation that uses only
the spectral theorem: at an interior `s₀`, `ker A(s₀) = ker H₀ ∩ ker H₁`, so
`A(s₀ + t) = A(s₀) + t • (H₁ - H₀)` is realised by `x ↦ (1 + t T)^{1/2} x` applied to a realisation
of `A(s₀)`, for a self-adjoint `T` with `⟪X₀ i, T (X₀ j)⟫ = (H₁ - H₀) i j`.

A straight segment between the two configurations themselves is not usable: relabelling an
orthonormal pair `(e₁, e₂)` to `(e₂, e₁)` keeps the Gram matrix `1`, while the normalised
vector segment makes the two points coincide at `s = 1/2`.

## Fixed statements

Each line says which consumer uses the statement, and why it has this form.

1. `exists_linearIsometryEquiv_of_gram_eq`: `gram X = gram Y → ∃ L : V ≃ₗᵢ[ℝ] V, ∀ i,
   L (X i) = Y i`. Consumed through `eq_of_gram_eq_of_invariant` by every corollary: a
   rotation-invariant quantity (a cap-union measure, a layer functional) takes one value on
   all realisations of one Gram matrix. Stated in one space `V`, because the consumers
   compare configurations in the same sphere.
2. `exists_gram_eq_of_posSemidef`: a positive semidefinite `ι × ι` matrix is the Gram matrix
   of some `X : ι → V` when `card ι ≤ finrank ℝ V`. Consumed by `exists_gramPath`; the bound
   `card ι ≤ finrank ℝ V` is exactly the hypothesis `p ≤ d` (resp. `p ≤ d + 2` after the lift)
   of the corollaries.
3. `exists_gramPath`: `∃ X : ℝ → ι → V, X 0 = Y₀ ∧ X 1 = Y₁ ∧ ∀ s ∈ [0, 1],
   gram (X s) = gramSeg (gram Y₀) (gram Y₁) s`. The path a corollary evaluates its quantity
   on. The endpoints are the given configurations themselves (not only congruent to them), so
   the corollary's conclusion needs no transport at `s = 0, 1`. Stated existentially, so no
   value outside `[0, 1]` is ever used.
4. `exists_local_gram_curve`: given `X₀`, a symmetric `D` vanishing on the coefficient
   vectors `c` with `∑ c i • X₀ i = 0`, there are `δ > 0` and an analytic `X` on the ball of
   radius `δ` about `0` with `X 0 = X₀` and `gram (X t) = gram X₀ + t • D`. The engine of 5;
   stated without any segment, so that other affine Gram families can reuse it.
5. `exists_local_realisation_gramSeg`: at `s₀ ∈ (0, 1)` and any `X₀` realising `A(s₀)`, an
   analytic `X` on a ball about `s₀` with `X s₀ = X₀` and `gram (X s) = A(s)`. This is the
   `C¹` motion of points to which the first-variation formula of the layer-variation lemma applies;
   analytic, so any smoothness order the consumer asks for follows by `ContDiffOn.of_le`.
6. `eventuallyEq_local_realisation`: for `X` from 3, an invariant `F` and `s₀ ∈ (0, 1)`,
   a curve `X'` as in 5 with `X' s₀ = X s₀`, unit vectors near `s₀` when the endpoints are
   unit, and `F ∘ X =ᶠ[𝓝 s₀] F ∘ X'`. This is the form in which a corollary takes the
   derivative of `s ↦ F (X s)` at an interior point: `HasDerivAt.congr_of_eventuallyEq`.
7. `continuousOn_of_gram_param`: for `F` continuous on `K ×ˢ univ` (`K` compact) and
   invariant on equal Gram matrices, `a ↦ F (X a, p a)` is continuous on `s` whenever
   `a ↦ gram (X a)` and `p` are, and `X` maps `s` into `K`. Compactness replaces any
   continuous choice of realisation. The parameter `p` carries the cap radius, for the joint
   continuity in `(s, x)` of the layer-variation lemma along a path.
   `continuousOn_comp_gramPath` is its form for 3 with unit end configurations.
8. Entries strictly inside `(-1, 1)`: `gramPath_ne`, `gramPath_ne_neg`. Points distinct at
   both ends stay distinct on `[0, 1]`; a pair antipodal at no more than one end is not
   antipodal on `(0, 1)`. These are the "pairwise distinct, non-antipodal" hypotheses of the
   first-variation formula.

Only Mathlib is imported.
-/

open Matrix Filter Topology Metric Set Module
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace Sausage.Csikos

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {ι : Type*}

/-! ### The straight Gram segment -/

/-- The straight segment of Gram matrices, `A(s) = (1 - s) • H₀ + s • H₁`. -/
def gramSeg (H₀ H₁ : Matrix ι ι ℝ) (s : ℝ) : Matrix ι ι ℝ := (1 - s) • H₀ + s • H₁

theorem gramSeg_apply (H₀ H₁ : Matrix ι ι ℝ) (s : ℝ) (i j : ι) :
    gramSeg H₀ H₁ s i j = (1 - s) * H₀ i j + s * H₁ i j := by
  simp [gramSeg]

@[simp] theorem gramSeg_zero (H₀ H₁ : Matrix ι ι ℝ) : gramSeg H₀ H₁ 0 = H₀ := by
  simp [gramSeg]

@[simp] theorem gramSeg_one (H₀ H₁ : Matrix ι ι ℝ) : gramSeg H₀ H₁ 1 = H₁ := by
  simp [gramSeg]

/-- The segment is affine: `A(s) = A(s₀) + (s - s₀) • (H₁ - H₀)`. -/
theorem gramSeg_eq_add (H₀ H₁ : Matrix ι ι ℝ) (s s₀ : ℝ) :
    gramSeg H₀ H₁ s = gramSeg H₀ H₁ s₀ + (s - s₀) • (H₁ - H₀) := by
  ext i j
  simp only [gramSeg_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  ring

theorem continuous_gramSeg (H₀ H₁ : Matrix ι ι ℝ) : Continuous (gramSeg H₀ H₁) := by
  unfold gramSeg
  fun_prop

theorem hasDerivAt_gramSeg_apply (H₀ H₁ : Matrix ι ι ℝ) (i j : ι) (s : ℝ) :
    HasDerivAt (fun s => gramSeg H₀ H₁ s i j) (H₁ i j - H₀ i j) s := by
  have h := ((hasDerivAt_id s).mul_const (H₁ i j - H₀ i j)).const_add (H₀ i j)
  convert h using 1
  · funext t
    simp only [gramSeg_apply, id]
    ring
  · ring

theorem posSemidef_gramSeg [Fintype ι] {H₀ H₁ : Matrix ι ι ℝ} (h₀ : H₀.PosSemidef)
    (h₁ : H₁.PosSemidef) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : (gramSeg H₀ H₁ s).PosSemidef :=
  (h₀.smul (sub_nonneg.2 hs.2)).add (h₁.smul hs.1)

/-! ### Gram matrices of configurations -/

theorem norm_sq_eq_gram (X : ι → V) (i : ι) : ‖X i‖ ^ 2 = gram ℝ X i i := by
  rw [gram_apply, real_inner_self_eq_norm_sq]

theorem gram_isSymm (X : ι → V) : (gram ℝ X).IsSymm :=
  Matrix.IsSymm.ext fun i j => by simp [gram_apply, real_inner_comm]

theorem continuous_gram : Continuous (fun X : ι → V => gram ℝ X) :=
  continuous_matrix fun i j => (continuous_apply i).inner (continuous_apply j)

variable [Fintype ι]

/-- The inner product of two linear combinations of `X` is the Gram bilinear form. -/
theorem inner_sum_smul_sum_smul (X : ι → V) (c c' : ι → ℝ) :
    ⟪∑ i, c i • X i, ∑ i, c' i • X i⟫ = c ⬝ᵥ (gram ℝ X *ᵥ c') := by
  rw [← star_dotProduct_gram_mulVec]
  simp

/-- If `∑ c i • Y i = 0` then `gram Y *ᵥ c = 0`. -/
theorem gram_mulVec_eq_zero {Y : ι → V} {c : ι → ℝ} (h : ∑ i, c i • Y i = 0) :
    gram ℝ Y *ᵥ c = 0 := by
  funext j
  have : ∑ i, ⟪Y j, Y i⟫ * c i = ⟪Y j, ∑ i, c i • Y i⟫ := by
    simp [inner_sum, inner_smul_right, mul_comm]
  simp only [Matrix.mulVec, dotProduct, gram_apply, Pi.zero_apply]
  rw [this, h, inner_zero_right]

/-! ### Congruence: equal Gram matrices give a linear isometry -/

section FiniteDim

variable [FiniteDimensional ℝ V]

/-- **Congruence.** Two configurations with the same Gram matrix differ by a linear isometry
of `V`. -/
theorem exists_linearIsometryEquiv_of_gram_eq {X Y : ι → V} (h : gram ℝ X = gram ℝ Y) :
    ∃ L : V ≃ₗᵢ[ℝ] V, ∀ i, L (X i) = Y i := by
  classical
  set LX := Fintype.linearCombination ℝ X with hLX
  set LY := Fintype.linearCombination ℝ Y with hLY
  have hnorm : ∀ c, ‖LX c‖ = ‖LY c‖ := by
    intro c
    have hi : ⟪LX c, LX c⟫ = ⟪LY c, LY c⟫ := by
      simp only [LX, LY, Fintype.linearCombination_apply, inner_sum_smul_sum_smul, h]
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hi
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hi
  have hker : LinearMap.ker LX ≤ LinearMap.ker LY := by
    intro c hc
    rw [LinearMap.mem_ker] at hc ⊢
    rw [← norm_eq_zero, ← hnorm, hc, norm_zero]
  let φ₀ : LinearMap.range LX →ₗ[ℝ] V :=
    ((LinearMap.ker LX).liftQ LY hker).comp LX.quotKerEquivRange.symm.toLinearMap
  have hφ₀ : ∀ c, φ₀ ⟨LX c, LinearMap.mem_range_self LX c⟩ = LY c := by
    intro c
    simp [φ₀, LinearMap.quotKerEquivRange_symm_apply_image]
  let φ : LinearMap.range LX →ₗᵢ[ℝ] V :=
    { φ₀ with
      norm_map' := by
        rintro ⟨_, c, rfl⟩
        change ‖φ₀ ⟨LX c, LinearMap.mem_range_self LX c⟩‖ = ‖LX c‖
        rw [hφ₀, hnorm] }
  refine ⟨φ.extend.toLinearIsometryEquiv rfl, fun i => ?_⟩
  have hX : X i = LX (Pi.single i 1) := by
    simp [LX, Fintype.linearCombination_apply_single]
  have hY : Y i = LY (Pi.single i 1) := by
    simp [LY, Fintype.linearCombination_apply_single]
  rw [LinearIsometry.coe_toLinearIsometryEquiv, hX, hY, ← hφ₀]
  exact LinearIsometry.extend_apply φ ⟨LX (Pi.single i 1), LinearMap.mem_range_self LX _⟩

/-- A quantity invariant under linear isometries takes one value on all configurations with a
given Gram matrix. -/
theorem eq_of_gram_eq_of_invariant {β : Type*} {F : (ι → V) → β}
    (hF : ∀ (L : V ≃ₗᵢ[ℝ] V) (X : ι → V), F (fun i => L (X i)) = F X) {X Y : ι → V}
    (h : gram ℝ X = gram ℝ Y) : F X = F Y := by
  obtain ⟨L, hL⟩ := exists_linearIsometryEquiv_of_gram_eq h
  rw [← hF L X]
  congr 1
  funext i
  exact hL i

/-! ### Realisation of a positive semidefinite matrix -/

open scoped MatrixOrder in
/-- **Realisation.** A positive semidefinite `ι × ι` matrix is the Gram matrix of a
configuration in `V`, provided `card ι ≤ finrank ℝ V`. The configuration is the columns of
the square root of the matrix, placed on an orthonormal family of `V`. -/
theorem exists_gram_eq_of_posSemidef {H : Matrix ι ι ℝ} (hH : H.PosSemidef)
    (hk : Fintype.card ι ≤ finrank ℝ V) : ∃ X : ι → V, gram ℝ X = H := by
  classical
  obtain ⟨e, he⟩ : ∃ e : ι → V, Orthonormal ℝ e := by
    let b := stdOrthonormalBasis ℝ V
    exact ⟨fun i => b (Fin.castLE hk (Fintype.equivFin ι i)),
      b.orthonormal.comp _ ((Fin.castLE_injective hk).comp (Fintype.equivFin ι).injective)⟩
  set R := CFC.sqrt H
  have h0 : 0 ≤ H := Matrix.nonneg_iff_posSemidef.2 hH
  have hRR : R * R = H := CFC.sqrt_mul_sqrt_self H h0
  have hRT : Rᵀ = R := by
    have hsa : IsSelfAdjoint R := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg H)
    simpa [Matrix.star_eq_conjTranspose] using hsa.star_eq
  refine ⟨fun i => ∑ r, R r i • e r, ?_⟩
  ext i j
  rw [gram_apply, he.inner_sum, ← hRR, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Matrix.transpose_apply R r i, hRT]
  simp

/-- **The Gram path.** For configurations `Y₀`, `Y₁` in `V` with `card ι ≤ finrank ℝ V`
there is a configuration path through the straight Gram segment, starting at `Y₀` and
ending at `Y₁`. -/
theorem exists_gramPath (Y₀ Y₁ : ι → V) (hk : Fintype.card ι ≤ finrank ℝ V) :
    ∃ X : ℝ → ι → V, X 0 = Y₀ ∧ X 1 = Y₁ ∧
      ∀ s ∈ Icc (0 : ℝ) 1, gram ℝ (X s) = gramSeg (gram ℝ Y₀) (gram ℝ Y₁) s := by
  classical
  choose Z hZ using fun s : Icc (0 : ℝ) 1 =>
    exists_gram_eq_of_posSemidef (V := V)
      (posSemidef_gramSeg (posSemidef_gram ℝ Y₀) (posSemidef_gram ℝ Y₁) s.2) hk
  refine ⟨fun s => if s = 0 then Y₀ else if s = 1 then Y₁ else
      if h : s ∈ Icc (0 : ℝ) 1 then Z ⟨s, h⟩ else Y₀, by simp, by simp, ?_⟩
  intro s hs
  by_cases h0 : s = 0
  · simp [h0]
  by_cases h1 : s = 1
  · simp [h1]
  simp only [h0, h1, hs, ite_false, dite_true]
  exact hZ ⟨s, hs⟩

end FiniteDim

/-! ### Local smooth realisation -/

section Local

variable [FiniteDimensional ℝ V]

/-- **Local smooth realisation of an affine Gram family.** Let `D` be symmetric and vanish on
every coefficient vector `c` with `∑ c i • X₀ i = 0`. Then `gram X₀ + t • D` is the Gram
matrix of `X t` for `|t| < δ`, with `X` analytic and `X 0 = X₀`.

Construction: a self-adjoint `T` with `⟪X₀ i, T (X₀ j)⟫ = D i j` (`T = Q† D Q` for a
generalised inverse `Q` of `c ↦ ∑ c i • X₀ i`), its eigenbasis `u` with eigenvalues `μ`, and
`X t i = ∑ r, √(1 + t μ r) ⟪u r, X₀ i⟫ • u r`, which is `(1 + t T)^{1/2} (X₀ i)`. -/
theorem exists_local_gram_curve (X₀ : ι → V) (D : Matrix ι ι ℝ) (hD : D.IsSymm)
    (hker : ∀ c : ι → ℝ, ∑ i, c i • X₀ i = 0 → D *ᵥ c = 0) :
    ∃ δ > 0, ∃ X : ℝ → ι → V, X 0 = X₀ ∧ ContDiffOn ℝ ω X (ball 0 δ) ∧
      ∀ t ∈ ball (0 : ℝ) δ, gram ℝ (X t) = gram ℝ X₀ + t • D := by
  classical
  set L := Fintype.linearCombination ℝ X₀ with hL
  -- a generalised inverse `Q` of `L`: `L (Q (L c)) = L c`
  obtain ⟨s, hs⟩ := L.rangeRestrict.exists_rightInverse_of_surjective L.range_rangeRestrict
  obtain ⟨Q, hQ⟩ := LinearMap.exists_extend s
  have hLQ : ∀ c, L (Q (L c)) = L c := by
    intro c
    have h1 : Q (L c) = s ⟨L c, LinearMap.mem_range_self L c⟩ := by
      rw [← hQ]
      rfl
    have h2 := congrArg Subtype.val (LinearMap.congr_fun hs ⟨L c, LinearMap.mem_range_self L c⟩)
    rw [h1]
    simpa using h2
  have hXi : ∀ i, X₀ i = L (Pi.single i 1) := fun i => by
    simp [L, Fintype.linearCombination_apply_single]
  -- `Q (X₀ i)` and the basis vector `Pi.single i 1` have the same image under `D`
  have hDP : ∀ i, D *ᵥ Q (X₀ i) = D *ᵥ Pi.single i 1 := by
    intro i
    have h0 : ∑ j, (Q (X₀ i) - Pi.single i 1 : ι → ℝ) j • X₀ j = 0 := by
      rw [← Fintype.linearCombination_apply, ← hL, map_sub, hXi, hLQ, sub_self]
    have := hker _ h0
    rwa [Matrix.mulVec_sub, sub_eq_zero] at this
  have hsymm : ∀ v w : ι → ℝ, v ⬝ᵥ (D *ᵥ w) = w ⬝ᵥ (D *ᵥ v) := by
    intro v w
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hD.eq, dotProduct_comm]
  -- Riesz representers of the coordinates of `Q`
  let q : ι → V := fun a => (InnerProductSpace.toDual ℝ V).symm
    (LinearMap.toContinuousLinearMap ((LinearMap.proj a).comp Q))
  have hq : ∀ a x, ⟪q a, x⟫ = Q x a := by
    intro a x
    simp [q, InnerProductSpace.toDual_symm_apply]
  -- the self-adjoint operator `T = Q† D Q`
  let T : V →ₗ[ℝ] V := (Fintype.linearCombination ℝ q).comp ((Matrix.mulVecLin D).comp Q)
  have hTinner : ∀ x y, ⟪x, T y⟫ = Q x ⬝ᵥ (D *ᵥ Q y) := by
    intro x y
    simp only [T, LinearMap.comp_apply, Matrix.mulVecLin_apply, Fintype.linearCombination_apply,
      inner_sum, inner_smul_right, dotProduct]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [real_inner_comm, hq, mul_comm]
  have hT : T.IsSymmetric := by
    intro x y
    rw [real_inner_comm, hTinner, hTinner, hsymm]
  have hTD : ∀ i j, ⟪X₀ i, T (X₀ j)⟫ = D i j := by
    intro i j
    rw [hTinner, hDP, hsymm, hDP]
    simp [Matrix.mulVec_single, hD.apply j i]
  -- spectral decomposition of `T`
  set u := hT.eigenvectorBasis (rfl : finrank ℝ V = finrank ℝ V) with hu
  set μ := hT.eigenvalues (rfl : finrank ℝ V = finrank ℝ V) with hμ
  have hTu : ∀ r, T (u r) = μ r • u r := fun r => by
    have h := hT.apply_eigenvectorBasis rfl r
    rw [RCLike.ofReal_real_eq_id, id] at h
    exact h
  have hTX : ∀ j, T (X₀ j) = ∑ r, (⟪u r, X₀ j⟫ * μ r) • u r := by
    intro j
    conv_lhs => rw [← u.sum_repr' (X₀ j)]
    simp [map_sum, map_smul, hTu, smul_smul]
  -- the radius
  set S := ∑ r, |μ r| with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun r _ => abs_nonneg _
  have hpos : ∀ t ∈ ball (0 : ℝ) (1 / (1 + S)), ∀ r, 0 < 1 + t * μ r := by
    intro t ht r
    rw [mem_ball, dist_zero_right, Real.norm_eq_abs, lt_div_iff₀ (by positivity)] at ht
    have hr : |μ r| ≤ S := Finset.single_le_sum (f := fun r => |μ r|)
      (fun r _ => abs_nonneg _) (Finset.mem_univ r)
    have h1 : |t * μ r| < 1 := by
      rw [abs_mul]
      nlinarith [abs_nonneg t, abs_nonneg (μ r)]
    linarith [neg_abs_le (t * μ r)]
  refine ⟨1 / (1 + S), by positivity, fun t i => ∑ r, (√(1 + t * μ r) * ⟪u r, X₀ i⟫) • u r,
    ?_, ?_, ?_⟩
  · funext i
    simp [u.sum_repr']
  · refine contDiffOn_pi.2 fun i => ContDiffOn.sum fun r _ => ?_
    refine ContDiffOn.smul (ContDiffOn.mul ?_ contDiffOn_const) contDiffOn_const
    exact ContDiffOn.sqrt (by fun_prop) fun t ht => (hpos t ht r).ne'
  · intro t ht
    ext i j
    rw [gram_apply, u.orthonormal.inner_sum, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      gram_apply, ← hTD, hTX, ← u.sum_inner_mul_inner (X₀ i) (X₀ j)]
    simp only [inner_sum, inner_smul_right, Finset.mul_sum, ← Finset.sum_add_distrib,
      conj_trivial]
    refine Finset.sum_congr rfl fun r _ => ?_
    have h := Real.mul_self_sqrt (hpos t ht r).le
    rw [real_inner_comm (u r) (X₀ i)]
    linear_combination (⟪u r, X₀ i⟫ * ⟪u r, X₀ j⟫) * h

/-- **Local smooth realisation of the Gram segment.** At `s₀ ∈ (0, 1)`, every configuration
`X₀` realising `A(s₀)` is the value at `s₀` of an analytic curve realising `A(s)` near `s₀`.
The hypothesis of `exists_local_gram_curve` holds because `ker A(s₀) = ker H₀ ∩ ker H₁`
inside the segment. -/
theorem exists_local_realisation_gramSeg (Y₀ Y₁ : ι → V) {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1)
    (X₀ : ι → V) (hX₀ : gram ℝ X₀ = gramSeg (gram ℝ Y₀) (gram ℝ Y₁) s₀) :
    ∃ δ > 0, ∃ X : ℝ → ι → V, X s₀ = X₀ ∧ ContDiffOn ℝ ω X (ball s₀ δ) ∧
      ∀ s ∈ ball s₀ δ, gram ℝ (X s) = gramSeg (gram ℝ Y₀) (gram ℝ Y₁) s := by
  have hD : (gram ℝ Y₁ - gram ℝ Y₀).IsSymm := (gram_isSymm Y₁).sub (gram_isSymm Y₀)
  have hker : ∀ c : ι → ℝ, ∑ i, c i • X₀ i = 0 → (gram ℝ Y₁ - gram ℝ Y₀) *ᵥ c = 0 := by
    intro c hc
    have hq : ∀ Y : ι → V, c ⬝ᵥ (gram ℝ Y *ᵥ c) = ‖∑ i, c i • Y i‖ ^ 2 := by
      intro Y
      rw [← inner_sum_smul_sum_smul, real_inner_self_eq_norm_sq]
    have hsum : (1 - s₀) * ‖∑ i, c i • Y₀ i‖ ^ 2 + s₀ * ‖∑ i, c i • Y₁ i‖ ^ 2 = 0 := by
      have h := hq X₀
      rw [hc, norm_zero, hX₀, gramSeg, Matrix.add_mulVec, Matrix.smul_mulVec,
        Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul, hq, hq] at h
      simpa using h
    have h1s : 0 < 1 - s₀ := sub_pos.2 hs₀.2
    have hn₀ : ‖∑ i, c i • Y₀ i‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖∑ i, c i • Y₀ i‖, sq_nonneg ‖∑ i, c i • Y₁ i‖, hs₀.1]
    have hn₁ : ‖∑ i, c i • Y₁ i‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖∑ i, c i • Y₀ i‖, sq_nonneg ‖∑ i, c i • Y₁ i‖, hs₀.1]
    have e₀ : ∑ i, c i • Y₀ i = 0 := by simpa using hn₀
    have e₁ : ∑ i, c i • Y₁ i = 0 := by simpa using hn₁
    rw [Matrix.sub_mulVec, gram_mulVec_eq_zero e₀, gram_mulVec_eq_zero e₁, sub_zero]
  obtain ⟨δ, hδ, X, hX0, hXs, hXg⟩ := exists_local_gram_curve X₀ _ hD hker
  have hmaps : MapsTo (fun s => s - s₀) (ball s₀ δ) (ball 0 δ) := by
    intro s hs
    simpa [mem_ball, dist_eq_norm] using hs
  refine ⟨δ, hδ, fun s => X (s - s₀), by simp [hX0], ?_, ?_⟩
  · exact hXs.comp (by fun_prop) hmaps
  · intro s hs
    rw [hXg _ (hmaps hs), hX₀, ← gramSeg_eq_add]

end Local

/-! ### Continuity by compactness -/

omit [Fintype ι] in
/-- **Continuity through the Gram matrix.** Let `F` be continuous on `K ×ˢ univ` for a compact
set `K` of configurations, and let `F (X, p) = F (Y, p)` whenever `X, Y ∈ K` have the same Gram
matrix. If `X` maps `s` into `K` and both `a ↦ gram (X a)` and `p` are continuous on `s`, then
so is `a ↦ F (X a, p a)`. No continuity of `X` itself is needed: a limit point of the
configurations `X b` has the limiting Gram matrix, by compactness. -/
theorem continuousOn_of_gram_param {α P β : Type*} [TopologicalSpace α] [TopologicalSpace P]
    [TopologicalSpace β] {K : Set (ι → V)} (hK : IsCompact K) {F : (ι → V) × P → β}
    (hF : ContinuousOn F (K ×ˢ univ))
    (hinv : ∀ X ∈ K, ∀ Y ∈ K, gram ℝ X = gram ℝ Y → ∀ p, F (X, p) = F (Y, p))
    {s : Set α} {X : α → ι → V} {p : α → P} (hXK : MapsTo X s K)
    (hX : ContinuousOn (fun a => gram ℝ (X a)) s) (hp : ContinuousOn p s) :
    ContinuousOn (fun a => F (X a, p a)) s := by
  intro a ha
  rw [ContinuousWithinAt, _root_.tendsto_nhds]
  intro W hWo hWa
  by_contra hne
  set f := 𝓝[s] a ⊓ 𝓟 {b | F (X b, p b) ∉ W} with hf_def
  have hf : f.NeBot := by
    rw [hf_def, ← frequently_iff_neBot]
    exact not_eventually.1 hne
  have hfs : f ≤ 𝓟 s := inf_le_left.trans inf_le_right
  have hmap : map X f ≤ 𝓟 K := by
    exact (map_mono hfs).trans (by rw [map_principal]; exact principal_mono.2 hXK.image_subset)
  obtain ⟨Z, hZK, hZ⟩ := hK.exists_clusterPt hmap
  -- the cluster point has the limiting Gram matrix
  have hg : ClusterPt (gram ℝ Z) (𝓝 (gram ℝ (X a))) :=
    hZ.map continuous_gram.continuousAt
      (tendsto_map'_iff.2 ((hX a ha).mono_left inf_le_left))
  have hgZ : gram ℝ Z = gram ℝ (X a) := eq_of_nhds_neBot hg
  have hFZ : F (Z, p a) = F (X a, p a) := hinv Z hZK (X a) (hXK ha) hgZ (p a)
  -- continuity of `F` at `(Z, p a)` within `K ×ˢ univ`
  have hW : F ⁻¹' W ∈ 𝓝[K ×ˢ univ] (Z, p a) :=
    hF (Z, p a) ⟨hZK, mem_univ _⟩ (hWo.mem_nhds (hFZ ▸ hWa))
  obtain ⟨U, hUo, hZU, hUK⟩ := mem_nhdsWithin.1 hW
  obtain ⟨U₁, hU₁, U₂, hU₂, hU⟩ := mem_nhds_prod_iff.1 (hUo.mem_nhds hZU)
  -- a point of `s` with `F (X b, p b) ∉ W`, `X b ∈ U₁` and `p b ∈ U₂`
  have hM : s ∩ {b | F (X b, p b) ∉ W} ∩ p ⁻¹' U₂ ∈ f :=
    inter_mem (inter_mem (le_principal_iff.1 hfs) (mem_inf_of_right (mem_principal_self _)))
      (mem_inf_of_left (hp a ha hU₂))
  obtain ⟨_, hb₁, b, hb, rfl⟩ := clusterPt_iff_nonempty.1 hZ hU₁ (image_mem_map hM)
  exact hb.1.2 (hUK ⟨hU ⟨hb₁, hb.2⟩, hXK hb.1.1, mem_univ _⟩)

omit [Fintype ι] in
/-- The unit configurations, `{X | ∀ i, ‖X i‖ = 1}`, form a compact set. -/
theorem isCompact_unitConfigs [FiniteDimensional ℝ V] :
    IsCompact {X : ι → V | ∀ i, ‖X i‖ = 1} := by
  have := isCompact_univ_pi (fun _ : ι => isCompact_sphere (0 : V) 1)
  convert this using 1
  ext X
  simp

omit [Fintype ι] in
/-- Unit end configurations give unit configurations along the segment. -/
theorem norm_eq_one_of_gram_eq_gramSeg {Y₀ Y₁ X : ι → V} (hY₀ : ∀ i, ‖Y₀ i‖ = 1)
    (hY₁ : ∀ i, ‖Y₁ i‖ = 1) {s : ℝ} (hX : gram ℝ X = gramSeg (gram ℝ Y₀) (gram ℝ Y₁) s)
    (i : ι) : ‖X i‖ = 1 := by
  have h := norm_sq_eq_gram X i
  rw [hX, gramSeg_apply, ← norm_sq_eq_gram, ← norm_sq_eq_gram, hY₀, hY₁] at h
  have h' : ‖X i‖ ^ 2 = 1 ^ 2 := by rw [h]; ring
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 h'

/-- **Continuity along the Gram path.** For `F` continuous on the unit configurations and
invariant under linear isometries, and `X` a path through the Gram segment between unit
configurations (as from `exists_gramPath`), `s ↦ F (X s)` is continuous on `[0, 1]`. -/
theorem continuousOn_comp_gramPath [FiniteDimensional ℝ V] {β : Type*} [TopologicalSpace β]
    {F : (ι → V) → β} (hF : ContinuousOn F {X | ∀ i, ‖X i‖ = 1})
    (hinv : ∀ (L : V ≃ₗᵢ[ℝ] V) (X : ι → V), F (fun i => L (X i)) = F X)
    {Y₀ Y₁ : ι → V} (hY₀ : ∀ i, ‖Y₀ i‖ = 1) (hY₁ : ∀ i, ‖Y₁ i‖ = 1) {X : ℝ → ι → V}
    (hX : ∀ s ∈ Icc (0 : ℝ) 1, gram ℝ (X s) = gramSeg (gram ℝ Y₀) (gram ℝ Y₁) s) :
    ContinuousOn (fun s => F (X s)) (Icc 0 1) := by
  have h := continuousOn_of_gram_param (P := Unit) (p := fun _ => ()) (F := fun z => F z.1)
    isCompact_unitConfigs (hF.comp continuousOn_fst fun z hz => hz.1)
    (fun X _ Y _ h _ => eq_of_gram_eq_of_invariant hinv h)
    (fun s hs => norm_eq_one_of_gram_eq_gramSeg hY₀ hY₁ (hX s hs))
    ((continuous_gramSeg _ _).continuousOn.congr hX) continuousOn_const
  exact h

/-! ### The interior of the path -/

/-- **Interior derivative form.** Let `X` be a path through the Gram segment between unit
configurations and `F` invariant under linear isometries. At `s₀ ∈ (0, 1)` there is an
analytic curve `X'` near `s₀`, through `X s₀`, of unit configurations realising the segment,
along which `s ↦ F (X s)` agrees with `s ↦ F (X' s)` near `s₀`. -/
theorem eventuallyEq_local_realisation [FiniteDimensional ℝ V] {β : Type*}
    {F : (ι → V) → β} (hinv : ∀ (L : V ≃ₗᵢ[ℝ] V) (X : ι → V), F (fun i => L (X i)) = F X)
    {Y₀ Y₁ : ι → V} (hY₀ : ∀ i, ‖Y₀ i‖ = 1) (hY₁ : ∀ i, ‖Y₁ i‖ = 1) {X : ℝ → ι → V}
    (hX : ∀ s ∈ Icc (0 : ℝ) 1, gram ℝ (X s) = gramSeg (gram ℝ Y₀) (gram ℝ Y₁) s)
    {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1) :
    ∃ δ > 0, ∃ X' : ℝ → ι → V, X' s₀ = X s₀ ∧ ContDiffOn ℝ ω X' (ball s₀ δ) ∧
      (∀ s ∈ ball s₀ δ, gram ℝ (X' s) = gramSeg (gram ℝ Y₀) (gram ℝ Y₁) s) ∧
      (∀ s ∈ ball s₀ δ, ∀ i, ‖X' s i‖ = 1) ∧
      (fun s => F (X s)) =ᶠ[𝓝 s₀] (fun s => F (X' s)) := by
  obtain ⟨δ, hδ, X', hX's, hX'c, hX'g⟩ :=
    exists_local_realisation_gramSeg Y₀ Y₁ hs₀ (X s₀) (hX s₀ (Ioo_subset_Icc_self hs₀))
  refine ⟨δ, hδ, X', hX's, hX'c, hX'g,
    fun s hs => norm_eq_one_of_gram_eq_gramSeg hY₀ hY₁ (hX'g s hs), ?_⟩
  filter_upwards [Ioo_mem_nhds hs₀.1 hs₀.2, ball_mem_nhds s₀ hδ] with s hs hsb
  exact eq_of_gram_eq_of_invariant hinv ((hX s (Ioo_subset_Icc_self hs)).trans (hX'g s hsb).symm)

theorem inner_lt_one_of_ne {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (h : x ≠ y) :
    ⟪x, y⟫ < 1 := by
  refine lt_of_le_of_ne ?_ fun h1 => h ?_
  · simpa [hx, hy] using real_inner_le_norm x y
  · have := (inner_eq_norm_mul_iff_real (x := x) (y := y)).1 (by rw [h1, hx, hy, mul_one])
    simpa [hx, hy] using this

theorem neg_one_lt_inner_of_ne_neg {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (h : x ≠ -y) :
    -1 < ⟪x, y⟫ := by
  have := inner_lt_one_of_ne hx (by rwa [norm_neg]) h
  rw [inner_neg_right] at this
  linarith

omit [Fintype ι] in
/-- Points distinct at both ends of the Gram segment stay distinct on `[0, 1]`. -/
theorem gramPath_ne {Y₀ Y₁ X : ι → V} (hY₀ : ∀ i, ‖Y₀ i‖ = 1) (hY₁ : ∀ i, ‖Y₁ i‖ = 1)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hX : gram ℝ X = gramSeg (gram ℝ Y₀) (gram ℝ Y₁) s)
    {i j : ι} (h₀ : Y₀ i ≠ Y₀ j) (h₁ : Y₁ i ≠ Y₁ j) : X i ≠ X j := by
  intro hij
  have e := congrFun (congrFun hX i) j
  rw [gram_apply, gramSeg_apply, gram_apply, gram_apply, hij, real_inner_self_eq_norm_sq,
    norm_eq_one_of_gram_eq_gramSeg hY₀ hY₁ hX j] at e
  have a₀ := inner_lt_one_of_ne (hY₀ i) (hY₀ j) h₀
  have a₁ := inner_lt_one_of_ne (hY₁ i) (hY₁ j) h₁
  rcases hs.1.eq_or_lt with h0 | h0
  · subst h0
    linarith
  · nlinarith [mul_pos h0 (sub_pos.2 a₁), mul_nonneg (sub_nonneg.2 hs.2) (sub_nonneg.2 a₀.le)]

omit [Fintype ι] in
/-- A pair antipodal at no more than one end of the Gram segment is not antipodal on
`(0, 1)`. -/
theorem gramPath_ne_neg {Y₀ Y₁ X : ι → V} (hY₀ : ∀ i, ‖Y₀ i‖ = 1) (hY₁ : ∀ i, ‖Y₁ i‖ = 1)
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hX : gram ℝ X = gramSeg (gram ℝ Y₀) (gram ℝ Y₁) s)
    {i j : ι} (h : Y₀ i ≠ -Y₀ j ∨ Y₁ i ≠ -Y₁ j) : X i ≠ -X j := by
  intro hij
  have e := congrFun (congrFun hX i) j
  rw [gram_apply, gramSeg_apply, gram_apply, gram_apply, hij, inner_neg_left,
    real_inner_self_eq_norm_sq, norm_eq_one_of_gram_eq_gramSeg hY₀ hY₁ hX j] at e
  have b₀ : -1 ≤ ⟪Y₀ i, Y₀ j⟫ := by
    have := neg_le_of_abs_le (abs_real_inner_le_norm (Y₀ i) (Y₀ j))
    simpa [hY₀] using this
  have b₁ : -1 ≤ ⟪Y₁ i, Y₁ j⟫ := by
    have := neg_le_of_abs_le (abs_real_inner_le_norm (Y₁ i) (Y₁ j))
    simpa [hY₁] using this
  rcases h with h | h
  · have := neg_one_lt_inner_of_ne_neg (hY₀ i) (hY₀ j) h
    nlinarith [mul_pos (sub_pos.2 hs.2) (show 0 < ⟪Y₀ i, Y₀ j⟫ + 1 by linarith),
      mul_nonneg hs.1.le (show 0 ≤ ⟪Y₁ i, Y₁ j⟫ + 1 by linarith)]
  · have := neg_one_lt_inner_of_ne_neg (hY₁ i) (hY₁ j) h
    nlinarith [mul_pos hs.1 (show 0 < ⟪Y₁ i, Y₁ j⟫ + 1 by linarith),
      mul_nonneg (sub_pos.2 hs.2).le (show 0 ≤ ⟪Y₀ i, Y₀ j⟫ + 1 by linarith)]

end Sausage.Csikos
