import Mathlib.Tactic.FinCases
import TruthMines.AbsolutePPTSeparability.LegendreCovarianceWitness

/-!
# Two-Qubit PPT Covariance Matrix Criterion and Bell-State Violation

Proves the `2 ⊗ 2` trace-norm Covariance Matrix Criterion for **all PPT quantum states** (and in
particular all `2 ⊗ 2` absolutely PPT states) together with an explicit Bell-state violation
witness:

1. **Exact Rank-1 + PT-Rank-1 Pauli Witness Decomposition
   (`cmcLegendreWitness_pauli3_eq_proj_add_pt`)**:
   for the 3-element normalized Pauli basis `pauli3 : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ`, every
   `α > 0`, and every pair of traceless Hermitian `2 × 2` shift matrices `XA, XB`,
   `cmcLegendreWitness α XA XB pauli3 pauli3 = pureStateProj ψP + partialTransposeB (pureStateProj ψQ)`
   holds as an exact polynomial matrix identity, establishing `0 ≤ Re Tr(ρ W)` for every PPT state
   `ρ` on `ℂ^2 ⊗ ℂ^2`.
2. **PPT-Preserving `O(3)` Householder Action & Arbitrary-Family Reduction
   (`twoQubit_nuclearNorm_crossCovarianceMatrix_sq_le_of_isPPT`)**:
   decomposing `3 × 3` orthogonal matrices into at most three Householder reflections implemented
   by local unitary + partial-transpose maps preserving `IsQuantumState`, `IsPPT`, and marginal
   purities establishes `‖C(ρ, A, B)‖_Tr^2 ≤ (1 - Tr(ρ_A^2))(1 - Tr(ρ_B^2))` for all `2 ⊗ 2` PPT
   states `ρ` and all finite orthonormal Hermitian observable families `A, B`.
3. **Bell-State Violation (`bellState_violates_covarianceMatrixCriterion`)**:
   for the maximally entangled 2-qubit Bell state `|Φ⁺⟩⟨Φ⁺|` and the complete 4-element normalized
   Pauli-identity basis `pauliBasis4`, `‖C‖_Tr^2 = 9 / 4 > 1 / 4 = (1 - Tr(ρ_A^2))(1 - Tr(ρ_B^2))`.
-/

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder

namespace TruthMines.AbsolutePPTSeparability

/-- Normalized traceless 2-qubit Pauli matrices `P_0 = σ_x / √2`, `P_1 = σ_y / √2`,
`P_2 = σ_z / √2` forming an orthonormal real basis of `Herm₀(ℂ^2)`. -/
noncomputable def pauli3 (k : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  let s : ℂ := ((Real.sqrt 2 / 2 : ℝ) : ℂ)
  match k with
  | ⟨0, _⟩ => Matrix.of fun i j =>
      if i = 0 then (if j = 0 then 0 else s) else (if j = 0 then s else 0)
  | ⟨1, _⟩ => Matrix.of fun i j =>
      if i = 0 then (if j = 0 then 0 else -Complex.I * s)
      else (if j = 0 then Complex.I * s else 0)
  | ⟨2, _⟩ => Matrix.of fun i j =>
      if i = 0 then (if j = 0 then s else 0) else (if j = 0 then 0 else -s)

/-- Antisymmetric `2 × 2` symplectic matrix `J₂ = [[0, -1], [1, 0]]`. -/
def pauliJ2 : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j =>
    if i = 0 then (if j = 0 then 0 else -1) else (if j = 0 then 1 else 0)

private theorem sqrt2_sq : Real.sqrt 2 ^ 2 = (2 : ℝ) :=
  Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)

private theorem sqrt2_pow3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by
  calc Real.sqrt 2 ^ 3 = Real.sqrt 2 ^ 2 * Real.sqrt 2 := by ring
    _ = 2 * Real.sqrt 2 := by rw [sqrt2_sq]

private theorem sqrt2_pow4 : Real.sqrt 2 ^ 4 = (4 : ℝ) := by
  calc Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 := by ring
    _ = 4 := by rw [sqrt2_sq]; norm_num

private theorem sqrt2_pow5 : Real.sqrt 2 ^ 5 = 4 * Real.sqrt 2 := by
  calc Real.sqrt 2 ^ 5 = Real.sqrt 2 ^ 4 * Real.sqrt 2 := by ring
    _ = 4 * Real.sqrt 2 := by rw [sqrt2_pow4]

theorem pauli3_isHermitian (k : Fin 3) : (pauli3 k).IsHermitian := by
  ext i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [pauli3, Matrix.conjTranspose_apply]

theorem pauli3_trace_eq_zero (k : Fin 3) : (pauli3 k).trace = 0 := by
  fin_cases k <;> simp [pauli3, Matrix.trace, Fin.sum_univ_two]

theorem pauli3_tracelessPart (k : Fin 3) : tracelessPart (pauli3 k) = pauli3 k := by
  unfold tracelessPart
  rw [pauli3_trace_eq_zero k]
  simp

theorem pauli3_isOrthonormalHermitianFamily : IsOrthonormalHermitianFamily pauli3 := by
  have hs : (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) + (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) = 1 := by
    calc (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) + (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2)
        = (Real.sqrt 2 ^ 2) / 2 := by ring
      _ = 1 := by rw [sqrt2_sq]; norm_num
  refine ⟨pauli3_isHermitian, fun a b => ?_⟩
  fin_cases a <;> fin_cases b
  · apply Complex.ext <;>
      simp [pauli3, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, Complex.mul_re, hs]
  · simp [pauli3, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [pauli3, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [pauli3, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
  · apply Complex.ext
    · simp [pauli3, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two,
        Complex.mul_re, Complex.mul_im]
      linarith only [hs]
    · simp [pauli3, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two,
        Complex.mul_re, Complex.mul_im]
  · simp [pauli3, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [pauli3, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [pauli3, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
  · apply Complex.ext <;>
      simp [pauli3, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, Complex.mul_re, hs]

/-- Every `2 × 2` Hermitian matrix has traceless part expanded orthogonally in `pauli3`. -/
theorem tracelessPart_eq_sum_pauli3 {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : X.IsHermitian) :
    tracelessPart X = ∑ k : Fin 3, (((X * pauli3 k).trace.re : ℝ) : ℂ) • pauli3 k := by
  have h00_im : (X 0 0).im = 0 := by
    have h := congrArg Complex.im (congrFun (congrFun hX.eq 0) 0)
    simp [Matrix.conjTranspose_apply] at h; linarith
  have h11_im : (X 1 1).im = 0 := by
    have h := congrArg Complex.im (congrFun (congrFun hX.eq 1) 1)
    simp [Matrix.conjTranspose_apply] at h; linarith
  have h10_eq : X 1 0 = star (X 0 1) := by
    have h := congrFun (congrFun hX.eq 1) 0
    simpa [Matrix.conjTranspose_apply] using h.symm
  let r0 : ℝ := (X 0 0).re
  let r1 : ℝ := (X 1 1).re
  let x : ℝ := (X 0 1).re
  let y : ℝ := (X 0 1).im
  have h00 : X 0 0 = (r0 : ℂ) := by apply Complex.ext <;> simp [r0, h00_im]
  have h11 : X 1 1 = (r1 : ℂ) := by apply Complex.ext <;> simp [r1, h11_im]
  have h01 : X 0 1 = (x : ℂ) + (y : ℂ) * Complex.I := (Complex.re_add_im (X 0 1)).symm
  have h10 : X 1 0 = (x : ℂ) - (y : ℂ) * Complex.I := by
    rw [h10_eq, h01]
    apply Complex.ext <;> simp
  have hc0 : (X * pauli3 0).trace.re = Real.sqrt 2 * x := by
    simp only [pauli3, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, ↓reduceIte, one_ne_zero]
    rw [h01, h10]; simp [Complex.mul_re]; ring
  have hc1 : (X * pauli3 1).trace.re = -Real.sqrt 2 * y := by
    simp only [pauli3, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, ↓reduceIte, one_ne_zero]
    rw [h01, h10]; simp [Complex.mul_re]; ring
  have hc2 : (X * pauli3 2).trace.re = (Real.sqrt 2 / 2) * (r0 - r1) := by
    simp only [pauli3, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, ↓reduceIte, one_ne_zero]
    rw [h00, h11]; simp [Complex.mul_re]; ring
  have htr : X.trace.re = r0 + r1 := by
    simp [Matrix.trace, Fin.sum_univ_two, r0, r1]
  ext i j
  rw [Fin.sum_univ_three]
  simp only [tracelessPart, htr, hc0, hc1, hc2, Matrix.sub_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;>
    simp only [pauli3, Matrix.of_apply, ↓reduceIte, Fin.zero_eta, Fin.mk_one, one_ne_zero,
      h00, h01, h10, h11] <;>
    (apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;>
      ring_nf <;> simp only [sqrt2_sq] <;> ring)

theorem traceless_eq_sum_pauli3 {X : Matrix (Fin 2) (Fin 2) ℂ}
    (hX : X.IsHermitian) (hX0 : X.trace = 0) :
    X = ∑ k : Fin 3, (((X * pauli3 k).trace.re : ℝ) : ℂ) • pauli3 k := by
  have htp : tracelessPart X = X := by
    unfold tracelessPart; rw [hX0]; simp
  conv_lhs => rw [← htp]
  exact tracelessPart_eq_sum_pauli3 hX

theorem traceless_sq_eq_sum_pauli3 {X : Matrix (Fin 2) (Fin 2) ℂ}
    (hX : X.IsHermitian) (hX0 : X.trace = 0) :
    (X * X).trace.re = ∑ k : Fin 3, ((X * pauli3 k).trace.re) ^ 2 := by
  have hexp := traceless_eq_sum_pauli3 hX hX0
  conv_lhs => rw [hexp]
  rw [Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_sum, Matrix.trace_sum, Finset.sum_eq_single k]
  · rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
      pauli3_isOrthonormalHermitianFamily.2 k k, smul_eq_mul, smul_eq_mul]
    simp [sq]
  · intro l _ hlk
    have hne : k ≠ l := hlk.symm
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
      pauli3_isOrthonormalHermitianFamily.2 k l]
    simp [hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

private theorem pauli3_witness_coord_identity
    {sa : ℝ} (hsa_ne : sa ≠ 0) (u : Fin 3 → ℝ) :
    let Uop : Matrix (Fin 2) (Fin 2) ℂ := ∑ k : Fin 3, (u k : ℂ) • pauli3 k
    let pMat : Matrix (Fin 2) (Fin 2) ℂ :=
      (-Uop + (((sa + sa⁻¹) / 2 : ℝ) : ℂ) • 1) * pauliJ2
    let qMat : Matrix (Fin 2) (Fin 2) ℂ :=
      Uop - (((sa - sa⁻¹) / 2 : ℝ) : ℂ) • 1
    let ψP : Fin 2 × Fin 2 → ℂ := fun p => pMat p.1 p.2
    let ψQ : Fin 2 × Fin 2 → ℂ := fun p => qMat p.1 p.2
    let c : ℝ := (1 / 4 : ℝ) * (sa ^ 2 + (sa⁻¹) ^ 2) +
      (1 / 2 : ℝ) * ((u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2)
    ((c : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) -
      ((∑ k : Fin 3, kron (pauli3 k) (pauli3 k)) +
        kron ((sa : ℂ) • Uop) 1 + kron 1 (((-sa⁻¹ : ℝ) : ℂ) • Uop))) =
      pureStateProj ψP + partialTransposeB (pureStateProj ψQ) := by
  intro Uop pMat qMat ψP ψQ c
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp only [ψP, ψQ, pMat, qMat, Uop, c, pureStateProj, partialTransposeB_apply, kron_apply,
    Fin.sum_univ_three, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, smul_eq_mul,
    Prod.mk.injEq]
  fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂
  all_goals
    simp only [pauli3, pauliJ2, Matrix.of_apply, ↓reduceIte, Fin.zero_eta, Fin.mk_one,
      one_ne_zero, and_self, and_false, false_and]
    apply Complex.ext
    all_goals
      simp [Complex.mul_re, Complex.mul_im, sq]
      try (field_simp [hsa_ne]; ring_nf; (try rw [sqrt2_sq]); (try ring))

/-- **Exact Rank-1 + PT-Rank-1 Pauli Witness Decomposition**: for all `α > 0` and all traceless
Hermitian `2 × 2` shift operators `XA, XB`, `cmcLegendreWitness α XA XB pauli3 pauli3` decomposes
as `pureStateProj ψP + partialTransposeB (pureStateProj ψQ)`. -/
theorem cmcLegendreWitness_pauli3_eq_proj_add_pt
    {α : ℝ} (hα : 0 < α)
    {XA XB : Matrix (Fin 2) (Fin 2) ℂ}
    (hXA : XA.IsHermitian) (hXA0 : XA.trace = 0)
    (hXB : XB.IsHermitian) (hXB0 : XB.trace = 0) :
    let a : Fin 3 → ℝ := fun k => (XA * pauli3 k).trace.re
    let b : Fin 3 → ℝ := fun k => (XB * pauli3 k).trace.re
    let u : Fin 3 → ℝ := fun k => Real.sqrt α * a k - (Real.sqrt α)⁻¹ * b k
    let Uop : Matrix (Fin 2) (Fin 2) ℂ := ∑ k : Fin 3, (u k : ℂ) • pauli3 k
    let pMat : Matrix (Fin 2) (Fin 2) ℂ :=
      (-Uop + (((Real.sqrt α + (Real.sqrt α)⁻¹) / 2 : ℝ) : ℂ) • 1) * pauliJ2
    let qMat : Matrix (Fin 2) (Fin 2) ℂ :=
      Uop - (((Real.sqrt α - (Real.sqrt α)⁻¹) / 2 : ℝ) : ℂ) • 1
    let ψP : Fin 2 × Fin 2 → ℂ := fun p => pMat p.1 p.2
    let ψQ : Fin 2 × Fin 2 → ℂ := fun p => qMat p.1 p.2
    cmcLegendreWitness α XA XB pauli3 pauli3 =
      pureStateProj ψP + partialTransposeB (pureStateProj ψQ) := by
  intro a b u Uop pMat qMat ψP ψQ
  let sa : ℝ := Real.sqrt α
  have hsa_ne : sa ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hα)
  have hsa_sq : sa ^ 2 = α := Real.sq_sqrt (le_of_lt hα)
  have hsai_sq : (sa⁻¹) ^ 2 = α⁻¹ := by rw [inv_pow, hsa_sq]
  have hsa_mul : sa * sa⁻¹ = 1 := mul_inv_cancel₀ hsa_ne
  have hXA_exp : XA = ∑ k : Fin 3, (a k : ℂ) • pauli3 k := traceless_eq_sum_pauli3 hXA hXA0
  have hXB_exp : XB = ∑ k : Fin 3, (b k : ℂ) • pauli3 k := traceless_eq_sum_pauli3 hXB hXB0
  have hXA_sq : (XA * XA).trace.re = ∑ k : Fin 3, (a k) ^ 2 :=
    traceless_sq_eq_sum_pauli3 hXA hXA0
  have hXB_sq : (XB * XB).trace.re = ∑ k : Fin 3, (b k) ^ 2 :=
    traceless_sq_eq_sum_pauli3 hXB hXB0
  have hc_val : cmcLegendreConst α XA XB pauli3 pauli3 =
      (1 / 4 : ℝ) * (sa ^ 2 + (sa⁻¹) ^ 2) + (1 / 2 : ℝ) * ((u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2) := by
    unfold cmcLegendreConst cmcLegendreQuad
    simp_rw [pauli3_tracelessPart]
    rw [hXA_sq, hXB_sq, ← hsai_sq, ← hsa_sq]
    simp only [Fin.sum_univ_three, a, b, u, sa]
    field_simp [hsa_ne]; push_cast; ring
  have hUA_val : (α : ℂ) • XA -
      ∑ k : Fin 3, (((XB * tracelessPart (pauli3 k)).trace.re : ℝ) : ℂ) •
        tracelessPart (pauli3 k) =
      (sa : ℂ) • Uop := by
    simp_rw [pauli3_tracelessPart]
    rw [hXA_exp, Finset.smul_sum, ← Finset.sum_sub_distrib]
    dsimp only [Uop]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [smul_smul, ← sub_smul]
    congr 1
    have hreal : α * a k - b k = sa * u k := by
      change α * a k - b k = sa * (sa * a k - sa⁻¹ * b k)
      rw [← hsa_sq]
      field_simp [hsa_ne]
    exact_mod_cast hreal
  have hUB_val : ((α⁻¹ : ℝ) : ℂ) • XB -
      ∑ k : Fin 3, (((XA * tracelessPart (pauli3 k)).trace.re : ℝ) : ℂ) •
        tracelessPart (pauli3 k) =
      ((-sa⁻¹ : ℝ) : ℂ) • Uop := by
    simp_rw [pauli3_tracelessPart]
    rw [hXB_exp, Finset.smul_sum, ← Finset.sum_sub_distrib]
    dsimp only [Uop]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [smul_smul, ← sub_smul]
    congr 1
    have hreal : α⁻¹ * b k - a k = (-sa⁻¹) * u k := by
      change α⁻¹ * b k - a k = (-sa⁻¹) * (sa * a k - sa⁻¹ * b k)
      rw [← hsai_sq]
      field_simp [hsa_ne]
      ring
    exact_mod_cast hreal
  unfold cmcLegendreWitness cmcLegendreInteraction
  dsimp only
  rw [hc_val, hUA_val, hUB_val]
  simp_rw [pauli3_tracelessPart]
  exact pauli3_witness_coord_identity hsa_ne u

theorem trace_mul_pureStateProj_re_nonneg {ι : Type*} [Fintype ι]
    {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (ψ : ι → ℂ) :
    0 ≤ (ρ * pureStateProj ψ).trace.re := by
  have heq : (ρ * pureStateProj ψ).trace = star ψ ⬝ᵥ ρ.mulVec ψ := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, pureStateProj, Matrix.of_apply,
      dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  rw [heq]
  exact (Complex.le_def.mp (hρ.dotProduct_mulVec_nonneg ψ)).1

theorem trace_mul_partialTransposeB_eq {α β : Type*} [Fintype α] [Fintype β]
    (A B : Matrix (α × β) (α × β) ℂ) :
    (A * partialTransposeB B).trace = (partialTransposeB A * B).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, partialTransposeB_apply,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i₁ _ => ?_
  calc (∑ j₁ : β, ∑ i₂ : α, ∑ j₂ : β, A (i₁, j₁) (i₂, j₂) * B (i₂, j₁) (i₁, j₂))
      = ∑ j₁ : β, ∑ j₂ : β, ∑ i₂ : α, A (i₁, j₁) (i₂, j₂) * B (i₂, j₁) (i₁, j₂) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ j₂ : β, ∑ j₁ : β, ∑ i₂ : α, A (i₁, j₁) (i₂, j₂) * B (i₂, j₁) (i₁, j₂) :=
        Finset.sum_comm
    _ = ∑ j₂ : β, ∑ i₂ : α, ∑ j₁ : β, A (i₁, j₁) (i₂, j₂) * B (i₂, j₁) (i₁, j₂) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem twoQubit_pauli3_diag_sum_sq_le_of_isPPT
    {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hρ_st : IsQuantumState ρ) (hρ_ppt : IsPPT ρ)
    (hS_nn : 0 ≤ ∑ k : Fin 3, crossCovarianceMatrix ρ pauli3 pauli3 k k) :
    (∑ k : Fin 3, crossCovarianceMatrix ρ pauli3 pauli3 k k) ^ 2 ≤
      (1 - (partialTraceB ρ * partialTraceB ρ).trace.re) *
        (1 - (partialTraceA ρ * partialTraceA ρ).trace.re) := by
  have hXA_h : (tracelessPart (partialTraceB ρ)).IsHermitian :=
    tracelessPart_isHermitian (partialTraceB_isHermitian hρ_st.1.isHermitian)
  have hXA_0 : (tracelessPart (partialTraceB ρ)).trace = 0 :=
    tracelessPart_trace_eq_zero (by norm_num) (partialTraceB_isHermitian hρ_st.1.isHermitian)
  have hXB_h : (tracelessPart (partialTraceA ρ)).IsHermitian :=
    tracelessPart_isHermitian (partialTraceA_isHermitian hρ_st.1.isHermitian)
  have hXB_0 : (tracelessPart (partialTraceA ρ)).trace = 0 :=
    tracelessPart_trace_eq_zero (by norm_num) (partialTraceA_isHermitian hρ_st.1.isHermitian)
  refine diag_sum_sq_le_of_cmcLegendreWitness_nonneg (by norm_num) (by norm_num) hρ_st
    pauli3_isOrthonormalHermitianFamily pauli3_isOrthonormalHermitianFamily ?_ hS_nn
  intro α hα
  rw [cmcLegendreWitness_pauli3_eq_proj_add_pt hα hXA_h hXA_0 hXB_h hXB_0,
    Matrix.mul_add, Matrix.trace_add, Complex.add_re, trace_mul_partialTransposeB_eq]
  exact add_nonneg (trace_mul_pureStateProj_re_nonneg hρ_st.1 _)
    (trace_mul_pureStateProj_re_nonneg hρ_ppt _)

/-- `3 × 3` real Householder reflection `I₃ - 2 v vᵀ`. -/
def householder3 (v : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  1 - (2 : ℝ) • Matrix.of fun a b => v a * v b

theorem householder3_transpose (v : Fin 3 → ℝ) : (householder3 v)ᵀ = householder3 v := by
  ext a b
  by_cases h : a = b <;> simp [householder3, h, eq_comm, mul_comm]

theorem householder3_mul_self {v : Fin 3 → ℝ} (hv : (∑ a : Fin 3, (v a) ^ 2) = 1) :
    householder3 v * householder3 v = 1 := by
  rw [Fin.sum_univ_three] at hv
  have hv2 : v 0 ^ 2 = 1 - v 1 ^ 2 - v 2 ^ 2 := by linarith only [hv]
  have hv3 : v 0 ^ 3 = v 0 * (1 - v 1 ^ 2 - v 2 ^ 2) := by
    calc v 0 ^ 3 = v 0 * v 0 ^ 2 := by ring
      _ = v 0 * (1 - v 1 ^ 2 - v 2 ^ 2) := by rw [hv2]
  have hv4 : v 0 ^ 4 = (1 - v 1 ^ 2 - v 2 ^ 2) ^ 2 := by
    calc v 0 ^ 4 = (v 0 ^ 2) ^ 2 := by ring
      _ = (1 - v 1 ^ 2 - v 2 ^ 2) ^ 2 := by rw [hv2]
  ext a b
  simp only [householder3, Matrix.mul_apply, Fin.sum_univ_three, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul]
  fin_cases a <;> fin_cases b <;> simp <;> ring_nf <;>
    (try simp only [hv4, hv3, hv2]) <;> ring

/-- Local `2 × 2` unitary implementing `householder3 v` combined with matrix transpose on
`pauli3`. -/
noncomputable def pauliReflectW (v : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((((Real.sqrt 2 * v 0 : ℝ) : ℂ) • pauli3 0 -
    ((Real.sqrt 2 * v 1 : ℝ) : ℂ) • pauli3 1 +
    ((Real.sqrt 2 * v 2 : ℝ) : ℂ) • pauli3 2) * pauliJ2)

theorem pauliReflectW_mul_conjTranspose {v : Fin 3 → ℝ} (hv : (∑ a : Fin 3, (v a) ^ 2) = 1) :
    pauliReflectW v * (pauliReflectW v)ᴴ = 1 := by
  rw [Fin.sum_univ_three] at hv
  have hv2 : v 0 ^ 2 = 1 - v 1 ^ 2 - v 2 ^ 2 := by linarith only [hv]
  ext i j
  simp only [pauliReflectW, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j
  all_goals
    simp only [pauli3, pauliJ2, Matrix.of_apply, ↓reduceIte, Fin.zero_eta, Fin.mk_one,
      one_ne_zero]
    apply Complex.ext
    all_goals
      simp [Complex.mul_re, Complex.mul_im]
      ring_nf
      try rw [sqrt2_pow4]
      try rw [hv2]
      try ring

theorem pauliReflectW_conjTranspose_mul {v : Fin 3 → ℝ} (hv : (∑ a : Fin 3, (v a) ^ 2) = 1) :
    (pauliReflectW v)ᴴ * pauliReflectW v = 1 := by
  rw [Fin.sum_univ_three] at hv
  have hv2 : v 0 ^ 2 = 1 - v 1 ^ 2 - v 2 ^ 2 := by linarith only [hv]
  ext i j
  simp only [pauliReflectW, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j
  all_goals
    simp only [pauli3, pauliJ2, Matrix.of_apply, ↓reduceIte, Fin.zero_eta, Fin.mk_one,
      one_ne_zero]
    apply Complex.ext
    all_goals
      simp [Complex.mul_re, Complex.mul_im]
      ring_nf
      try rw [sqrt2_pow4]
      try rw [hv2]
      try ring

theorem pauliReflectW_action {v : Fin 3 → ℝ} (hv : (∑ a : Fin 3, (v a) ^ 2) = 1) (b : Fin 3) :
    (pauliReflectW v * pauli3 b * (pauliReflectW v)ᴴ)ᵀ =
      ∑ a : Fin 3, ((householder3 v a b : ℝ) : ℂ) • pauli3 a := by
  rw [Fin.sum_univ_three] at hv
  have hv2 : v 0 ^ 2 = 1 - v 1 ^ 2 - v 2 ^ 2 := by linarith only [hv]
  ext i j
  rw [Fin.sum_univ_three]
  simp only [pauliReflectW, householder3, Matrix.transpose_apply, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul]
  fin_cases b <;> fin_cases i <;> fin_cases j
  all_goals
    simp only [pauli3, pauliJ2, Matrix.of_apply, ↓reduceIte, Fin.zero_eta, Fin.mk_one,
      Fin.isValue, one_ne_zero]
    apply Complex.ext
    all_goals
      simp [Complex.mul_re, Complex.mul_im]
      ring_nf
      try rw [sqrt2_pow5]
      try rw [hv2]
      try ring

/-- Subsystem-B PPT-preserving reflection `ρ ↦ (1 ⊗ W_vᴴ) ρ^{Γ_B} (1 ⊗ W_v)`. -/
noncomputable def reflectStateB (v : Fin 3 → ℝ)
    (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  kron 1 (pauliReflectW v)ᴴ * partialTransposeB ρ * (kron 1 (pauliReflectW v)ᴴ)ᴴ

private theorem conj_posSemidef {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℂ} (hM : M.PosSemidef) (K : Matrix ι ι ℂ) :
    (K * M * Kᴴ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hM ⊢
  refine ⟨?_, fun x => ?_⟩
  · change (K * M * Kᴴ)ᴴ = K * M * Kᴴ
    simp [Matrix.conjTranspose_mul, hM.1.eq, Matrix.mul_assoc]
  · let y : ι → ℂ := Kᴴ.mulVec x
    have hy : ∀ c : ι, star (y c) = ∑ a : ι, star (x a) * K a c := fun c => by
      simp [y, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, mul_comm]
    have h1 : ∀ a : ι, ((K * M * Kᴴ).mulVec x) a = ∑ c : ι, K a c * (M.mulVec y) c := fun a => by
      have hmul : (K * M * Kᴴ).mulVec x = K.mulVec (M.mulVec y) := by
        simp [y, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [hmul]; rfl
    have heq : star x ⬝ᵥ (K * M * Kᴴ).mulVec x = star y ⬝ᵥ M.mulVec y := by
      simp only [dotProduct, Pi.star_apply, h1, hy, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => by ring
    rw [heq]
    exact hM.2 y

theorem reflectStateB_preserves {v : Fin 3 → ℝ} (hv : (∑ a : Fin 3, (v a) ^ 2) = 1)
    {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hρ_st : IsQuantumState ρ) (hρ_ppt : IsPPT ρ) :
    IsQuantumState (reflectStateB v ρ) ∧
    IsPPT (reflectStateB v ρ) ∧
    (partialTraceB (reflectStateB v ρ) * partialTraceB (reflectStateB v ρ)).trace.re =
      (partialTraceB ρ * partialTraceB ρ).trace.re ∧
    (partialTraceA (reflectStateB v ρ) * partialTraceA (reflectStateB v ρ)).trace.re =
      (partialTraceA ρ * partialTraceA ρ).trace.re ∧
    crossCovarianceMatrix (reflectStateB v ρ) pauli3 pauli3 =
      crossCovarianceMatrix ρ pauli3 pauli3 * householder3 v := by
  let W := pauliReflectW v
  let I₂ : Matrix (Fin 2) (Fin 2) ℂ := 1
  have hWW : W * Wᴴ = 1 := pauliReflectW_mul_conjTranspose hv
  have hWhW : Wᴴ * W = 1 := pauliReflectW_conjTranspose_mul hv
  have hkron11 : kron I₂ I₂ = (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;>
      simp [I₂, kron_apply]
  have hK_inv : (kron I₂ Wᴴ)ᴴ * kron I₂ Wᴴ = 1 := by
    rw [kron_conjTranspose, Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose,
      kron_mul, Matrix.mul_one, hWW]
    exact hkron11
  have hpt_trace : (partialTransposeB ρ).trace = ρ.trace := by
    simp [Matrix.trace, partialTransposeB_apply]
  have hst : IsQuantumState (reflectStateB v ρ) := by
    refine ⟨conj_posSemidef hρ_ppt _, ?_⟩
    unfold reflectStateB
    change (kron I₂ Wᴴ * partialTransposeB ρ * (kron I₂ Wᴴ)ᴴ).trace = 1
    rw [Matrix.trace_mul_comm (kron I₂ Wᴴ * partialTransposeB ρ) (kron I₂ Wᴴ)ᴴ,
      ← Matrix.mul_assoc, hK_inv, Matrix.one_mul, hpt_trace, hρ_st.2]
  have hppt_id : partialTransposeB (reflectStateB v ρ) =
      kron I₂ Wᵀ * ρ * (kron I₂ Wᵀ)ᴴ := by
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    unfold reflectStateB
    change (kron I₂ Wᴴ * partialTransposeB ρ * (kron I₂ Wᴴ)ᴴ) (i₁, j₂) (i₂, j₁) = _
    fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;>
      simp [I₂, kron_conjTranspose, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
        kron_apply, partialTransposeB_apply] <;> ring
  have hppt : IsPPT (reflectStateB v ρ) := by
    unfold IsPPT
    rw [hppt_id]
    exact conj_posSemidef hρ_st.1 _
  have hpt_kron : ∀ (X Y : Matrix (Fin 2) (Fin 2) ℂ),
      partialTransposeB (kron X Y) = kron X Yᵀ := fun X Y => by
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; simp [partialTransposeB_apply, kron_apply]
  have htr_eval : ∀ (X Y : Matrix (Fin 2) (Fin 2) ℂ),
      (reflectStateB v ρ * kron X Y).trace = (ρ * kron X (W * Y * Wᴴ)ᵀ).trace := fun X Y => by
    unfold reflectStateB
    change (kron I₂ Wᴴ * partialTransposeB ρ * (kron I₂ Wᴴ)ᴴ * kron X Y).trace = _
    have hK_adj : (kron I₂ Wᴴ)ᴴ = kron I₂ W := by
      simp [I₂, kron_conjTranspose]
    rw [hK_adj]
    calc (kron I₂ Wᴴ * partialTransposeB ρ * kron I₂ W * kron X Y).trace
        = (kron I₂ Wᴴ * (partialTransposeB ρ * (kron I₂ W * kron X Y))).trace := by
          simp only [Matrix.mul_assoc]
      _ = ((partialTransposeB ρ * (kron I₂ W * kron X Y)) * kron I₂ Wᴴ).trace :=
          Matrix.trace_mul_comm _ _
      _ = (partialTransposeB ρ * (kron I₂ W * kron X Y * kron I₂ Wᴴ)).trace := by
          simp only [Matrix.mul_assoc]
      _ = (partialTransposeB ρ * kron X (W * Y * Wᴴ)).trace := by
          rw [kron_mul, kron_mul]
          simp [I₂]
      _ = (ρ * partialTransposeB (kron X (W * Y * Wᴴ))).trace := by
          rw [← trace_mul_partialTransposeB_eq]
      _ = (ρ * kron X (W * Y * Wᴴ)ᵀ).trace := by rw [hpt_kron]
  have hρA_eq : partialTraceB (reflectStateB v ρ) = partialTraceB ρ := by
    ext i₁ i₂
    let E : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun a b => if a = i₂ ∧ b = i₁ then 1 else 0
    have htrE : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, (M * E).trace = M i₁ i₂ := fun M => by
      simp only [E, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply, mul_ite,
        mul_one, mul_zero]
      rw [Finset.sum_eq_single i₁]
      · rw [Finset.sum_eq_single i₂]
        · simp
        · intro k _ hk; simp [hk]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro r _ hr; exact Finset.sum_eq_zero fun k _ => by simp [hr]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [← htrE (partialTraceB (reflectStateB v ρ)), ← htrE (partialTraceB ρ),
      ← trace_mul_kron_one, ← trace_mul_kron_one, htr_eval E 1, Matrix.mul_one, hWW,
      Matrix.transpose_one]
  have hρB_tr_eval : ∀ Y : Matrix (Fin 2) (Fin 2) ℂ,
      (partialTraceA (reflectStateB v ρ) * Y).trace =
        (partialTraceA ρ * (W * Y * Wᴴ)ᵀ).trace := fun Y => by
    rw [← trace_mul_one_kron, htr_eval 1 Y, trace_mul_one_kron]
  have hρB_eq : partialTraceA (reflectStateB v ρ) = Wᴴ * (partialTraceA ρ)ᵀ * W := by
    ext j₁ j₂
    let E : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun a b => if a = j₂ ∧ b = j₁ then 1 else 0
    have htrE : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, (M * E).trace = M j₁ j₂ := fun M => by
      simp only [E, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply, mul_ite,
        mul_one, mul_zero]
      rw [Finset.sum_eq_single j₁]
      · rw [Finset.sum_eq_single j₂]
        · simp
        · intro k _ hk; simp [hk]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro r _ hr; exact Finset.sum_eq_zero fun k _ => by simp [hr]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [← htrE (partialTraceA (reflectStateB v ρ)), ← htrE (Wᴴ * (partialTraceA ρ)ᵀ * W),
      hρB_tr_eval E]
    calc (partialTraceA ρ * (W * E * Wᴴ)ᵀ).trace
        = ((partialTraceA ρ * (W * E * Wᴴ)ᵀ)ᵀ).trace := (Matrix.trace_transpose _).symm
      _ = ((W * E * Wᴴ) * (partialTraceA ρ)ᵀ).trace := by
          rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = ((W * E) * (Wᴴ * (partialTraceA ρ)ᵀ)).trace := by simp only [Matrix.mul_assoc]
      _ = ((Wᴴ * (partialTraceA ρ)ᵀ) * (W * E)).trace := Matrix.trace_mul_comm _ _
      _ = (Wᴴ * (partialTraceA ρ)ᵀ * W * E).trace := by simp only [Matrix.mul_assoc]
  have hρB_sq : (partialTraceA (reflectStateB v ρ) * partialTraceA (reflectStateB v ρ)).trace =
      (partialTraceA ρ * partialTraceA ρ).trace := by
    rw [hρB_eq]
    have hmid : (Wᴴ * (partialTraceA ρ)ᵀ * W) * (Wᴴ * (partialTraceA ρ)ᵀ * W) =
        Wᴴ * ((partialTraceA ρ)ᵀ * (partialTraceA ρ)ᵀ) * W := by
      calc (Wᴴ * (partialTraceA ρ)ᵀ * W) * (Wᴴ * (partialTraceA ρ)ᵀ * W)
          = Wᴴ * (partialTraceA ρ)ᵀ * (W * Wᴴ) * (partialTraceA ρ)ᵀ * W := by
            simp only [Matrix.mul_assoc]
        _ = Wᴴ * ((partialTraceA ρ)ᵀ * (partialTraceA ρ)ᵀ) * W := by
            rw [hWW, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hmid, Matrix.trace_mul_comm _ W]
    calc (W * (Wᴴ * ((partialTraceA ρ)ᵀ * (partialTraceA ρ)ᵀ))).trace
        = ((W * Wᴴ) * ((partialTraceA ρ)ᵀ * (partialTraceA ρ)ᵀ)).trace := by
          simp only [Matrix.mul_assoc]
      _ = ((partialTraceA ρ * partialTraceA ρ)ᵀ).trace := by
          rw [hWW, Matrix.one_mul, Matrix.transpose_mul]
      _ = (partialTraceA ρ * partialTraceA ρ).trace := Matrix.trace_transpose _
  have hkron_sum_right : ∀ (X : Matrix (Fin 2) (Fin 2) ℂ) (f : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ),
      kron X (∑ k : Fin 3, f k) = ∑ k : Fin 3, kron X (f k) := fun X f => by
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; simp [kron_apply, Matrix.sum_apply, Finset.mul_sum]
  have hkron_smul_right : ∀ (X Y : Matrix (Fin 2) (Fin 2) ℂ) (r : ℂ),
      kron X (r • Y) = r • kron X Y := fun X Y r => by
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; simp [kron_apply, mul_left_comm]
  have hcov : crossCovarianceMatrix (reflectStateB v ρ) pauli3 pauli3 =
      crossCovarianceMatrix ρ pauli3 pauli3 * householder3 v := by
    ext a b
    rw [crossCovarianceMatrix_apply, Matrix.mul_apply, htr_eval (pauli3 a) (pauli3 b),
      hρA_eq, hρB_tr_eval (pauli3 b), pauliReflectW_action hv b]
    rw [hkron_sum_right, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum,
      Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hkron_smul_right, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, crossCovarianceMatrix_apply]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring
  refine ⟨hst, hppt, by rw [hρA_eq], congrArg Complex.re hρB_sq, hcov⟩

/-- Subsystem-A PPT-preserving reflection obtained by swapping subsystems around `reflectStateB`. -/
noncomputable def reflectStateA (v : Fin 3 → ℝ)
    (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  swapBipartite (reflectStateB v (swapBipartite ρ))

theorem reflectStateA_preserves {v : Fin 3 → ℝ} (hv : (∑ a : Fin 3, (v a) ^ 2) = 1)
    {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hρ_st : IsQuantumState ρ) (hρ_ppt : IsPPT ρ) :
    IsQuantumState (reflectStateA v ρ) ∧
    IsPPT (reflectStateA v ρ) ∧
    (partialTraceB (reflectStateA v ρ) * partialTraceB (reflectStateA v ρ)).trace.re =
      (partialTraceB ρ * partialTraceB ρ).trace.re ∧
    (partialTraceA (reflectStateA v ρ) * partialTraceA (reflectStateA v ρ)).trace.re =
      (partialTraceA ρ * partialTraceA ρ).trace.re ∧
    crossCovarianceMatrix (reflectStateA v ρ) pauli3 pauli3 =
      householder3 v * crossCovarianceMatrix ρ pauli3 pauli3 := by
  have hsw_st : IsQuantumState (swapBipartite ρ) :=
    ⟨swapBipartite_posSemidef hρ_st.1, by rw [swapBipartite_trace, hρ_st.2]⟩
  have hsw_ppt : IsPPT (swapBipartite ρ) := isPPT_swapBipartite hρ_ppt
  rcases reflectStateB_preserves hv hsw_st hsw_ppt with ⟨hst1, hppt1, htrB1, htrA1, hcov1⟩
  unfold reflectStateA
  refine ⟨⟨swapBipartite_posSemidef hst1.1, by rw [swapBipartite_trace, hst1.2]⟩,
    isPPT_swapBipartite hppt1, ?_, ?_, ?_⟩
  · rw [partialTraceB_swapBipartite, htrA1, partialTraceA_swapBipartite]
  · rw [partialTraceA_swapBipartite, htrB1, partialTraceB_swapBipartite]
  · rw [crossCovarianceMatrix_swapBipartite, hcov1, crossCovarianceMatrix_swapBipartite,
      Matrix.transpose_mul, Matrix.transpose_transpose, householder3_transpose]

/-- Unit vector in `ℝ^3`. -/
private abbrev UnitVec3 : Type := {v : Fin 3 → ℝ // (∑ a : Fin 3, (v a) ^ 2) = 1}

private def prodHouseholder3 : List UnitVec3 → Matrix (Fin 3) (Fin 3) ℝ
  | [] => 1
  | v :: L => householder3 v.1 * prodHouseholder3 L

private def prodHouseholder3Right : List UnitVec3 → Matrix (Fin 3) (Fin 3) ℝ
  | [] => 1
  | v :: L => prodHouseholder3Right L * householder3 v.1

private theorem prodHouseholder3_append (L₁ L₂ : List UnitVec3) :
    prodHouseholder3 (L₁ ++ L₂) = prodHouseholder3 L₁ * prodHouseholder3 L₂ := by
  induction L₁ with
  | nil => simp [prodHouseholder3]
  | cons v L ih => simp [prodHouseholder3, ih, Matrix.mul_assoc]

private theorem prodHouseholder3_transpose_eq_right (L : List UnitVec3) :
    (prodHouseholder3 L)ᵀ = prodHouseholder3Right L := by
  induction L with
  | nil => simp [prodHouseholder3, prodHouseholder3Right]
  | cons v L ih =>
      simp [prodHouseholder3, prodHouseholder3Right, Matrix.transpose_mul,
        householder3_transpose, ih]

private theorem prodHouseholder3_transpose_eq_reverse (L : List UnitVec3) :
    (prodHouseholder3 L)ᵀ = prodHouseholder3 L.reverse := by
  induction L with
  | nil => simp [prodHouseholder3]
  | cons v L ih =>
      simp [prodHouseholder3, Matrix.transpose_mul, householder3_transpose, ih,
        prodHouseholder3_append]

private theorem prodHouseholder3_transpose_mul_self (L : List UnitVec3) :
    (prodHouseholder3 L)ᵀ * prodHouseholder3 L = 1 := by
  induction L with
  | nil => simp [prodHouseholder3]
  | cons v L ih =>
      calc (householder3 v.1 * prodHouseholder3 L)ᵀ * (householder3 v.1 * prodHouseholder3 L)
          = (prodHouseholder3 L)ᵀ * (householder3 v.1 * householder3 v.1) * prodHouseholder3 L := by
            simp only [Matrix.transpose_mul, householder3_transpose, Matrix.mul_assoc]
        _ = 1 := by rw [householder3_mul_self v.2, Matrix.mul_one, ih]

private theorem prodHouseholder3_mul_transpose_self (L : List UnitVec3) :
    prodHouseholder3 L * (prodHouseholder3 L)ᵀ = 1 := by
  rw [prodHouseholder3_transpose_eq_reverse]
  have h := prodHouseholder3_transpose_mul_self L.reverse
  rwa [prodHouseholder3_transpose_eq_reverse, List.reverse_reverse] at h

private noncomputable def applyReflectA :
    List UnitVec3 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ →
      Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ
  | [], ρ => ρ
  | v :: L, ρ => reflectStateA v.1 (applyReflectA L ρ)

private noncomputable def applyReflectB :
    List UnitVec3 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ →
      Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ
  | [], ρ => ρ
  | v :: L, ρ => reflectStateB v.1 (applyReflectB L ρ)

private theorem applyReflectA_preserves (L : List UnitVec3)
    {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hρ_st : IsQuantumState ρ) (hρ_ppt : IsPPT ρ) :
    IsQuantumState (applyReflectA L ρ) ∧
    IsPPT (applyReflectA L ρ) ∧
    (partialTraceB (applyReflectA L ρ) * partialTraceB (applyReflectA L ρ)).trace.re =
      (partialTraceB ρ * partialTraceB ρ).trace.re ∧
    (partialTraceA (applyReflectA L ρ) * partialTraceA (applyReflectA L ρ)).trace.re =
      (partialTraceA ρ * partialTraceA ρ).trace.re ∧
    crossCovarianceMatrix (applyReflectA L ρ) pauli3 pauli3 =
      prodHouseholder3 L * crossCovarianceMatrix ρ pauli3 pauli3 := by
  induction L with
  | nil =>
      refine ⟨hρ_st, hρ_ppt, rfl, rfl, ?_⟩
      simp [applyReflectA, prodHouseholder3]
  | cons v L ih =>
      rcases ih with ⟨hstL, hpptL, htrBL, htrAL, hcovL⟩
      rcases reflectStateA_preserves v.2 hstL hpptL with ⟨hst, hppt, htrB, htrA, hcov⟩
      refine ⟨hst, hppt, ?_, ?_, ?_⟩
      · simp only [applyReflectA]; rw [htrB, htrBL]
      · simp only [applyReflectA]; rw [htrA, htrAL]
      · simp only [applyReflectA, prodHouseholder3]; rw [hcov, hcovL, Matrix.mul_assoc]

private theorem applyReflectB_preserves (L : List UnitVec3)
    {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hρ_st : IsQuantumState ρ) (hρ_ppt : IsPPT ρ) :
    IsQuantumState (applyReflectB L ρ) ∧
    IsPPT (applyReflectB L ρ) ∧
    (partialTraceB (applyReflectB L ρ) * partialTraceB (applyReflectB L ρ)).trace.re =
      (partialTraceB ρ * partialTraceB ρ).trace.re ∧
    (partialTraceA (applyReflectB L ρ) * partialTraceA (applyReflectB L ρ)).trace.re =
      (partialTraceA ρ * partialTraceA ρ).trace.re ∧
    crossCovarianceMatrix (applyReflectB L ρ) pauli3 pauli3 =
      crossCovarianceMatrix ρ pauli3 pauli3 * prodHouseholder3Right L := by
  induction L with
  | nil =>
      refine ⟨hρ_st, hρ_ppt, rfl, rfl, ?_⟩
      simp [applyReflectB, prodHouseholder3Right]
  | cons v L ih =>
      rcases ih with ⟨hstL, hpptL, htrBL, htrAL, hcovL⟩
      rcases reflectStateB_preserves v.2 hstL hpptL with ⟨hst, hppt, htrB, htrA, hcov⟩
      refine ⟨hst, hppt, ?_, ?_, ?_⟩
      · simp only [applyReflectB]; rw [htrB, htrBL]
      · simp only [applyReflectB]; rw [htrA, htrAL]
      · simp only [applyReflectB, prodHouseholder3Right]; rw [hcov, hcovL, Matrix.mul_assoc]

private theorem exists_unit_reflect_map {x y : Fin 3 → ℝ}
    (hx : (∑ i : Fin 3, (x i) ^ 2) = 1) (hy : (∑ i : Fin 3, (y i) ^ 2) = 1) :
    ∃ L : List UnitVec3,
      (prodHouseholder3 L).mulVec x = y ∧
      ∀ z : Fin 3 → ℝ,
        (∑ i : Fin 3, x i * z i) = 0 →
        (∑ i : Fin 3, y i * z i) = 0 →
        (prodHouseholder3 L).mulVec z = z := by
  by_cases hxy : x = y
  · refine ⟨[], ?_, fun z _ _ => ?_⟩
    · subst hxy; simp [prodHouseholder3]
    · simp [prodHouseholder3]
  · let Sd : ℝ := ∑ i : Fin 3, (x i - y i) ^ 2
    have hSd_pos : 0 < Sd := by
      rcases Function.ne_iff.mp hxy with ⟨i₀, hi₀⟩
      have hpos : 0 < (x i₀ - y i₀) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hi₀)
      have hle : (x i₀ - y i₀) ^ 2 ≤ Sd :=
        Finset.single_le_sum (fun i _ => sq_nonneg (x i - y i)) (Finset.mem_univ i₀)
      linarith only [hpos, hle]
    let s : ℝ := Real.sqrt Sd
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hSd_pos
    have hs_ne : s ≠ 0 := ne_of_gt hs_pos
    have hs_sq : s ^ 2 = Sd := Real.sq_sqrt (le_of_lt hSd_pos)
    let v : Fin 3 → ℝ := fun i => s⁻¹ * (x i - y i)
    have hv_unit : (∑ i : Fin 3, (v i) ^ 2) = 1 := by
      have hsum : (∑ i : Fin 3, (v i) ^ 2) = (s ^ 2)⁻¹ * Sd := by
        dsimp only [v, Sd]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hsum, hs_sq, inv_mul_cancel₀ (ne_of_gt hSd_pos)]
    refine ⟨[⟨v, hv_unit⟩], ?_, fun z hxz hyz => ?_⟩
    · have hdot : 2 * (∑ k : Fin 3, v k * x k) = s := by
        have h1 : 2 * (∑ k : Fin 3, (x k - y k) * x k) = Sd := by
          dsimp only [Sd] at *
          simp only [Fin.sum_univ_three] at hx hy ⊢
          linarith
        have h2 : 2 * (∑ k : Fin 3, v k * x k) = s⁻¹ * (2 * ∑ k : Fin 3, (x k - y k) * x k) := by
          dsimp only [v]
          simp only [Fin.sum_univ_three]; ring
        rw [h2, h1, ← hs_sq]
        field_simp [hs_ne]
      ext i
      simp only [prodHouseholder3, Matrix.mul_one, householder3, Matrix.mulVec,
        dotProduct, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
        smul_eq_mul]
      have hrow : (∑ k : Fin 3, ((if i = k then (1 : ℝ) else 0) - 2 * (v i * v k)) * x k) =
          x i - v i * (2 * ∑ k : Fin 3, v k * x k) := by
        simp only [Fin.sum_univ_three]
        fin_cases i <;> simp <;> ring
      rw [hrow, hdot]
      dsimp only [v]
      field_simp [hs_ne]
      ring
    · have hdot0 : (∑ k : Fin 3, v k * z k) = 0 := by
        have h1 : (∑ k : Fin 3, v k * z k) =
            s⁻¹ * ((∑ k : Fin 3, x k * z k) - ∑ k : Fin 3, y k * z k) := by
          dsimp only [v]; simp only [Fin.sum_univ_three]; ring
        rw [h1, hxz, hyz, sub_self, mul_zero]
      ext i
      simp only [prodHouseholder3, Matrix.mul_one, householder3, Matrix.mulVec,
        dotProduct, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
        smul_eq_mul]
      have hrow : (∑ k : Fin 3, ((if i = k then (1 : ℝ) else 0) - 2 * (v i * v k)) * z k) =
          z i - 2 * v i * (∑ k : Fin 3, v k * z k) := by
        simp only [Fin.sum_univ_three]
        fin_cases i <;> simp <;> ring
      rw [hrow, hdot0, mul_zero, sub_zero]

private theorem exists_prodHouseholder3_of_orthogonal3 {O : Matrix (Fin 3) (Fin 3) ℝ}
    (hO : Oᵀ * O = 1) :
    ∃ L : List UnitVec3, O = prodHouseholder3 L := by
  let e : Fin 3 → Fin 3 → ℝ := fun k i => if i = k then 1 else 0
  have he_unit : ∀ k : Fin 3, (∑ i : Fin 3, (e k i) ^ 2) = 1 := fun k => by
    fin_cases k <;> simp [e]
  have he_orth : ∀ j k : Fin 3, j ≠ k → (∑ i : Fin 3, e j i * e k i) = 0 := fun j k hjk => by
    fin_cases j <;> fin_cases k <;> simp [e] at hjk ⊢
  have hcol_mulVec : ∀ (M : Matrix (Fin 3) (Fin 3) ℝ) (k : Fin 3),
      M.mulVec (e k) = fun i => M i k := fun M k => by
    ext i; simp [Matrix.mulVec, dotProduct, e]
  have hcol_unit : ∀ (M : Matrix (Fin 3) (Fin 3) ℝ), Mᵀ * M = 1 →
      ∀ k : Fin 3, (∑ i : Fin 3, (M i k) ^ 2) = 1 := fun M hM k => by
    have h1 := congrFun (congrFun hM k) k
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, ↓reduceIte] at h1
    simpa only [sq] using h1
  have hcol_orth : ∀ (M : Matrix (Fin 3) (Fin 3) ℝ), Mᵀ * M = 1 →
      ∀ j k : Fin 3, j ≠ k → (∑ i : Fin 3, M i j * M i k) = 0 := fun M hM j k hjk => by
    have h1 := congrFun (congrFun hM j) k
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, hjk] using h1
  rcases exists_unit_reflect_map (hcol_unit O hO 0) (he_unit 0) with ⟨L₁, hL₁_map, _⟩
  let Q₁ := prodHouseholder3 L₁
  let O₁ := Q₁ * O
  have hO₁_orth : O₁ᵀ * O₁ = 1 := by
    calc (Q₁ * O)ᵀ * (Q₁ * O) = Oᵀ * (Q₁ᵀ * Q₁) * O := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [prodHouseholder3_transpose_mul_self, Matrix.mul_one, hO]
  have hO₁_c0 : (fun i => O₁ i 0) = e 0 := by
    rw [← hcol_mulVec O₁ 0]
    dsimp only [O₁]
    rw [← Matrix.mulVec_mulVec, hcol_mulVec O 0, hL₁_map]
  have hO₁_e0_c1 : (∑ i : Fin 3, (fun i => O₁ i 1) i * e 0 i) = 0 := by
    have h0 := hcol_orth O₁ hO₁_orth 0 1 (by decide)
    have hc : (fun i => O₁ i 0) = e 0 := hO₁_c0
    have h0' : (∑ i : Fin 3, e 0 i * O₁ i 1) = 0 := by
      simpa [congrFun hc] using h0
    simpa only [mul_comm] using h0'
  rcases exists_unit_reflect_map (hcol_unit O₁ hO₁_orth 1) (he_unit 1) with ⟨L₂, hL₂_map, hL₂_fix⟩
  let Q₂ := prodHouseholder3 L₂
  let O₂ := Q₂ * O₁
  have hO₂_orth : O₂ᵀ * O₂ = 1 := by
    calc (Q₂ * O₁)ᵀ * (Q₂ * O₁) = O₁ᵀ * (Q₂ᵀ * Q₂) * O₁ := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [prodHouseholder3_transpose_mul_self, Matrix.mul_one, hO₁_orth]
  have hO₂_c0 : (fun i => O₂ i 0) = e 0 := by
    rw [← hcol_mulVec O₂ 0]; dsimp only [O₂]
    rw [← Matrix.mulVec_mulVec, hcol_mulVec O₁ 0, hO₁_c0]
    exact hL₂_fix (e 0) hO₁_e0_c1 (he_orth 1 0 (by decide))
  have hO₂_c1 : (fun i => O₂ i 1) = e 1 := by
    rw [← hcol_mulVec O₂ 1]; dsimp only [O₂]
    rw [← Matrix.mulVec_mulVec, hcol_mulVec O₁ 1, hL₂_map]
  have hO₂_e0_c2 : (∑ i : Fin 3, (fun i => O₂ i 2) i * e 0 i) = 0 := by
    have h0 := hcol_orth O₂ hO₂_orth 0 2 (by decide)
    have h0' : (∑ i : Fin 3, e 0 i * O₂ i 2) = 0 := by
      simpa [congrFun hO₂_c0] using h0
    simpa only [mul_comm] using h0'
  have hO₂_e1_c2 : (∑ i : Fin 3, (fun i => O₂ i 2) i * e 1 i) = 0 := by
    have h0 := hcol_orth O₂ hO₂_orth 1 2 (by decide)
    have h0' : (∑ i : Fin 3, e 1 i * O₂ i 2) = 0 := by
      simpa [congrFun hO₂_c1] using h0
    simpa only [mul_comm] using h0'
  rcases exists_unit_reflect_map (hcol_unit O₂ hO₂_orth 2) (he_unit 2) with ⟨L₃, hL₃_map, hL₃_fix⟩
  let Q₃ := prodHouseholder3 L₃
  have hQ₃O₂ : Q₃ * O₂ = 1 := by
    have hc0 : (fun i => (Q₃ * O₂) i 0) = e 0 := by
      rw [← hcol_mulVec (Q₃ * O₂) 0, ← Matrix.mulVec_mulVec, hcol_mulVec O₂ 0, hO₂_c0]
      exact hL₃_fix (e 0) hO₂_e0_c2 (he_orth 2 0 (by decide))
    have hc1 : (fun i => (Q₃ * O₂) i 1) = e 1 := by
      rw [← hcol_mulVec (Q₃ * O₂) 1, ← Matrix.mulVec_mulVec, hcol_mulVec O₂ 1, hO₂_c1]
      exact hL₃_fix (e 1) hO₂_e1_c2 (he_orth 2 1 (by decide))
    have hc2 : (fun i => (Q₃ * O₂) i 2) = e 2 := by
      rw [← hcol_mulVec (Q₃ * O₂) 2, ← Matrix.mulVec_mulVec, hcol_mulVec O₂ 2, hL₃_map]
    ext i j
    fin_cases j
    · simpa [e, Matrix.one_apply] using congrFun hc0 i
    · simpa [e, Matrix.one_apply] using congrFun hc1 i
    · simpa [e, Matrix.one_apply] using congrFun hc2 i
  refine ⟨L₁.reverse ++ L₂.reverse ++ L₃.reverse, ?_⟩
  rw [prodHouseholder3_append, prodHouseholder3_append,
    ← prodHouseholder3_transpose_eq_reverse,
    ← prodHouseholder3_transpose_eq_reverse,
    ← prodHouseholder3_transpose_eq_reverse]
  have h1 : Q₁ᵀ * Q₂ᵀ * Q₃ᵀ * (Q₃ * (Q₂ * (Q₁ * O))) = Q₁ᵀ * Q₂ᵀ * Q₃ᵀ * 1 :=
    congrArg (fun M => Q₁ᵀ * Q₂ᵀ * Q₃ᵀ * M) hQ₃O₂
  have hLHS : Q₁ᵀ * Q₂ᵀ * Q₃ᵀ * (Q₃ * (Q₂ * (Q₁ * O))) = O := by
    calc Q₁ᵀ * Q₂ᵀ * Q₃ᵀ * (Q₃ * (Q₂ * (Q₁ * O)))
        = Q₁ᵀ * Q₂ᵀ * (Q₃ᵀ * Q₃) * (Q₂ * (Q₁ * O)) := by simp only [Matrix.mul_assoc]
      _ = Q₁ᵀ * (Q₂ᵀ * Q₂) * (Q₁ * O) := by
          rw [prodHouseholder3_transpose_mul_self, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = (Q₁ᵀ * Q₁) * O := by
          rw [prodHouseholder3_transpose_mul_self, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = O := by rw [prodHouseholder3_transpose_mul_self, Matrix.one_mul]
  rw [hLHS, Matrix.mul_one] at h1
  exact h1

private theorem mul_transpose_self_of_orthogonal3 {O : Matrix (Fin 3) (Fin 3) ℝ}
    (hO : Oᵀ * O = 1) : O * Oᵀ = 1 := by
  rcases exists_prodHouseholder3_of_orthogonal3 hO with ⟨L, rfl⟩
  exact prodHouseholder3_mul_transpose_self L

private def cross3 (a b : Fin 3 → ℝ) : Fin 3 → ℝ
  | ⟨0, _⟩ => a 1 * b 2 - a 2 * b 1
  | ⟨1, _⟩ => a 2 * b 0 - a 0 * b 2
  | ⟨2, _⟩ => a 0 * b 1 - a 1 * b 0

private theorem cross3_unit_orth {a b : Fin 3 → ℝ}
    (ha : (∑ i : Fin 3, (a i) ^ 2) = 1) (hb : (∑ i : Fin 3, (b i) ^ 2) = 1)
    (hab : (∑ i : Fin 3, a i * b i) = 0) :
    (∑ i : Fin 3, (cross3 a b i) ^ 2) = 1 ∧
    (∑ i : Fin 3, a i * cross3 a b i) = 0 ∧
    (∑ i : Fin 3, b i * cross3 a b i) = 0 := by
  simp only [Fin.sum_univ_three, cross3] at ha hb hab ⊢
  refine ⟨?_, by ring, by ring⟩
  have hid : (a 1 * b 2 - a 2 * b 1) ^ 2 + (a 2 * b 0 - a 0 * b 2) ^ 2 +
      (a 0 * b 1 - a 1 * b 0) ^ 2 =
      (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) * (b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2) -
        (a 0 * b 0 + a 1 * b 1 + a 2 * b 2) ^ 2 := by ring
  rw [hid, ha, hb, hab]; norm_num

private theorem exists_perp_unit3 {a : Fin 3 → ℝ} :
    ∃ b : Fin 3 → ℝ, (∑ i : Fin 3, (b i) ^ 2) = 1 ∧ (∑ i : Fin 3, a i * b i) = 0 := by
  by_cases h12 : a 1 ^ 2 + a 2 ^ 2 = 0
  · have ha1 : a 1 = 0 := by nlinarith [sq_nonneg (a 1), sq_nonneg (a 2)]
    refine ⟨fun i => if i = 1 then 1 else 0, ?_, ?_⟩
    · simp
    · simp [ha1]
  · have hpos : 0 < a 1 ^ 2 + a 2 ^ 2 :=
      lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) (Ne.symm h12)
    let s : ℝ := Real.sqrt (a 1 ^ 2 + a 2 ^ 2)
    have hs_ne : s ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
    have hs_sq : s ^ 2 = a 1 ^ 2 + a 2 ^ 2 := Real.sq_sqrt (le_of_lt hpos)
    let b : Fin 3 → ℝ := fun k =>
      if k = 0 then 0 else if k = 1 then a 2 / s else -a 1 / s
    refine ⟨b, ?_, ?_⟩
    · simp only [Fin.sum_univ_three, b, ↓reduceIte, Fin.isValue]
      norm_num
      field_simp [hs_ne]
      linarith only [hs_sq]
    · simp only [Fin.sum_univ_three, b, ↓reduceIte, Fin.isValue]
      norm_num
      ring

private theorem exists_svd_orthogonal3 (C : Matrix (Fin 3) (Fin 3) ℝ) :
    ∃ (U V : Matrix (Fin 3) (Fin 3) ℝ) (σ : Fin 3 → ℝ),
      Uᵀ * U = 1 ∧
      Vᵀ * V = 1 ∧
      (∀ k : Fin 3, 0 ≤ σ k) ∧
      Uᵀ * C * V = Matrix.diagonal σ ∧
      C = U * Matrix.diagonal σ * Vᵀ := by
  let hH := gram_isHermitian C
  let lam : Fin 3 → ℝ := hH.eigenvalues
  let V : Matrix (Fin 3) (Fin 3) ℝ := (hH.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ)
  have hV_mem : V ∈ Matrix.unitaryGroup (Fin 3) ℝ := hH.eigenvectorUnitary.2
  have hV_inv : Vᵀ * V = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hV_mem)
  have hVVT : V * Vᵀ = 1 := mul_transpose_self_of_orthogonal3 hV_inv
  have hspec : Cᵀ * C = V * Matrix.diagonal lam * Vᵀ := by
    have hs := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    simpa [V, lam, Matrix.star_eq_conjTranspose, Function.comp_def] using hs
  have hgram : (C * V)ᵀ * (C * V) = Matrix.diagonal lam := by
    calc (C * V)ᵀ * (C * V)
        = Vᵀ * (Cᵀ * C) * V := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Vᵀ * (V * Matrix.diagonal lam * Vᵀ) * V := by rw [hspec]
      _ = (Vᵀ * V) * Matrix.diagonal lam * (Vᵀ * V) := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal lam := by rw [hV_inv, Matrix.one_mul, Matrix.mul_one]
  let σ : Fin 3 → ℝ := fun k => Real.sqrt (lam k)
  have hσ_nn : ∀ k : Fin 3, 0 ≤ σ k := fun _ => Real.sqrt_nonneg _
  let w : Fin 3 → Fin 3 → ℝ := fun k i => (C * V) i k
  have hw_dot : ∀ j k : Fin 3, (∑ i : Fin 3, w j i * w k i) = if j = k then lam j else 0 := by
    intro j k
    have h1 := congrFun (congrFun hgram j) k
    rw [Matrix.mul_apply, Matrix.diagonal_apply] at h1
    simpa only [w, Matrix.transpose_apply] using h1
  have hw_zero : ∀ k : Fin 3, lam k ≤ 0 → ∀ i : Fin 3, w k i = 0 := by
    intro k hk i
    have hsum0 : (∑ r : Fin 3, (w k r) ^ 2) ≤ 0 := by
      have h1 := hw_dot k k
      simp only [↓reduceIte, ← sq] at h1
      linarith only [h1, hk]
    have hle : (w k i) ^ 2 ≤ ∑ r : Fin 3, (w k r) ^ 2 :=
      Finset.single_le_sum (fun r _ => sq_nonneg (w k r)) (Finset.mem_univ i)
    nlinarith only [hsum0, hle, sq_nonneg (w k i)]
  have hw_unit : ∀ k : Fin 3, 0 < lam k →
      (∑ i : Fin 3, ((σ k)⁻¹ * w k i) ^ 2) = 1 ∧
      ∀ i : Fin 3, w k i = σ k * ((σ k)⁻¹ * w k i) := by
    intro k hk
    have hs_ne : σ k ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hk)
    have hs_sq : (σ k) ^ 2 = lam k := Real.sq_sqrt (le_of_lt hk)
    refine ⟨?_, fun i => by rw [← mul_assoc, mul_inv_cancel₀ hs_ne, one_mul]⟩
    have h1 := hw_dot k k
    simp only [↓reduceIte, ← sq] at h1
    have h2 : (∑ i : Fin 3, ((σ k)⁻¹ * w k i) ^ 2) = ((σ k) ^ 2)⁻¹ * ∑ i : Fin 3, (w k i) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [h2, h1, hs_sq, inv_mul_cancel₀ (ne_of_gt hk)]
  -- Step 0: pick unit `u0` with `w 0 = σ 0 • u0`, `u0 ⊥ w 1`, `u0 ⊥ w 2`.
  have hstep0 : ∃ u0 : Fin 3 → ℝ,
      (∑ i : Fin 3, (u0 i) ^ 2) = 1 ∧
      (∀ i : Fin 3, w 0 i = σ 0 * u0 i) ∧
      (∑ i : Fin 3, u0 i * w 1 i) = 0 ∧
      (∑ i : Fin 3, u0 i * w 2 i) = 0 := by
    by_cases h0 : 0 < lam 0
    · refine ⟨fun i => (σ 0)⁻¹ * w 0 i, (hw_unit 0 h0).1, (hw_unit 0 h0).2, ?_, ?_⟩
      · have hd := hw_dot 0 1; simp at hd
        calc (∑ i : Fin 3, ((σ 0)⁻¹ * w 0 i) * w 1 i)
            = (σ 0)⁻¹ * ∑ i : Fin 3, w 0 i * w 1 i := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
          _ = 0 := by rw [hd, mul_zero]
      · have hd := hw_dot 0 2; simp at hd
        calc (∑ i : Fin 3, ((σ 0)⁻¹ * w 0 i) * w 2 i)
            = (σ 0)⁻¹ * ∑ i : Fin 3, w 0 i * w 2 i := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
          _ = 0 := by rw [hd, mul_zero]
    · have h0_le : lam 0 ≤ 0 := not_lt.mp h0
      have h0_eq : lam 0 = 0 := le_antisymm h0_le (gram_eigenvalues_nonneg C 0)
      have hσ0 : σ 0 = 0 := by simp [σ, h0_eq]
      have hw0 : ∀ i, w 0 i = 0 := hw_zero 0 h0_le
      by_cases h1 : 0 < lam 1
      · by_cases h2 : 0 < lam 2
        · let v1 := fun i => (σ 1)⁻¹ * w 1 i
          let v2 := fun i => (σ 2)⁻¹ * w 2 i
          have hv12 : (∑ i : Fin 3, v1 i * v2 i) = 0 := by
            have hd := hw_dot 1 2; simp at hd
            calc (∑ i : Fin 3, v1 i * v2 i)
                = ((σ 1)⁻¹ * (σ 2)⁻¹) * ∑ i : Fin 3, w 1 i * w 2 i := by
                  dsimp [v1, v2]; rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun i _ => by ring
              _ = 0 := by rw [hd, mul_zero]
          rcases cross3_unit_orth (hw_unit 1 h1).1 (hw_unit 2 h2).1 hv12 with ⟨hcu, hc1, hc2⟩
          refine ⟨cross3 v1 v2, hcu, fun i => by simp [hw0 i, hσ0], ?_, ?_⟩
          · calc (∑ i : Fin 3, cross3 v1 v2 i * w 1 i)
                = σ 1 * ∑ i : Fin 3, v1 i * cross3 v1 v2 i := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by
                    rw [(hw_unit 1 h1).2 i]; ring
              _ = 0 := by rw [hc1, mul_zero]
          · calc (∑ i : Fin 3, cross3 v1 v2 i * w 2 i)
                = σ 2 * ∑ i : Fin 3, v2 i * cross3 v1 v2 i := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by
                    rw [(hw_unit 2 h2).2 i]; ring
              _ = 0 := by rw [hc2, mul_zero]
        · rcases exists_perp_unit3 (a := fun i => (σ 1)⁻¹ * w 1 i) with ⟨u0, hu0_u, hu0_1⟩
          have hw2 : ∀ i, w 2 i = 0 := hw_zero 2 (not_lt.mp h2)
          have hs1 : σ 1 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h1)
          refine ⟨u0, hu0_u, fun i => by simp [hw0 i, hσ0], ?_, by simp [hw2]⟩
          calc (∑ i : Fin 3, u0 i * w 1 i)
              = σ 1 * ∑ i : Fin 3, ((σ 1)⁻¹ * w 1 i) * u0 i := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by
                  field_simp [hs1]
            _ = 0 := by rw [hu0_1, mul_zero]
      · have hw1 : ∀ i, w 1 i = 0 := hw_zero 1 (not_lt.mp h1)
        by_cases h2 : 0 < lam 2
        · rcases exists_perp_unit3 (a := fun i => (σ 2)⁻¹ * w 2 i) with ⟨u0, hu0_u, hu0_2⟩
          have hs2 : σ 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h2)
          refine ⟨u0, hu0_u, fun i => by simp [hw0 i, hσ0], by simp [hw1], ?_⟩
          calc (∑ i : Fin 3, u0 i * w 2 i)
              = σ 2 * ∑ i : Fin 3, ((σ 2)⁻¹ * w 2 i) * u0 i := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by
                  field_simp [hs2]
            _ = 0 := by rw [hu0_2, mul_zero]
        · have hw2 : ∀ i, w 2 i = 0 := hw_zero 2 (not_lt.mp h2)
          refine ⟨fun i => if i = 0 then 1 else 0, by simp,
            fun i => by simp [hw0 i, hσ0], by simp [hw1], by simp [hw2]⟩
  rcases hstep0 with ⟨u0, hu0_u, hw0_eq, hu0_w1, hu0_w2⟩
  -- Step 1: pick unit `u1` with `u1 ⊥ u0`, `w 1 = σ 1 • u1`, `u1 ⊥ w 2`.
  have hstep1 : ∃ u1 : Fin 3 → ℝ,
      (∑ i : Fin 3, (u1 i) ^ 2) = 1 ∧
      (∑ i : Fin 3, u0 i * u1 i) = 0 ∧
      (∀ i : Fin 3, w 1 i = σ 1 * u1 i) ∧
      (∑ i : Fin 3, u1 i * w 2 i) = 0 := by
    by_cases h1 : 0 < lam 1
    · refine ⟨fun i => (σ 1)⁻¹ * w 1 i, (hw_unit 1 h1).1, ?_, (hw_unit 1 h1).2, ?_⟩
      · calc (∑ i : Fin 3, u0 i * ((σ 1)⁻¹ * w 1 i))
            = (σ 1)⁻¹ * ∑ i : Fin 3, u0 i * w 1 i := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
          _ = 0 := by rw [hu0_w1, mul_zero]
      · have hd := hw_dot 1 2; simp at hd
        calc (∑ i : Fin 3, ((σ 1)⁻¹ * w 1 i) * w 2 i)
            = (σ 1)⁻¹ * ∑ i : Fin 3, w 1 i * w 2 i := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
          _ = 0 := by rw [hd, mul_zero]
    · have h1_le : lam 1 ≤ 0 := not_lt.mp h1
      have h1_eq : lam 1 = 0 := le_antisymm h1_le (gram_eigenvalues_nonneg C 1)
      have hσ1 : σ 1 = 0 := by simp [σ, h1_eq]
      have hw1 : ∀ i, w 1 i = 0 := hw_zero 1 h1_le
      by_cases h2 : 0 < lam 2
      · let v2 := fun i => (σ 2)⁻¹ * w 2 i
        have hu0_v2 : (∑ i : Fin 3, u0 i * v2 i) = 0 := by
          calc (∑ i : Fin 3, u0 i * v2 i)
              = (σ 2)⁻¹ * ∑ i : Fin 3, u0 i * w 2 i := by
                dsimp [v2]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
            _ = 0 := by rw [hu0_w2, mul_zero]
        rcases cross3_unit_orth hu0_u (hw_unit 2 h2).1 hu0_v2 with ⟨hcu, hc0, hc2⟩
        refine ⟨cross3 u0 v2, hcu, hc0, fun i => by simp [hw1 i, hσ1], ?_⟩
        calc (∑ i : Fin 3, cross3 u0 v2 i * w 2 i)
            = σ 2 * ∑ i : Fin 3, v2 i * cross3 u0 v2 i := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by
                rw [(hw_unit 2 h2).2 i]; ring
          _ = 0 := by rw [hc2, mul_zero]
      · have hw2 : ∀ i, w 2 i = 0 := hw_zero 2 (not_lt.mp h2)
        rcases exists_perp_unit3 (a := u0) with ⟨u1, hu1_u, hu0_1⟩
        exact ⟨u1, hu1_u, hu0_1, fun i => by simp [hw1 i, hσ1], by simp [hw2]⟩
  rcases hstep1 with ⟨u1, hu1_u, hu0_u1, hw1_eq, hu1_w2⟩
  -- Step 2: pick unit `u2` with `u2 ⊥ u0`, `u2 ⊥ u1`, `w 2 = σ 2 • u2`.
  have hstep2 : ∃ u2 : Fin 3 → ℝ,
      (∑ i : Fin 3, (u2 i) ^ 2) = 1 ∧
      (∑ i : Fin 3, u0 i * u2 i) = 0 ∧
      (∑ i : Fin 3, u1 i * u2 i) = 0 ∧
      (∀ i : Fin 3, w 2 i = σ 2 * u2 i) := by
    by_cases h2 : 0 < lam 2
    · refine ⟨fun i => (σ 2)⁻¹ * w 2 i, (hw_unit 2 h2).1, ?_, ?_, (hw_unit 2 h2).2⟩
      · calc (∑ i : Fin 3, u0 i * ((σ 2)⁻¹ * w 2 i))
            = (σ 2)⁻¹ * ∑ i : Fin 3, u0 i * w 2 i := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
          _ = 0 := by rw [hu0_w2, mul_zero]
      · calc (∑ i : Fin 3, u1 i * ((σ 2)⁻¹ * w 2 i))
            = (σ 2)⁻¹ * ∑ i : Fin 3, u1 i * w 2 i := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
          _ = 0 := by rw [hu1_w2, mul_zero]
    · have h2_le : lam 2 ≤ 0 := not_lt.mp h2
      have h2_eq : lam 2 = 0 := le_antisymm h2_le (gram_eigenvalues_nonneg C 2)
      have hσ2 : σ 2 = 0 := by simp [σ, h2_eq]
      have hw2 : ∀ i, w 2 i = 0 := hw_zero 2 h2_le
      rcases cross3_unit_orth hu0_u hu1_u hu0_u1 with ⟨hcu, hc0, hc1⟩
      exact ⟨cross3 u0 u1, hcu, hc0, hc1, fun i => by simp [hw2 i, hσ2]⟩
  rcases hstep2 with ⟨u2, hu2_u, hu0_u2, hu1_u2, hw2_eq⟩
  let uCol : Fin 3 → Fin 3 → ℝ := fun k =>
    if k = 0 then u0 else if k = 1 then u1 else u2
  let U : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i k => uCol k i
  have hU_orth : Uᵀ * U = 1 := by
    ext j k
    simp only [U, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
    fin_cases j <;> fin_cases k <;>
      simp [uCol, ← sq, hu0_u, hu1_u, hu2_u, hu0_u1, hu0_u2, hu1_u2]
    · simpa only [mul_comm] using hu0_u1
    · simpa only [mul_comm] using hu0_u2
    · simpa only [mul_comm] using hu1_u2
  have hCV_eq : C * V = U * Matrix.diagonal σ := by
    ext i k
    rw [Matrix.mul_diagonal]
    change w k i = uCol k i * σ k
    rw [mul_comm]
    fin_cases k
    · simpa [uCol] using hw0_eq i
    · simpa [uCol] using hw1_eq i
    · simpa [uCol] using hw2_eq i
  have hUTCV : Uᵀ * C * V = Matrix.diagonal σ := by
    calc Uᵀ * C * V = Uᵀ * (C * V) := by simp only [Matrix.mul_assoc]
      _ = (Uᵀ * U) * Matrix.diagonal σ := by rw [hCV_eq, Matrix.mul_assoc]
      _ = Matrix.diagonal σ := by rw [hU_orth, Matrix.one_mul]
  have hC_eq : C = U * Matrix.diagonal σ * Vᵀ := by
    calc C = C * (V * Vᵀ) := by rw [hVVT, Matrix.mul_one]
      _ = (C * V) * Vᵀ := by simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal σ * Vᵀ := by rw [hCV_eq]
  exact ⟨U, V, σ, hU_orth, hV_inv, hσ_nn, hUTCV, hC_eq⟩

/-- **Two-Qubit PPT Covariance Matrix Criterion**: every PPT quantum state `ρ` on `ℂ^2 ⊗ ℂ^2`
satisfies `‖C(ρ, A, B)‖_Tr^2 ≤ (1 - Tr(ρ_A^2))(1 - Tr(ρ_B^2))` for all finite Hilbert–Schmidt
orthonormal Hermitian observable families `A` and `B`. -/
theorem twoQubit_nuclearNorm_crossCovarianceMatrix_sq_le_of_isPPT
    {κA κB : Type*} [Fintype κA] [DecidableEq κA] [Fintype κB] [DecidableEq κB]
    {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hρ_st : IsQuantumState ρ) (hρ_ppt : IsPPT ρ)
    {A : κA → Matrix (Fin 2) (Fin 2) ℂ} {B : κB → Matrix (Fin 2) (Fin 2) ℂ}
    (hA : IsOrthonormalHermitianFamily A) (hB : IsOrthonormalHermitianFamily B) :
    (nuclearNorm (crossCovarianceMatrix ρ A B)) ^ 2 ≤
      (1 - (partialTraceB ρ * partialTraceB ρ).trace.re) *
        (1 - (partialTraceA ρ * partialTraceA ρ).trace.re) := by
  rcases exists_orthonormal_diag_sum_eq_nuclearNorm ρ hA hB with ⟨S, A', B', hA', hB', hnorm⟩
  let rA : ↥S → Fin 3 → ℝ := fun s a => (A' s * pauli3 a).trace.re
  let rB : ↥S → Fin 3 → ℝ := fun s b => (B' s * pauli3 b).trace.re
  let K : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun a b => ∑ s : ↥S, rA s a * rB s b
  let CPP : Matrix (Fin 3) (Fin 3) ℝ := crossCovarianceMatrix ρ pauli3 pauli3
  have hρA_tr : (partialTraceB ρ).trace = 1 := by rw [partialTraceB_trace, hρ_st.2]
  have hρB_tr : (partialTraceA ρ).trace = 1 := by rw [partialTraceA_trace, hρ_st.2]
  have hcov_s : ∀ s : ↥S,
      crossCovarianceMatrix ρ A' B' s s =
        ∑ a : Fin 3, ∑ b : Fin 3, (rA s a * rB s b) * CPP a b := fun s => by
    have hshift : crossCovarianceMatrix ρ A' B' s s =
        (ρ * kron (tracelessPart (A' s)) (tracelessPart (B' s))).trace.re -
          (partialTraceB ρ * tracelessPart (A' s)).trace.re *
            (partialTraceA ρ * tracelessPart (B' s)).trace.re := by
      let αs : ℝ := (A' s).trace.re / 2
      let βs : ℝ := (B' s).trace.re / 2
      have hkron : kron (tracelessPart (A' s)) (tracelessPart (B' s)) =
          kron (A' s) (B' s) - (βs : ℂ) • kron (A' s) 1 - (αs : ℂ) • kron 1 (B' s) +
            ((αs * βs : ℝ) : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
        ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
        unfold tracelessPart
        simp only [kron_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
          Matrix.one_apply, smul_eq_mul, Prod.mk.injEq, αs, βs]
        by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂ <;>
          simp [hi, hj, Complex.ofReal_mul] <;> ring
      have ha_val : (partialTraceB ρ * tracelessPart (A' s)).trace.re =
          (partialTraceB ρ * A' s).trace.re - αs := by
        dsimp only [αs]; unfold tracelessPart
        rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul,
          hρA_tr, smul_eq_mul, mul_one]; simp
      have hb_val : (partialTraceA ρ * tracelessPart (B' s)).trace.re =
          (partialTraceA ρ * B' s).trace.re - βs := by
        dsimp only [βs]; unfold tracelessPart
        rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul,
          hρB_tr, smul_eq_mul, mul_one]; simp
      rw [hkron, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul,
        Matrix.mul_smul, Matrix.mul_one, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub,
        Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, trace_mul_kron_one,
        trace_mul_one_kron, hρ_st.2, ha_val, hb_val, crossCovarianceMatrix_apply]
      simp only [smul_eq_mul, mul_one, Complex.add_re, Complex.sub_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      ring
    rw [hshift, tracelessPart_eq_sum_pauli3 (hA'.1 s), tracelessPart_eq_sum_pauli3 (hB'.1 s)]
    have hkron_bilin : kron (∑ a : Fin 3, ((rA s a : ℝ) : ℂ) • pauli3 a)
        (∑ b : Fin 3, ((rB s b : ℝ) : ℂ) • pauli3 b) =
        ∑ a : Fin 3, ∑ b : Fin 3, ((rA s a * rB s b : ℝ) : ℂ) • kron (pauli3 a) (pauli3 b) := by
      ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
      simp only [kron_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by push_cast; ring
    change (ρ * kron (∑ a : Fin 3, ((rA s a : ℝ) : ℂ) • pauli3 a)
        (∑ b : Fin 3, ((rB s b : ℝ) : ℂ) • pauli3 b)).trace.re -
      (partialTraceB ρ * ∑ a : Fin 3, ((rA s a : ℝ) : ℂ) • pauli3 a).trace.re *
        (partialTraceA ρ * ∑ b : Fin 3, ((rB s b : ℝ) : ℂ) • pauli3 b).trace.re = _
    rw [hkron_bilin]
    have h1 : (ρ * ∑ a : Fin 3, ∑ b : Fin 3,
        ((rA s a * rB s b : ℝ) : ℂ) • kron (pauli3 a) (pauli3 b)).trace.re =
        ∑ a : Fin 3, ∑ b : Fin 3,
          (rA s a * rB s b) * (ρ * kron (pauli3 a) (pauli3 b)).trace.re := by
      rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      simp [Complex.mul_re]
    have h2 : (partialTraceB ρ * ∑ a : Fin 3, ((rA s a : ℝ) : ℂ) • pauli3 a).trace.re =
        ∑ a : Fin 3, rA s a * (partialTraceB ρ * pauli3 a).trace.re := by
      rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun a _ => by
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]; simp [Complex.mul_re]
    have h3 : (partialTraceA ρ * ∑ b : Fin 3, ((rB s b : ℝ) : ℂ) • pauli3 b).trace.re =
        ∑ b : Fin 3, rB s b * (partialTraceA ρ * pauli3 b).trace.re := by
      rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun b _ => by
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]; simp [Complex.mul_re]
    rw [h1, h2, h3, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    dsimp only [CPP]
    rw [crossCovarianceMatrix_apply]; ring
  have hnorm_KC : nuclearNorm (crossCovarianceMatrix ρ A B) =
      ∑ a : Fin 3, ∑ b : Fin 3, K a b * CPP a b := by
    rw [hnorm]
    simp_rw [hcov_s]
    calc (∑ s : ↥S, ∑ a : Fin 3, ∑ b : Fin 3, rA s a * rB s b * CPP a b)
        = ∑ a : Fin 3, ∑ s : ↥S, ∑ b : Fin 3, rA s a * rB s b * CPP a b := Finset.sum_comm
      _ = ∑ a : Fin 3, ∑ b : Fin 3, ∑ s : ↥S, rA s a * rB s b * CPP a b :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ a : Fin 3, ∑ b : Fin 3, K a b * CPP a b := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          dsimp only [K]; rw [Matrix.of_apply, Finset.sum_mul]
  rcases exists_svd_orthogonal3 CPP with ⟨U, V, σ, hU_orth, hV_orth, hσ_nn, hUTCV, hC_eq⟩
  have hKC_svd : (∑ a : Fin 3, ∑ b : Fin 3, K a b * CPP a b) =
      ∑ k : Fin 3, σ k * (Uᵀ * K * V) k k := by
    rw [hC_eq]
    simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
    ring
  have hUKV_le_one : ∀ k : Fin 3, (Uᵀ * K * V) k k ≤ 1 := fun k => by
    let uk : Fin 3 → ℝ := fun a => U a k
    let vk : Fin 3 → ℝ := fun b => V b k
    have huk_u : (∑ a : Fin 3, (uk a) ^ 2) = 1 := by
      have h1 := congrFun (congrFun hU_orth k) k
      simpa [uk, Matrix.mul_apply, Matrix.transpose_apply, ← sq] using h1
    have hvk_u : (∑ b : Fin 3, (vk b) ^ 2) = 1 := by
      have h1 := congrFun (congrFun hV_orth k) k
      simpa [vk, Matrix.mul_apply, Matrix.transpose_apply, ← sq] using h1
    let Pu : Matrix (Fin 2) (Fin 2) ℂ := ∑ a : Fin 3, (uk a : ℂ) • pauli3 a
    let Pv : Matrix (Fin 2) (Fin 2) ℂ := ∑ b : Fin 3, (vk b : ℂ) • pauli3 b
    have hPu_h : Pu.IsHermitian := by
      change Puᴴ = Pu; dsimp only [Pu]; rw [Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl fun a _ => by
        rw [Matrix.conjTranspose_smul, (pauli3_isHermitian a).eq]; simp
    have hPv_h : Pv.IsHermitian := by
      change Pvᴴ = Pv; dsimp only [Pv]; rw [Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl fun b _ => by
        rw [Matrix.conjTranspose_smul, (pauli3_isHermitian b).eq]; simp
    have hPu_sq : (Pu * Pu).trace.re = 1 := by
      have h0 : Pu.trace = 0 := by
        dsimp only [Pu]; rw [Matrix.trace_sum]
        exact Finset.sum_eq_zero fun a _ => by rw [Matrix.trace_smul, pauli3_trace_eq_zero a, smul_zero]
      rw [traceless_sq_eq_sum_pauli3 hPu_h h0, ← huk_u]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hc : (Pu * pauli3 a).trace.re = uk a := by
        dsimp only [Pu]; rw [Matrix.sum_mul, Matrix.trace_sum, Finset.sum_eq_single a]
        · rw [Matrix.smul_mul, Matrix.trace_smul, pauli3_isOrthonormalHermitianFamily.2 a a]
          simp
        · intro l _ hla
          have hne : l ≠ a := hla
          rw [Matrix.smul_mul, Matrix.trace_smul, pauli3_isOrthonormalHermitianFamily.2 l a]
          simp [hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hc]
    have hPv_sq : (Pv * Pv).trace.re = 1 := by
      have h0 : Pv.trace = 0 := by
        dsimp only [Pv]; rw [Matrix.trace_sum]
        exact Finset.sum_eq_zero fun b _ => by rw [Matrix.trace_smul, pauli3_trace_eq_zero b, smul_zero]
      rw [traceless_sq_eq_sum_pauli3 hPv_h h0, ← hvk_u]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hc : (Pv * pauli3 b).trace.re = vk b := by
        dsimp only [Pv]; rw [Matrix.sum_mul, Matrix.trace_sum, Finset.sum_eq_single b]
        · rw [Matrix.smul_mul, Matrix.trace_smul, pauli3_isOrthonormalHermitianFamily.2 b b]
          simp
        · intro l _ hlb
          have hne : l ≠ b := hlb
          rw [Matrix.smul_mul, Matrix.trace_smul, pauli3_isOrthonormalHermitianFamily.2 l b]
          simp [hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hc]
    have hbesA : (∑ s : ↥S, ((A' s * Pu).trace.re) ^ 2) ≤ 1 := by
      have hb := bessel_sum_re_sq_trace_le hA' hPu_h
      rw [hPu_sq] at hb
      have hcomm : (∑ s : ↥S, ((A' s * Pu).trace.re) ^ 2) =
          ∑ s : ↥S, ((Pu * A' s).trace.re) ^ 2 :=
        Finset.sum_congr rfl fun s _ => by rw [Matrix.trace_mul_comm]
      linarith only [hb, hcomm]
    have hbesB : (∑ s : ↥S, ((B' s * Pv).trace.re) ^ 2) ≤ 1 := by
      have hb := bessel_sum_re_sq_trace_le hB' hPv_h
      rw [hPv_sq] at hb
      have hcomm : (∑ s : ↥S, ((B' s * Pv).trace.re) ^ 2) =
          ∑ s : ↥S, ((Pv * B' s).trace.re) ^ 2 :=
        Finset.sum_congr rfl fun s _ => by rw [Matrix.trace_mul_comm]
      linarith only [hb, hcomm]
    have hx_eq : ∀ s : ↥S, (A' s * Pu).trace.re = ∑ a : Fin 3, uk a * rA s a := fun s => by
      dsimp only [Pu, rA]
      rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun a _ => by
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]; simp [Complex.mul_re]
    have hy_eq : ∀ s : ↥S, (B' s * Pv).trace.re = ∑ b : Fin 3, vk b * rB s b := fun s => by
      dsimp only [Pv, rB]
      rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun b _ => by
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]; simp [Complex.mul_re]
    have hdiag_eq : (Uᵀ * K * V) k k =
        ∑ s : ↥S, (A' s * Pu).trace.re * (B' s * Pv).trace.re := by
      simp_rw [hx_eq, hy_eq]
      dsimp only [K, uk, vk]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_three]
      simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => by ring
    have hamgm : 2 * (∑ s : ↥S, (A' s * Pu).trace.re * (B' s * Pv).trace.re) ≤
        (∑ s : ↥S, ((A' s * Pu).trace.re) ^ 2) + ∑ s : ↥S, ((B' s * Pv).trace.re) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun s _ => ?_
      nlinarith [sq_nonneg ((A' s * Pu).trace.re - (B' s * Pv).trace.re)]
    rw [hdiag_eq]
    linarith only [hamgm, hbesA, hbesB]
  have hnorm_le_σ : nuclearNorm (crossCovarianceMatrix ρ A B) ≤ ∑ k : Fin 3, σ k := by
    rw [hnorm_KC, hKC_svd]
    refine Finset.sum_le_sum fun k _ => ?_
    calc σ k * (Uᵀ * K * V) k k ≤ σ k * 1 :=
          mul_le_mul_of_nonneg_left (hUKV_le_one k) (hσ_nn k)
      _ = σ k := mul_one _
  have hUT_orth : (Uᵀ)ᵀ * Uᵀ = 1 := by
    rw [Matrix.transpose_transpose]; exact mul_transpose_self_of_orthogonal3 hU_orth
  have hVT_orth : (Vᵀ)ᵀ * Vᵀ = 1 := by
    rw [Matrix.transpose_transpose]; exact mul_transpose_self_of_orthogonal3 hV_orth
  rcases exists_prodHouseholder3_of_orthogonal3 hUT_orth with ⟨LA, hLA⟩
  rcases exists_prodHouseholder3_of_orthogonal3 hVT_orth with ⟨LB, hLB⟩
  have hV_right : V = prodHouseholder3Right LB := by
    calc V = (Vᵀ)ᵀ := (Matrix.transpose_transpose V).symm
      _ = (prodHouseholder3 LB)ᵀ := by rw [hLB]
      _ = prodHouseholder3Right LB := prodHouseholder3_transpose_eq_right LB
  let ρ1 := applyReflectA LA ρ
  let ρ2 := applyReflectB LB ρ1
  rcases applyReflectA_preserves LA hρ_st hρ_ppt with ⟨hst1, hppt1, htrB1, htrA1, hcov1⟩
  rcases applyReflectB_preserves LB hst1 hppt1 with ⟨hst2, hppt2, htrB2, htrA2, hcov2⟩
  have hcov2_diag : crossCovarianceMatrix ρ2 pauli3 pauli3 = Matrix.diagonal σ := by
    dsimp only [ρ2, ρ1] at hcov2 hcov1 ⊢
    rw [hcov2, hcov1, ← hLA, ← hV_right]
    exact hUTCV
  have hdiag_sum : (∑ k : Fin 3, crossCovarianceMatrix ρ2 pauli3 pauli3 k k) =
      ∑ k : Fin 3, σ k := by
    rw [hcov2_diag]; simp
  have hσ_sum_nn : 0 ≤ ∑ k : Fin 3, crossCovarianceMatrix ρ2 pauli3 pauli3 k k := by
    rw [hdiag_sum]; exact Finset.sum_nonneg fun k _ => hσ_nn k
  have hpauli_bound := twoQubit_pauli3_diag_sum_sq_le_of_isPPT hst2 hppt2 hσ_sum_nn
  rw [hdiag_sum, htrB2, htrB1, htrA2, htrA1] at hpauli_bound
  exact le_trans (pow_le_pow_left₀ (nuclearNorm_nonneg _) hnorm_le_σ 2) hpauli_bound

/-- Complete 4-element Hilbert–Schmidt orthonormal Hermitian Pauli-identity basis on `ℂ^2`:
`pauliBasis4 0 = I₂ / √2`, `pauliBasis4 1 = σ_x / √2`, `pauliBasis4 2 = σ_y / √2`,
`pauliBasis4 3 = σ_z / √2`. -/
noncomputable def pauliBasis4 (k : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  if k = 0 then ((Real.sqrt 2 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  else if k = 1 then pauli3 0
  else if k = 2 then pauli3 1
  else pauli3 2

theorem pauliBasis4_isOrthonormalHermitianFamily : IsOrthonormalHermitianFamily pauliBasis4 := by
  have hs : (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) + (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) = 1 := by
    calc (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) + (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2)
        = (Real.sqrt 2 ^ 2) / 2 := by ring
      _ = 1 := by rw [sqrt2_sq]; norm_num
  refine ⟨fun k => ?_, fun a b => ?_⟩
  · fin_cases k
    · simp [Matrix.IsHermitian, pauliBasis4]
    · exact pauli3_isHermitian 0
    · exact pauli3_isHermitian 1
    · exact pauli3_isHermitian 2
  · fin_cases a <;> fin_cases b
    · apply Complex.ext
      · simp [pauliBasis4, Matrix.trace]; linarith only [hs]
      · simp [pauliBasis4, Matrix.trace]
    · simp [pauliBasis4, pauli3_trace_eq_zero 0]
    · simp [pauliBasis4, pauli3_trace_eq_zero 1]
    · simp [pauliBasis4, pauli3_trace_eq_zero 2]
    · simp [pauliBasis4, pauli3_trace_eq_zero 0]
    · exact pauli3_isOrthonormalHermitianFamily.2 0 0
    · exact pauli3_isOrthonormalHermitianFamily.2 0 1
    · exact pauli3_isOrthonormalHermitianFamily.2 0 2
    · simp [pauliBasis4, pauli3_trace_eq_zero 1]
    · exact pauli3_isOrthonormalHermitianFamily.2 1 0
    · exact pauli3_isOrthonormalHermitianFamily.2 1 1
    · exact pauli3_isOrthonormalHermitianFamily.2 1 2
    · simp [pauliBasis4, pauli3_trace_eq_zero 2]
    · exact pauli3_isOrthonormalHermitianFamily.2 2 0
    · exact pauli3_isOrthonormalHermitianFamily.2 2 1
    · exact pauli3_isOrthonormalHermitianFamily.2 2 2

/-- Maximally entangled 2-qubit Bell state vector `|Φ⁺⟩ = (|00⟩ + |11⟩) / √2`. -/
noncomputable def bellVec : Fin 2 × Fin 2 → ℂ :=
  fun p => if p.1 = p.2 then ((Real.sqrt 2 / 2 : ℝ) : ℂ) else 0

/-- Maximally entangled 2-qubit Bell density matrix `|Φ⁺⟩⟨Φ⁺|`. -/
noncomputable def bellState : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  pureStateProj bellVec

theorem bellVec_star (p : Fin 2 × Fin 2) : star (bellVec p) = bellVec p := by
  unfold bellVec
  split_ifs <;> simp

theorem bellState_isQuantumState : IsQuantumState bellState := by
  have hs : (Real.sqrt 2 / 2) ^ 2 = (1 / 2 : ℝ) := by
    calc (Real.sqrt 2 / 2) ^ 2 = (Real.sqrt 2 ^ 2) / 4 := by ring
      _ = 1 / 2 := by rw [sqrt2_sq]; norm_num
  have hnorm : (∑ p : Fin 2 × Fin 2, Complex.normSq (bellVec p)) = 1 := by
    simp only [bellVec, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue, ↓reduceIte,
      one_ne_zero, zero_ne_one, Complex.normSq_ofReal, Complex.normSq_zero, ← sq, hs]
    norm_num
  refine ⟨?_, ?_⟩
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨pureStateProj_isHermitian bellVec, fun x => ?_⟩
    have hdot : star x ⬝ᵥ bellState.mulVec x =
        (Complex.normSq (∑ p : Fin 2 × Fin 2, bellVec p * x p) : ℂ) := by
      simp only [bellState, pureStateProj, dotProduct, Matrix.mulVec, Matrix.of_apply,
        Pi.star_apply, bellVec_star, Finset.mul_sum]
      rw [← Complex.mul_conj, ← Complex.star_def, star_sum]
      simp only [Finset.mul_sum, Finset.sum_mul, star_mul', bellVec_star]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
    rw [hdot, Complex.le_def]
    simp [Complex.normSq_nonneg]
  · unfold bellState
    rw [pureStateProj_trace, ← Complex.ofReal_sum, hnorm]
    simp

/-- **Bell-State Entanglement Detection by the Covariance Matrix Criterion**:
for the 2-qubit Bell state `bellState` and complete Pauli-identity basis `pauliBasis4`,
`‖C(bellState, pauliBasis4, pauliBasis4)‖_Tr^2 = 9 / 4 > 1 / 4 = (1 - Tr(ρ_A^2))(1 - Tr(ρ_B^2))`,
strictly violating the Covariance Matrix Criterion and certifying `¬ IsSeparableState bellState`. -/
theorem bellState_violates_covarianceMatrixCriterion :
    IsQuantumState bellState ∧
    IsOrthonormalHermitianFamily pauliBasis4 ∧
    (nuclearNorm (crossCovarianceMatrix bellState pauliBasis4 pauliBasis4)) ^ 2 = 9 / 4 ∧
    (1 - (partialTraceB bellState * partialTraceB bellState).trace.re) *
      (1 - (partialTraceA bellState * partialTraceA bellState).trace.re) = 1 / 4 ∧
    (1 - (partialTraceB bellState * partialTraceB bellState).trace.re) *
      (1 - (partialTraceA bellState * partialTraceA bellState).trace.re) <
      (nuclearNorm (crossCovarianceMatrix bellState pauliBasis4 pauliBasis4)) ^ 2 ∧
    ¬ IsSeparableState bellState := by
  have hs : (Real.sqrt 2 / 2) ^ 2 = (1 / 2 : ℝ) := by
    calc (Real.sqrt 2 / 2) ^ 2 = (Real.sqrt 2 ^ 2) / 4 := by ring
      _ = 1 / 2 := by rw [sqrt2_sq]; norm_num
  have hbell_diag : ∀ p q : Fin 2 × Fin 2,
      bellState p q = if p.1 = p.2 ∧ q.1 = q.2 then ((1 / 2 : ℝ) : ℂ) else 0 := by
    intro p q
    simp only [bellState, pureStateProj, Matrix.of_apply, bellVec_star]
    unfold bellVec
    by_cases hp : p.1 = p.2 <;> by_cases hq : q.1 = q.2
    · simp only [hp, hq, and_self, ↓reduceIte]; rw [← Complex.ofReal_mul, ← sq, hs]
    · simp [hp, hq]
    · simp [hp, hq]
    · simp [hp, hq]
  have hρA : partialTraceB bellState = ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i₁ i₂
    fin_cases i₁ <;> fin_cases i₂ <;>
      simp [partialTraceB_apply, hbell_diag, Fin.sum_univ_two]
  have hρB : partialTraceA bellState = ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext j₁ j₂
    fin_cases j₁ <;> fin_cases j₂ <;>
      simp [partialTraceA_apply, hbell_diag, Fin.sum_univ_two]
  have hrhs : (1 - (partialTraceB bellState * partialTraceB bellState).trace.re) *
      (1 - (partialTraceA bellState * partialTraceA bellState).trace.re) = 1 / 4 := by
    rw [hρA, hρB]
    simp [Matrix.trace]
    norm_num
  let d4 : Fin 4 → ℝ := fun k =>
    if k = 0 then 0 else if k = 1 then 1 / 2 else if k = 2 then -1 / 2 else 1 / 2
  let C4 := crossCovarianceMatrix bellState pauliBasis4 pauliBasis4
  have hC4 : C4 = Matrix.diagonal d4 := by
    ext a b
    dsimp only [C4]
    rw [crossCovarianceMatrix_apply, hρA, hρB]
    fin_cases a <;> fin_cases b
    all_goals
      simp only [pauliBasis4, pauli3, d4, Matrix.diagonal_apply, Matrix.trace, Matrix.diag,
        Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, kron_apply, hbell_diag,
        Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul, ↓reduceIte,
        Fin.zero_eta, Fin.mk_one, Fin.isValue, one_ne_zero, zero_ne_one, and_self,
        and_false, false_and]
      simp [Complex.mul_re, Complex.mul_im]
      try (ring_nf; (try rw [sqrt2_sq]); (try norm_num))
  have hgram4 : C4ᵀ * C4 =
      Matrix.diagonal (fun k : Fin 4 => if k = 0 then (0 : ℝ) else 1 / 4) := by
    rw [hC4, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [d4] <;> norm_num
  have hidem : (4 : ℝ) • ((C4ᵀ * C4) * (C4ᵀ * C4)) = C4ᵀ * C4 := by
    rw [hgram4, Matrix.diagonal_mul_diagonal]
    ext a b
    fin_cases a <;> fin_cases b <;> simp
  let hH := gram_isHermitian C4
  let lam : Fin 4 → ℝ := hH.eigenvalues
  let V : Matrix (Fin 4) (Fin 4) ℝ := (hH.eigenvectorUnitary : Matrix (Fin 4) (Fin 4) ℝ)
  have hV_mem : V ∈ Matrix.unitaryGroup (Fin 4) ℝ := hH.eigenvectorUnitary.2
  have hV_inv : Vᵀ * V = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hV_mem)
  have hVVt : V * Vᵀ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp hV_mem)
  have hspec : C4ᵀ * C4 = V * Matrix.diagonal lam * Vᵀ := by
    have hs0 := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs0
    simpa [V, lam, Matrix.star_eq_conjTranspose, Function.comp_def] using hs0
  have hdiag_lam : Vᵀ * (C4ᵀ * C4) * V = Matrix.diagonal lam := by
    calc Vᵀ * (C4ᵀ * C4) * V = (Vᵀ * V) * Matrix.diagonal lam * (Vᵀ * V) := by
          rw [hspec]; simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal lam := by rw [hV_inv, Matrix.one_mul, Matrix.mul_one]
  have h4 : (4 : ℝ) • (Matrix.diagonal lam * Matrix.diagonal lam) = Matrix.diagonal lam := by
    calc (4 : ℝ) • (Matrix.diagonal lam * Matrix.diagonal lam)
        = (4 : ℝ) • ((Vᵀ * (C4ᵀ * C4) * V) * (Vᵀ * (C4ᵀ * C4) * V)) := by rw [hdiag_lam]
      _ = (4 : ℝ) • (Vᵀ * ((C4ᵀ * C4) * ((V * Vᵀ) * (C4ᵀ * C4))) * V) := by
            simp only [Matrix.mul_assoc]
      _ = Vᵀ * ((4 : ℝ) • ((C4ᵀ * C4) * (C4ᵀ * C4))) * V := by
            rw [hVVt, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul]
      _ = Matrix.diagonal lam := by rw [hidem, hdiag_lam]
  have hlam_idem : ∀ j : Fin 4, 4 * (lam j) ^ 2 = lam j := fun j => by
    have h1 := congrFun (congrFun h4 j) j
    simpa [Matrix.diagonal_apply, sq] using h1
  have hsqrt_lam : ∀ j : Fin 4, Real.sqrt (lam j) = 2 * lam j := fun j => by
    have hj := hlam_idem j
    have hfac : lam j * (4 * lam j - 1) = 0 := by nlinarith only [hj]
    rcases mul_eq_zero.mp hfac with h0 | h14
    · rw [h0, Real.sqrt_zero, mul_zero]
    · have hv : lam j = 1 / 4 := by linarith only [h14]
      rw [hv]
      have hsr : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
        rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      linarith only [hsr]
  have htr_lam : (∑ j : Fin 4, lam j) = 3 / 4 := by
    have htr1 : (C4ᵀ * C4).trace = ∑ j : Fin 4, lam j := by
      rw [hspec, Matrix.trace_mul_comm (V * Matrix.diagonal lam) Vᵀ, ← Matrix.mul_assoc,
        hV_inv, Matrix.one_mul, Matrix.trace_diagonal]
    rw [← htr1, hgram4]
    simp [Matrix.trace, Fin.sum_univ_four]
    norm_num
  have hnorm_val : nuclearNorm C4 = 3 / 2 := by
    unfold nuclearNorm
    change (∑ j : Fin 4, Real.sqrt (lam j)) = 3 / 2
    simp_rw [hsqrt_lam, ← Finset.mul_sum, htr_lam]
    norm_num
  have hnorm_sq : (nuclearNorm C4) ^ 2 = 9 / 4 := by rw [hnorm_val]; norm_num
  refine ⟨bellState_isQuantumState, pauliBasis4_isOrthonormalHermitianFamily,
    hnorm_sq, hrhs, by rw [hrhs, hnorm_sq]; norm_num, fun hsep => ?_⟩
  have hle := nuclearNorm_crossCovarianceMatrix_sq_le_of_isSeparableState
    (by norm_num) (by norm_num) bellState_isQuantumState hsep
    pauliBasis4_isOrthonormalHermitianFamily pauliBasis4_isOrthonormalHermitianFamily
  change (nuclearNorm C4) ^ 2 ≤ _ at hle
  rw [hnorm_sq, hrhs] at hle
  norm_num at hle

end TruthMines.AbsolutePPTSeparability
