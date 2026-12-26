module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TruthMines.Core.InformationTheory.Quantum.DensityAndPartialTrace

/-!
# Statements for Absolutely PPT Quantum States

Defines bipartite quantum states (`IsQuantumState`), partial transpose (`partialTransposeB`,
`IsPPT`), global unitary conjugation (`unitaryConj`), absolute PPT states (`IsAbsolutelyPPT`),
the `n ⊗ n` swap operator and Werner state (`swapMatrix`, `wernerState`), Kronecker products
(`kron`), Hilbert–Schmidt orthonormal Hermitian observable families (`IsOrthonormalHermitianFamily`),
cross-covariance matrices (`crossCovarianceMatrix`), and the real trace/nuclear norm (`nuclearNorm`),
together with the four settled headline claims.
-/

set_option autoImplicit false

@[expose] public section

open scoped BigOperators Matrix ComplexOrder
open TruthMines.Core.InformationTheory.Quantum

namespace TruthMines.Results.AbsolutePPTSeparability

section BipartiteDefs

variable {ι α β : Type*}

/-- A matrix `ρ` is a normalized quantum state (density matrix) if `ρ ≥ 0` and `tr ρ = 1`. -/
def IsQuantumState [Fintype ι] (ρ : Matrix ι ι ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- Partial transpose `ρ^{Γ_B}` on the second subsystem `β`:
`(partialTransposeB ρ) (i₁, j₁) (i₂, j₂) = ρ (i₁, j₂) (i₂, j₁)`. -/
def partialTransposeB (ρ : Matrix (α × β) (α × β) ℂ) : Matrix (α × β) (α × β) ℂ :=
  Matrix.of fun p q => ρ (p.1, q.2) (q.1, p.2)

/-- A bipartite Hermitian operator has positive partial transpose (PPT) if `ρ^{Γ_B}` is positive
semidefinite. -/
def IsPPT (ρ : Matrix (α × β) (α × β) ℂ) : Prop :=
  (partialTransposeB ρ).PosSemidef

/-- Unitary (or general matrix) conjugation `U * ρ * Uᴴ`. -/
def unitaryConj [Fintype ι] (U ρ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  U * ρ * Uᴴ

/-- A bipartite quantum state `ρ` is **absolutely PPT** (`ρ ∈ APPT`) if `U ρ Uᴴ` is PPT for every
global unitary `U ∈ U(α × β)`. -/
def IsAbsolutelyPPT [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (ρ : Matrix (α × β) (α × β) ℂ) : Prop :=
  IsQuantumState ρ ∧
    ∀ U ∈ Matrix.unitaryGroup (α × β) ℂ, IsPPT (unitaryConj U ρ)

end BipartiteDefs

/-- Bipartite swap (flip) operator `S` on `ℂ^n ⊗ ℂ^n`: `S |i, j⟩ = |j, i⟩`, i.e.,
`swapMatrix n (i, j) (k, l) = δ_{i, l} δ_{j, k}`. -/
def swapMatrix (n : ℕ) : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ :=
  Matrix.of fun p q => if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0

/-- `n ⊗ n` Werner state `ρ_W(n, α) = (n^2 - n α)⁻¹ • (1 - α • S)` (`arXiv:1405.5853v3`,
Section 6.1, Theorem 5). -/
noncomputable def wernerState (n : ℕ) (α : ℝ) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ :=
  ((((n : ℝ) ^ 2 - (n : ℝ) * α)⁻¹ : ℝ) : ℂ) •
    ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) - (α : ℂ) • swapMatrix n)

/-- Kronecker tensor product `A ⊗ B` on `Matrix (α × β) (α × β) ℂ`. -/
def kron {α β : Type*} (A : Matrix α α ℂ) (B : Matrix β β ℂ) :
    Matrix (α × β) (α × β) ℂ :=
  Matrix.of fun p q => A p.1 q.1 * B p.2 q.2

/-- A family of matrices `A : κ → Matrix α α ℂ` is a Hilbert–Schmidt orthonormal Hermitian
observable family if every `A k` is Hermitian and `Tr(A_k A_l) = δ_{k, l}`. -/
def IsOrthonormalHermitianFamily {α κ : Type*} [Fintype α] [DecidableEq κ]
    (A : κ → Matrix α α ℂ) : Prop :=
  (∀ k : κ, (A k).IsHermitian) ∧
    ∀ k l : κ, (A k * A l).trace = if k = l then 1 else 0

/-- Real cross-covariance matrix `C(ρ, A, B)_{i, j} = Re Tr(ρ (A_i ⊗ B_j)) -
Re Tr(ρ_A A_i) · Re Tr(ρ_B B_j)` (Gittsovich et al., *Phys. Rev. A* 78, 052319 (2008), Def. II.2). -/
def crossCovarianceMatrix {α β κA κB : Type*} [Fintype α] [Fintype β]
    (ρ : Matrix (α × β) (α × β) ℂ)
    (A : κA → Matrix α α ℂ) (B : κB → Matrix β β ℂ) : Matrix κA κB ℝ :=
  Matrix.of fun i j =>
    (ρ * kron (A i) (B j)).trace.re -
      (partialTraceRight ρ * A i).trace.re * (partialTraceLeft ρ * B j).trace.re

theorem gram_isHermitian {κA κB : Type*} [Fintype κA]
    (C : Matrix κA κB ℝ) : (Cᵀ * C).IsHermitian := by
  ext j₁ j₂
  simp [Matrix.mul_apply, mul_comm]

/-- Trace (nuclear / Schatten-1) norm `‖C‖_Tr = Tr √(Cᵀ C) = ∑_j √(λ_j(Cᵀ C))` of a real matrix
`C : Matrix κA κB ℝ`. -/
noncomputable def nuclearNorm {κA κB : Type*} [Fintype κA] [Fintype κB] [DecidableEq κB]
    (C : Matrix κA κB ℝ) : ℝ :=
  ∑ j : κB, Real.sqrt ((gram_isHermitian C).eigenvalues j)

/-- **Arunachalam–Johnston–Russo All-Dimension Werner State APPT Characterization (2015, §6.1)**:
For every local dimension `n ≥ 2` and every `α : ℝ`, the `n ⊗ n` Werner operator
`wernerState n α = (n^2 - n α)⁻¹ • (1 - α • swapMatrix n)` is absolutely PPT if and only if
`-1 / (n - 1) ≤ α ≤ 1 / n`. -/
def Claim.allDimensionWernerStatesAPPTCharacterization : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ α : ℝ,
    IsAbsolutelyPPT (wernerState n α) ↔ -1 / ((n : ℝ) - 1) ≤ α ∧ α ≤ 1 / (n : ℝ)

/-- **All-Dimension Trace-Norm Covariance Matrix Criterion Non-Detection on APPT States**
(partial progress on Arunachalam–Johnston–Russo 2015, §7, `arXiv:1405.5853v3`, for the trace-norm
consequence in Gittsovich–Gühne–Hyllus–Eisert 2008, `arXiv:0803.0757v3`, Proposition IV.2, Eq. (42)):
For every pair of local dimensions `m, n ≥ 2`, every absolutely PPT state `ρ` on `ℂ^m ⊗ ℂ^n`,
and all finite Hilbert–Schmidt orthonormal Hermitian observable families
`A : κA → Matrix (Fin m) (Fin m) ℂ` and `B : κB → Matrix (Fin n) (Fin n) ℂ`,
`‖C(ρ, A, B)‖_Tr^2 ≤ (1 - Tr(ρ_A^2)) (1 - Tr(ρ_B^2))`. -/
def Claim.allDimensionTraceNormCovarianceMatrixAPPTNonDetection.{u, v} : Prop :=
  ∀ {κA : Type u} {κB : Type v} [Fintype κA] [DecidableEq κA] [Fintype κB] [DecidableEq κB]
    {m n : ℕ}, 2 ≤ m → 2 ≤ n →
    ∀ {ρ : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ},
      IsAbsolutelyPPT ρ →
      ∀ {A : κA → Matrix (Fin m) (Fin m) ℂ} {B : κB → Matrix (Fin n) (Fin n) ℂ},
        IsOrthonormalHermitianFamily A → IsOrthonormalHermitianFamily B →
        (nuclearNorm (crossCovarianceMatrix ρ A B)) ^ 2 ≤
          (1 - (partialTraceRight ρ * partialTraceRight ρ).trace.re) *
            (1 - (partialTraceLeft ρ * partialTraceLeft ρ).trace.re)

/-- Explicit non-vacuity witness at the lower APPT boundary `α = -1 / (n - 1)` strictly outside the
previously proved `[-1 / n, 1 / n]` absolutely separable interval for every `n ≥ 3`. -/
def Claim.wernerStateLowerBoundaryIsAbsolutelyPPT : Prop :=
  ∀ {n : ℕ}, 3 ≤ n →
    IsAbsolutelyPPT (wernerState n (-1 / ((n : ℝ) - 1))) ∧
      -1 / ((n : ℝ) - 1) < -1 / (n : ℝ)

/-- Explicit non-vacuity witness combining an APPT state strictly outside the known absolutely
separable Werner interval (`wernerState n (-1 / (n - 1))` for `n ≥ 3`) with unconditional
satisfaction of the Gittsovich–Gühne–Hyllus–Eisert trace-norm Covariance Matrix Criterion across all
orthonormal Hermitian observable families. -/
def Claim.wernerStateLowerBoundarySatisfiesCovarianceMatrixCriterion.{u, v} : Prop :=
  ∀ {κA : Type u} {κB : Type v} [Fintype κA] [DecidableEq κA] [Fintype κB] [DecidableEq κB]
    {n : ℕ}, 3 ≤ n →
    ∀ {A : κA → Matrix (Fin n) (Fin n) ℂ} {B : κB → Matrix (Fin n) (Fin n) ℂ},
      IsOrthonormalHermitianFamily A → IsOrthonormalHermitianFamily B →
      let ρ := wernerState n (-1 / ((n : ℝ) - 1))
      IsAbsolutelyPPT ρ ∧
        (nuclearNorm (crossCovarianceMatrix ρ A B)) ^ 2 ≤
          (1 - (partialTraceRight ρ * partialTraceRight ρ).trace.re) *
            (1 - (partialTraceLeft ρ * partialTraceLeft ρ).trace.re)

end TruthMines.Results.AbsolutePPTSeparability
