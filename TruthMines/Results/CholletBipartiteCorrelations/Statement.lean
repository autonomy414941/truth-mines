module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TruthMines.Core.LinearAlgebra.Permanent
public import TruthMines.Results.CholletBipartiteCorrelations.Statement.Fischer

/-!
# Statements for Bipartite Self-Conjugate Permanent Inequalities

Defines the off-diagonal support graph `supportGraph`, diagonal normalization
`diagonalNormalization`, `2 × 2` correlation blocks `unitModulusBlock`, direct-sum equality
configurations `IsDirectSumOfUnitAndTwoByTwoBlocks`, and the symmetric edge gap `symEdgeGap`,
together with the settled bipartite self-conjugate permanent claims.
-/

set_option autoImplicit false

@[expose] public section

open scoped BigOperators Matrix ComplexOrder

namespace TruthMines.Results.CholletBipartiteCorrelations

/-- The off-diagonal support graph of a square complex matrix `A`. For Hermitian matrices,
`Adj u v ↔ u ≠ v ∧ A u v ≠ 0`. -/
def supportGraph {ι : Type*} (A : Matrix ι ι ℂ) : SimpleGraph ι where
  Adj u v := u ≠ v ∧ (A u v ≠ 0 ∨ A v u ≠ 0)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The diagonal normalization `c_{uv} = a_{uv} / √(a_{uu} a_{vv})` of a complex matrix `A`,
using the real parts of the diagonal entries. -/
noncomputable def diagonalNormalization {ι : Type*} (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun u v =>
    A u v / ((Real.sqrt (A u u).re * Real.sqrt (A v v).re : ℝ) : ℂ)

/-- The `2 × 2` correlation block `!![1, ω; star ω, 1]`. -/
def unitModulusBlock (ω : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, ω; star ω, 1]

/-- A matrix `C` is permutationally equivalent to a direct sum of `2 × 2` unit-modulus correlation
blocks `!![1, ω_r; star ω_r, 1]` (`‖ω_r‖ = 1`) and `1 × 1` blocks `[1]`. -/
def IsDirectSumOfUnitAndTwoByTwoBlocks {ι : Type*} (C : Matrix ι ι ℂ) : Prop :=
  ∃ (k ℓ : ℕ) (ω : Fin k → ℂ) (e : (Fin 2 × Fin k) ⊕ Fin ℓ ≃ ι),
    (∀ r, ‖ω r‖ = 1) ∧
    C.submatrix e e =
      Matrix.fromBlocks (Matrix.blockDiagonal (fun r => unitModulusBlock (ω r))) 0 0 1

/-- Symmetric edge weight `‖C u v‖² (1 - ‖C u v‖²)` on unordered pairs. -/
noncomputable def symEdgeGap {ι : Type*} (C : Matrix ι ι ℂ) : Sym2 ι → ℝ :=
  Sym2.lift ⟨fun u v =>
      (‖C u v‖ ^ 2 * (1 - ‖C u v‖ ^ 2) + ‖C v u‖ ^ 2 * (1 - ‖C v u‖ ^ 2)) / 2,
    fun _ _ => by ring⟩

/-! ## Claims -/

/-- **Strong Self-Conjugate Permanent Inequality, Quantitative Logarithmic Gap, and Equality
Classification for Bipartite PSD Supports** (instantiated on `Fin n`). -/
def Claim.strongSelfConjugatePermanentBipartite : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ),
    A.PosSemidef →
    (supportGraph A).IsBipartite →
    ((A ⊙ A.map star).permanent ≤ A.permanent * ∏ i, A i i) ∧
    ((∃ u, A u u = 0) →
      (A ⊙ A.map star).permanent = 0 ∧ A.permanent * ∏ i, A i i = 0) ∧
    ((∀ u, A u u ≠ 0) →
      let C := diagonalNormalization A
      letI := Classical.decRel (supportGraph A).Adj
      (1 / 648 : ℝ) * ∑ ed ∈ (supportGraph A).edgeFinset, symEdgeGap C ed ≤
        Real.log (C.permanent.re / (C ⊙ C.map star).permanent.re)) ∧
    ((∀ u, A u u ≠ 0) →
      ((A ⊙ A.map star).permanent = A.permanent * ∏ i, A i i ↔
        IsDirectSumOfUnitAndTwoByTwoBlocks (diagonalNormalization A)))

/-- **Ordinary Self-Conjugate Chollet Permanent Bound for Bipartite PSD Supports** (`Fin n`). -/
def Claim.cholletSelfConjugatePermanentBipartite : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ),
    A.PosSemidef →
    (supportGraph A).IsBipartite →
    (A ⊙ A.map star).permanent ≤ A.permanent * (A.map star).permanent

/-- Universe-polymorphic strong self-conjugate permanent inequality for bipartite PSD matrices. -/
def Claim.strong_self_conjugate_permanent_ineq.{u} : Prop :=
  ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ},
    A.PosSemidef →
    (supportGraph A).IsBipartite →
    (A ⊙ A.map star).permanent ≤ A.permanent * ∏ i : ι, A i i

/-- Universe-polymorphic zero-diagonal vanishing for PSD matrices. -/
def Claim.strong_self_conjugate_permanent_zero_of_diag_zero.{u} : Prop :=
  ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ},
    A.PosSemidef →
    (∃ u : ι, A u u = 0) →
    (A ⊙ A.map star).permanent = 0 ∧ A.permanent * ∏ i : ι, A i i = 0

/-- Universe-polymorphic quantitative logarithmic edge gap for bipartite PSD matrices. -/
def Claim.bipartite_correlation_log_gap.{u} : Prop :=
  ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ},
    A.PosSemidef →
    (supportGraph A).IsBipartite →
    (∀ u : ι, A u u ≠ 0) →
    let C := diagonalNormalization A
    letI := Classical.decRel (supportGraph A).Adj
    (1 / 648 : ℝ) * ∑ ed ∈ (supportGraph A).edgeFinset, symEdgeGap C ed ≤
      Real.log (C.permanent.re / (C ⊙ C.map star).permanent.re)

/-- Universe-polymorphic equality classification for the strong self-conjugate permanent bound. -/
def Claim.strong_self_conjugate_permanent_eq_iff.{u} : Prop :=
  ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ},
    A.PosSemidef →
    (supportGraph A).IsBipartite →
    (∀ u : ι, A u u ≠ 0) →
    ((A ⊙ A.map star).permanent = A.permanent * ∏ i : ι, A i i ↔
      IsDirectSumOfUnitAndTwoByTwoBlocks (diagonalNormalization A))

/-- Universe-polymorphic ordinary self-conjugate Chollet bound for bipartite PSD matrices. -/
def Claim.chollet_self_conjugate_permanent_ineq.{u} : Prop :=
  ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ},
    A.PosSemidef →
    (supportGraph A).IsBipartite →
    (A ⊙ A.map star).permanent ≤ A.permanent * (A.map star).permanent

end TruthMines.Results.CholletBipartiteCorrelations
