import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.Complex.Basic

/-!
# Bipartite Quantum States, Partial Transpose, and Absolute PPT Definitions

Foundational definitions for bipartite quantum systems `ℂ^m ⊗ ℂ^n` represented as
`Matrix (α × β) (α × β) ℂ`:

- `IsQuantumState ρ`: positive semidefinite unit-trace density matrices (`ρ.PosSemidef ∧ ρ.trace = 1`).
- `partialTransposeB ρ` and `IsPPT ρ`: partial transpose on the second subsystem (`ρ^{Γ_B} ≥ 0`).
- `unitaryConj U ρ` and `IsAbsolutelyPPT ρ`: positive partial transpose preserved under every global
  unitary conjugation `U ρ Uᴴ` (`U ∈ unitaryGroup (α × β) ℂ`).
-/

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder

namespace TruthMines.AbsolutePPTSeparability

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

@[simp]
theorem partialTransposeB_apply (ρ : Matrix (α × β) (α × β) ℂ) (p q : α × β) :
    partialTransposeB ρ p q = ρ (p.1, q.2) (q.1, p.2) := rfl

theorem partialTransposeB_add (A B : Matrix (α × β) (α × β) ℂ) :
    partialTransposeB (A + B) = partialTransposeB A + partialTransposeB B := by
  ext p q
  rfl

theorem partialTransposeB_sub (A B : Matrix (α × β) (α × β) ℂ) :
    partialTransposeB (A - B) = partialTransposeB A - partialTransposeB B := by
  ext p q
  rfl

theorem partialTransposeB_smul (c : ℂ) (A : Matrix (α × β) (α × β) ℂ) :
    partialTransposeB (c • A) = c • partialTransposeB A := by
  ext p q
  rfl

end TruthMines.AbsolutePPTSeparability
