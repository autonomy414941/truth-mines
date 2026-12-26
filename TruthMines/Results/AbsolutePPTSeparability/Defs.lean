module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Analysis.Complex.Basic
public import TruthMines.Results.AbsolutePPTSeparability.Statement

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

@[expose] public section

open scoped BigOperators Matrix ComplexOrder

namespace TruthMines.Results.AbsolutePPTSeparability

variable {ι α β : Type*}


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

end TruthMines.Results.AbsolutePPTSeparability
