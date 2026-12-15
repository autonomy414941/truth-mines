import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.Complex.Basic

/-!
# Bipartite Quantum States, Partial Transpose, and Absolute PPT Definitions

Foundational definitions for bipartite quantum systems `ℂ^m ⊗ ℂ^n` represented as
`Matrix (α × β) (α × β) ℂ`:

- `projVec v`: rank-one outer product `|v⟩⟨v| = vecMulVec v (star v)`.
- `IsQuantumState ρ`: positive semidefinite unit-trace density matrices (`ρ.PosSemidef ∧ ρ.trace = 1`).
- `partialTransposeB ρ` and `IsPPT ρ`: partial transpose on the second subsystem (`ρ^{Γ_B} ≥ 0`).
- `unitaryConj U ρ` and `IsAbsolutelyPPT ρ`: positive partial transpose preserved under every global
  unitary conjugation `U ρ Uᴴ` (`U ∈ unitaryGroup (α × β) ℂ`).
- `maximallyMixedState` and `maximallyMixedState_isAbsolutelyPPT`: non-vacuity across all nonempty
  finite bipartite dimensions.
-/

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder

namespace TruthMines.AbsolutePPTSeparability

section Definitions

variable {ι α β : Type*}

/-- Self-adjoint rank-one operator `|v⟩⟨v| = vecMulVec v (star v)` of a vector `v : ι → ℂ`. -/
def projVec (v : ι → ℂ) : Matrix ι ι ℂ :=
  Matrix.vecMulVec v (star v)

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

end Definitions

section BasicProperties

variable {ι α β : Type*}

@[simp]
theorem projVec_apply (v : ι → ℂ) (p q : ι) :
    projVec v p q = v p * star (v q) := rfl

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

/-- Every rank-one self-outer-product `projVec v = |v⟩⟨v|` is positive semidefinite. -/
theorem projVec_posSemidef [Fintype ι] (v : ι → ℂ) : (projVec v).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · ext p q
    simp [projVec, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
  · have hquad : star x ⬝ᵥ (projVec v).mulVec x =
        star (∑ p : ι, star (v p) * x p) * (∑ p : ι, star (v p) * x p) := by
      calc star x ⬝ᵥ (projVec v).mulVec x
          = ∑ p : ι, star (x p) * ∑ q : ι, (v p * star (v q)) * x q := rfl
        _ = ∑ p : ι, ∑ q : ι, (v p * star (x p)) * (star (v q) * x q) := by
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ => by ring
        _ = (∑ p : ι, v p * star (x p)) * (∑ q : ι, star (v q) * x q) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun p _ => by rw [Finset.mul_sum]
        _ = star (∑ p : ι, star (v p) * x p) * (∑ p : ι, star (v p) * x p) := by
            congr 1
            rw [star_sum]
            refine Finset.sum_congr rfl fun p _ => by simp [mul_comm]
    rw [hquad]
    exact star_mul_self_nonneg _

end BasicProperties

section NonVacuity

variable (α β : Type*) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- The maximally mixed bipartite state `(card (α × β))⁻¹ • 1`. -/
noncomputable def maximallyMixedState : Matrix (α × β) (α × β) ℂ :=
  (((Fintype.card (α × β) : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix (α × β) (α × β) ℂ)

/-- **Non-vacuity**: on every nonempty finite bipartite system, `maximallyMixedState α β` is
absolutely PPT. -/
theorem maximallyMixedState_isAbsolutelyPPT [Nonempty α] [Nonempty β] :
    IsAbsolutelyPPT (maximallyMixedState α β) := by
  have hcard_pos : (0 : ℝ) < (Fintype.card (α × β) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := α × β)
  have hinv : (0 : ℂ) ≤ (((Fintype.card (α × β) : ℝ)⁻¹ : ℝ) : ℂ) := by
    exact_mod_cast inv_nonneg.mpr hcard_pos.le
  refine ⟨⟨Matrix.PosSemidef.one.smul hinv, ?_⟩, fun U hU => ?_⟩
  · unfold maximallyMixedState
    rw [Matrix.trace_smul, Matrix.trace_one]
    have hne : (Fintype.card (α × β) : ℂ) ≠ 0 := by exact_mod_cast hcard_pos.ne'
    push_cast
    exact inv_mul_cancel₀ hne
  · have hUU : U * Uᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp hU)
    have hconj : unitaryConj U (maximallyMixedState α β) = maximallyMixedState α β := by
      unfold unitaryConj maximallyMixedState
      rw [Matrix.mul_smul, Matrix.smul_mul, mul_one, hUU]
    have hPT_one : partialTransposeB (1 : Matrix (α × β) (α × β) ℂ) = 1 := by
      ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
      by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂ <;>
        simp [partialTransposeB, Matrix.one_apply, Prod.mk.injEq, hi, hj, eq_comm]
    unfold IsPPT
    rw [hconj]
    unfold maximallyMixedState
    rw [partialTransposeB_smul, hPT_one]
    exact Matrix.PosSemidef.one.smul hinv

end NonVacuity

end TruthMines.AbsolutePPTSeparability
