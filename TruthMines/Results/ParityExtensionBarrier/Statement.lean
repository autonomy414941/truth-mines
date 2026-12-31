module
public import TruthMines.Results.ParityExtensionBarrier.Statement.Selection

/-! # An exponential dimension obstruction to parity extensions

All statements concern finite dimensional spaces and exact tests.
The constants are independent of the number and dimension of auxiliary registers. -/

@[expose] public section

open scoped Matrix InnerProductSpace
open Finset

namespace TruthMines.Results.ParityExtensionBarrier
noncomputable section

open Module

def Claim.scaling : Prop :=
  ∀ (I : Type) [Fintype I] (M : I → I → ℝ),
    (∀ i j, 0 ≤ M i j) → (∀ i, 0 < M i i) → ∀ a : ℝ, 1 < a →
    ∃ r c : I → ℝ, (∀ i, 0 < r i) ∧ (∀ j, 0 < c j) ∧
      (∀ i, ∑ j, r i * M i j * c j = 1) ∧ (∀ j, ∑ i, r i * M i j * c j ≤ a)

def Claim.support : Prop :=
  ∀ (n : ℕ) (F : Type) [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
    (v : Label n → F) (f : Label n → F →ₗ[ℝ] ℝ),
    matchesPattern (fun s t => f t (v s)) → 2^n ≤ (finrank ℝ F)^2

def Claim.selective : Prop :=
  ∀ (n : ℕ) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (F : Type) [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
    (T : F →ₗ[ℝ] E →ₗ[ℝ] E) (V : Label n → E), 0 < finrank ℝ F →
    LinearIndependent ℝ V → ParityExtensionBarrier.selective T V → 2^n ≤ 4 * (finrank ℝ F)^4

def Claim.simultaneous : Prop :=
  ∀ (n : ℕ) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (F : Type) [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
    (T : F →ₗ[ℝ] E →ₗ[ℝ] E) (V : Label n → E), 0 < finrank ℝ F →
    LinearIndependent ℝ V → ParityExtensionBarrier.simultaneous T V → 2^n ≤ 2 * (finrank ℝ F)^2

/-- A spurious zero against a legal auxiliary witness. Only the rejecting
sector needs a lower bound of zero. -/
def Claim.zero : Prop :=
  ∀ (n : ℕ) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (F : Type) [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
    (T : F →ₗ[ℝ] E →ₗ[ℝ] E) (V : Label n → E) (C : Label n → Set F),
    0 < finrank ℝ F → 4 * (finrank ℝ F)^4 < 2^n → LinearIndependent ℝ V →
    (∀ s, ∀ y ∈ sector V s 1, ∃ a ∈ C s, T a y = 0) →
    (∀ s, ∀ a ∈ C s, ∀ x ∈ sector V s (-1), 0 ≤ ⟪x, T a x⟫_ℝ) →
    ∃ s, ∃ a ∈ C s, ∃ x ∈ sector V s (-1), x ≠ 0 ∧ ⟪x, T a x⟫_ℝ = 0

/-- Parameter check for at most 256 data qubits with at most three data
qubits per term. The bound uses a redundant list of Pauli words. -/
def Claim.example_size : Prop := 4 * ((1+3*256)^3 : ℕ)^4 < 2^128

end
end TruthMines.Results.ParityExtensionBarrier
