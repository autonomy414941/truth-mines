module

public import TruthMines.Core.OperatorTheory.CoupledBlocks.Tower
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Claims for Halmos's All-Powers Invariant Subspace Problem and Tcaciuc's Question 1

Declares the five headline claims of `TruthMines.Results.PowerTransitiveOperators` directly in
terms of Mathlib primitives and `TruthMines.Core.OperatorTheory.CoupledBlocks.ℓ2`.
-/

@[expose] public section

open Filter Topology
open scoped ENNReal
open TruthMines.Core.OperatorTheory.CoupledBlocks

namespace TruthMines.Results.PowerTransitiveOperators

/-- **Theorem 1 (Halmos's All-Powers Invariant Subspace Problem with Arbitrary All-`k` Power Decay
on `ℓ²(ℕ, ℂ)`)**. -/
def Claim.halmos_all_powers_isp_with_arbitrary_decay_l2 : Prop :=
  ∀ (φ : ℕ → ℝ), (∀ k : ℕ, 0 < φ k) →
    ∃ T : ℓ2 →L[ℂ] ℓ2,
      ‖T‖ ≤ 1 ∧
      (∀ k : ℕ, 1 ≤ k → ‖T ^ k‖ ≤ (φ k) ^ k) ∧
      (∀ m : ℕ, 1 ≤ m → ∀ M : Submodule ℂ ℓ2,
        IsClosed (M : Set ℓ2) → (∀ x ∈ M, (T ^ m) x ∈ M) → M = ⊥ ∨ M = ⊤)

/-- Explicit non-vacuity witness: `ℓ²(ℕ, ℂ)` admits bounded rank-one operators. -/
def Claim.exists_rank_one_operator_l2 : Prop :=
  ∃ F : ℓ2 →L[ℂ] ℓ2, Module.finrank ℂ (LinearMap.range F.toLinearMap) = 1

/-- **Theorem 2 (Unified All-Powers Super-Quasinilpotent Operator & Negative Resolution of
Tcaciuc's Question 1 on `ℓ²(ℕ, ℂ)`)**. -/
def Claim.all_powers_tcaciuc_counterexample_l2 : Prop :=
  ∃ T : ℓ2 →L[ℂ] ℓ2,
    ‖T‖ ≤ 1 ∧
    (∀ k : ℕ, 1 ≤ k → ‖T ^ k‖ ≤ ((((k : ℝ) + 1) ^ 2)⁻¹) ^ k) ∧
    ∀ m : ℕ, 1 ≤ m →
      (∀ M : Submodule ℂ ℓ2,
        IsClosed (M : Set ℓ2) → (∀ x ∈ M, (T ^ m) x ∈ M) → M = ⊥ ∨ M = ⊤) ∧
      (∀ C : ℝ, 0 < C → ∃ M : ℝ, 0 < M ∧
        ∀ n : ℕ, ‖(T ^ m) ^ n‖ ≤ M * (C ^ n / (n.factorial : ℝ))) ∧
      Tendsto (fun k : ℕ => (k : ℝ) * ‖(T ^ m) ^ k‖ ^ ((1 : ℝ) / (k : ℝ))) atTop (𝓝 0) ∧
      spectrum ℂ (T ^ m) = {0} ∧
      spectralRadius ℂ (T ^ m) = 0 ∧
      ∀ F : ℓ2 →L[ℂ] ℓ2,
        Module.finrank ℂ (LinearMap.range F.toLinearMap) = 1 →
          (∀ α : ℂ, α ≠ 0 →
            ({μ : ℂ | μ ≠ 0 ∧ ∃ v : ℓ2, v ≠ 0 ∧ (T ^ m + α • F) v = μ • v}).Infinite ∧
            (spectrum ℂ (T ^ m + α • F) \ {0}).Infinite ∧
            0 < spectralRadius ℂ (T ^ m + α • F)) ∧
          {α : ℂ | spectralRadius ℂ (T ^ m + α • F) ≤ spectralRadius ℂ (T ^ m)} = {0}

/-- **Theorem 3 (Separable Infinite-Dimensional Hilbert-Space Formulation)**. -/
def Claim.exists_separable_hilbert_all_powers_tcaciuc : Prop :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H),
    TopologicalSpace.SeparableSpace H ∧
    ¬ FiniteDimensional ℂ H ∧
    ∃ T : H →L[ℂ] H,
      ‖T‖ ≤ 1 ∧
      ∀ m : ℕ, 1 ≤ m →
        (∀ M : Submodule ℂ H,
          IsClosed (M : Set H) → (∀ x ∈ M, (T ^ m) x ∈ M) → M = ⊥ ∨ M = ⊤) ∧
        spectrum ℂ (T ^ m) = {0} ∧
        spectralRadius ℂ (T ^ m) = 0 ∧
        ∀ F : H →L[ℂ] H,
          Module.finrank ℂ (LinearMap.range F.toLinearMap) = 1 →
            ∀ α : ℂ, α ≠ 0 →
              ({μ : ℂ | μ ≠ 0 ∧ ∃ v : H, v ≠ 0 ∧ (T ^ m + α • F) v = μ • v}).Infinite ∧
              0 < spectralRadius ℂ (T ^ m + α • F)

/-- **Corollary (Direct Negation of Tcaciuc's 2019 Question 1 on `ℓ²(ℕ, ℂ)`)**. -/
def Claim.not_tcaciuc_question_one_l2 : Prop :=
  ¬ (∀ Q : ℓ2 →L[ℂ] ℓ2,
      spectrum ℂ Q = {0} →
      ∃ F : ℓ2 →L[ℂ] ℓ2,
        Module.finrank ℂ (LinearMap.range F.toLinearMap) = 1 ∧
        (spectrum ℂ (Q + F) = {0} ∨ spectralRadius ℂ (Q + F) = 0))

end TruthMines.Results.PowerTransitiveOperators
