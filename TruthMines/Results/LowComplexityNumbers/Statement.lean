module

public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import TruthMines.Core.Combinatorics.Words.SubwordComplexity
public import TruthMines.Core.NumberTheory.Transcendence.Basic
public import TruthMines.Core.NumberTheory.Transcendence.Curves.PeriodDefs
public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions.Spec
public import TruthMines.Results.EFunctions.Statement
public import TruthMines.Results.IndependentBases.Statement

/-!
# Statement: Joint algebraic independence for arbitrary irrational low-complexity expansions

Specification for `joint`, `over_product_field`, `over_periods`, and `over_e_values`.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Results.LowComplexityNumbers

open TruthMines.Core.Combinatorics.Words
open TruthMines.Core.NumberTheory.Transcendence
open TruthMines.IndependentBases
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions (ProductField)

def Claim.joint : Prop :=
  ∀ {I : Type} {a : I → ℕ} {x : I → ℝ},
    (∀ i, 1 < a i) → (Pairwise fun i j => Independent (a i) (a j)) →
    (∀ i, Irrational (x i)) → (∀ i, ∃ k, LinearBound (a i) (x i) k) →
    AlgebraicIndependent ℚ x

def Claim.over_product_field : Prop :=
  ∀ {I : Type} {a : I → ℕ} {x : I → ℝ} {K : IntermediateField qbar ℂ},
    ProductField K → (∀ i, 1 < a i) →
    (Pairwise fun i j => Independent (a i) (a j)) →
    (∀ i, Irrational (x i)) → (∀ i, ∃ k, LinearBound (a i) (x i) k) →
    AlgebraicIndependent K (fun i => (x i : ℂ))

def Claim.over_periods : Prop :=
  ∀ {I : Type} {a : I → ℕ} {x : I → ℝ},
    (∀ i, 1 < a i) → (Pairwise fun i j => Independent (a i) (a j)) →
    (∀ i, Irrational (x i)) → (∀ i, ∃ k, LinearBound (a i) (x i) k) →
    AlgebraicIndependent Curves.periodField (fun i => (x i : ℂ))

def Claim.over_e_values : Prop :=
  ∀ {I : Type} {a : I → ℕ} {x : I → ℝ},
    (∀ i, 1 < a i) → (Pairwise fun i j => Independent (a i) (a j)) →
    (∀ i, Irrational (x i)) → (∀ i, ∃ k, LinearBound (a i) (x i) k) →
    AlgebraicIndependent TruthMines.EFunctions.eExtension (fun i => (x i : ℂ))

end TruthMines.Results.LowComplexityNumbers
