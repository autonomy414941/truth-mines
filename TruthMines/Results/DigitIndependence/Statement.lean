module

public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.NumberTheory.Transcendental.Liouville.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import TruthMines.Core.Combinatorics.Words.SubwordComplexity
public import TruthMines.Core.NumberTheory.Transcendence.Basic
public import TruthMines.Core.NumberTheory.Transcendence.Curves.PeriodDefs
public import TruthMines.Core.NumberTheory.Transcendence.Fields.Disjoint
public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions.Spec
public import TruthMines.Results.EFunctions.Statement
public import TruthMines.Results.IndependentBases.Statement

/-!
# Statement: Algebraic independence of low-complexity numbers in independent bases

Specification for `one_exception`, `over_other_bases`, `over_periods`, and `over_e_values`.
-/

@[expose] public section
noncomputable section

namespace TruthMines.DigitIndependence

open TruthMines.Core.Combinatorics.Words
open TruthMines.Core.NumberTheory.Transcendence
open TruthMines.IndependentBases

/-- The field obtained by adjoining the reals in S to K in the complex numbers. -/
abbrev generated (K : IntermediateField qbar ℂ) (S : Set ℝ) :=
  K.adjoinSet (Complex.ofReal '' S)

/-- All reals of linear complexity in any integer base multiplicatively
independent of every chosen base. -/
def otherBases {I : Type} (a : I → ℕ) : Set ℝ :=
  {y | ∃ b, 1 < b ∧ (∀ i, Independent (a i) b) ∧ ∃ k, LinearBound b y k}

end TruthMines.DigitIndependence

namespace TruthMines.Results.DigitIndependence

open Filter
open TruthMines.Core.Combinatorics.Words
open TruthMines.Core.NumberTheory.Transcendence
open TruthMines.IndependentBases
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions (ProductField)
open TruthMines.DigitIndependence

def Claim.one_exception : Prop :=
  ∀ {I : Type} {a : I → ℕ} {x : I → ℝ} {K : IntermediateField qbar ℂ},
    ProductField K → (∀ i, 1 < a i) →
    (Pairwise fun i j => Independent (a i) (a j)) → (∀ i, Irrational (x i)) →
    ∀ (j : I), (¬ Tendsto (fun n : ℕ => (complexity (a j) (x j) n : ℝ) / n) atTop atTop) →
    (∀ i, i ≠ j → ¬ Liouville (x i)) →
    (∀ i, i ≠ j → ∃ k, LinearBound (a i) (x i) k) →
    AlgebraicIndependent K (fun i => (x i : ℂ))

def Claim.over_other_bases : Prop :=
  ∀ {I : Type} {a : I → ℕ} {x : I → ℝ} {K : IntermediateField qbar ℂ},
    ProductField K → (∀ i, 1 < a i) →
    (Pairwise fun i j => Independent (a i) (a j)) → (∀ i, Irrational (x i)) →
    (∀ i, ¬ Liouville (x i)) → (∀ i, ∃ k, LinearBound (a i) (x i) k) →
    AlgebraicIndependent (generated K (otherBases a)) (fun i => (x i : ℂ))

def Claim.over_periods : Prop :=
  ∀ {I : Type} {a : I → ℕ} {x : I → ℝ},
    (∀ i, 1 < a i) → (Pairwise fun i j => Independent (a i) (a j)) →
    (∀ i, Irrational (x i)) → (∀ i, ¬ Liouville (x i)) →
    (∀ i, ∃ k, LinearBound (a i) (x i) k) →
    AlgebraicIndependent (generated Curves.periodField (otherBases a)) (fun i => (x i : ℂ))

def Claim.over_e_values : Prop :=
  ∀ {I : Type} {a : I → ℕ} {x : I → ℝ},
    (∀ i, 1 < a i) → (Pairwise fun i j => Independent (a i) (a j)) →
    (∀ i, Irrational (x i)) → (∀ i, ¬ Liouville (x i)) →
    (∀ i, ∃ k, LinearBound (a i) (x i) k) →
    AlgebraicIndependent (generated TruthMines.EFunctions.eExtension (otherBases a))
      (fun i => (x i : ℂ))

end TruthMines.Results.DigitIndependence
