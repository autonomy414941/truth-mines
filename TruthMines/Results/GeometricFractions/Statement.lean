module

public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import TruthMines.Core.NumberTheory.Transcendence.Basic
public import TruthMines.Core.NumberTheory.Transcendence.Curves.PeriodDefs
public import TruthMines.Core.NumberTheory.Transcendence.Fields.Disjoint
public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions.Spec
public import TruthMines.Results.EFunctions.Statement
public import TruthMines.Core.NumberTheory.ContinuedFractions.Basic
public import TruthMines.Results.SparseFractions.Statement

/-!
# Statement: Algebraic independence for geometrically spaced continued fractions

Specification for `gap`, `Spaced`, `Geometric`, `Syndetic`, `Separated`, `dyadic`,
`powerDigits`, and algebraic independence theorems over `ℚ`, `ProductField`s,
`Curves.periodField.acl`, and `EFunctions.eExtension.acl`.
-/

@[expose] public section
noncomputable section

namespace TruthMines.GeometricFractions

open TruthMines.Core.NumberTheory.ContinuedFractions TruthMines.SparseFractions

def gap (u : ℕ → ℕ) (n : ℕ) := u (n + 1) - u n

/-- A grid with all prefix lengths controlled by the following gaps. -/
structure Spaced (u : ℕ → ℕ) : Prop where
  strict : StrictMono u
  width : ∃ C : ℕ, ∀ n, u n + 1 ≤ C * gap u n

structure Geometric (u : ℕ → ℕ) : Prop where
  strict : StrictMono u
  ratios : ∃ B, ∀ n, ∃ q : ℕ, 2 ≤ q ∧ q ≤ B ∧ gap u (n + 1) = gap u n * q

/-- Every block of B+1 successive indices meets the predicate. -/
def Syndetic (P : ℕ → Prop) := ∃ B, ∀ n : ℕ, ∃ j : ℕ, j ≤ B ∧ P (n + j)

/-- Departures from the background and pairwise distinctions have
bounded gaps in grid indices. Bounds may depend on the pair. -/
structure Separated {I : Type} (u : ℕ → ℕ) (a : ℤ) (d : I → ℕ → ℤ) : Prop where
  active : ∀ i, Syndetic (fun n => d i (u n) ≠ a)
  separate : ∀ i k, i ≠ k → Syndetic (fun n => d i (u n) ≠ d k (u n))

def dyadic (n : ℕ) := 2 ^ n

open scoped Classical in
def powerDigits (i k : ℕ) : ℤ := if k ∈ Set.range dyadic then (i : ℤ) + 2 else 1

end TruthMines.GeometricFractions

namespace TruthMines.Results.GeometricFractions

open TruthMines.Core.NumberTheory.Transcendence
open TruthMines.Core.NumberTheory.ContinuedFractions TruthMines.SparseFractions
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions (ProductField)
open TruthMines.GeometricFractions

def Claim.independent : Prop :=
  ∀ {u : ℕ → ℕ} {a : ℤ} {I : Type} {d : I → ℕ → ℤ},
    1 ≤ a → Geometric u → (∀ i, Sparse u a (d i)) →
    (∀ n i, a ≤ d i (u n)) → Separated u a d →
    AlgebraicIndependent ℚ (fun i => value (d i))

def Claim.over : Prop :=
  ∀ {u : ℕ → ℕ} {a : ℤ} {I : Type} {d : I → ℕ → ℤ} {K : IntermediateField qbar ℂ},
    ProductField K → 1 ≤ a → Geometric u → (∀ i, Sparse u a (d i)) →
    (∀ n i, a ≤ d i (u n)) → Separated u a d →
    AlgebraicIndependent K.acl (fun i => (value (d i) : ℂ))

def Claim.one : Prop :=
  ∀ {u : ℕ → ℕ} {I : Type} {d : I → ℕ → ℤ},
    Geometric u → (∀ i, Sparse u 1 (d i)) → Separated u 1 d →
    AlgebraicIndependent ℚ (fun i => value (d i))

def Claim.curve : Prop :=
  ∀ {u : ℕ → ℕ} {I : Type} {d : I → ℕ → ℤ},
    Geometric u → (∀ i, Sparse u 1 (d i)) → Separated u 1 d →
    AlgebraicIndependent Curves.periodField.acl (fun i => (value (d i) : ℂ))

def Claim.e : Prop :=
  ∀ {u : ℕ → ℕ} {I : Type} {d : I → ℕ → ℤ},
    Geometric u → (∀ i, Sparse u 1 (d i)) → Separated u 1 d →
    AlgebraicIndependent TruthMines.EFunctions.eExtension.acl (fun i => (value (d i) : ℂ))

def Claim.powers : Prop :=
  ∀ {K : IntermediateField qbar ℂ}, ProductField K →
    AlgebraicIndependent K.acl (fun i : ℕ => (value (powerDigits i) : ℂ))

end TruthMines.Results.GeometricFractions
