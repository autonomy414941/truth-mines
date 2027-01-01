module

public import Mathlib.Order.SymmDiff
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import TruthMines.Core.NumberTheory.Transcendence.Basic
public import TruthMines.Core.NumberTheory.Transcendence.Curves.PeriodDefs
public import TruthMines.Core.NumberTheory.Transcendence.Fields.Disjoint
public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions.Spec
public import TruthMines.Results.EFunctions.Statement
public import TruthMines.Core.NumberTheory.ContinuedFractions.Basic
public import TruthMines.Results.SparseFractions.Statement
public import TruthMines.Results.GeometricFractions.Statement

/-!
# Statement: Algebraic independence for binary continued fractions on doubling grids

Specification for `Doubling`, `Binary`, `digits`, and exact algebraic independence
criteria over `ℚ`, arbitrary `ProductField`s, `Curves.periodField.acl`, and
`EFunctions.eExtension.acl`.
-/

@[expose] public section
noncomputable section

namespace TruthMines.DyadicFractions

open TruthMines.GeometricFractions

structure Doubling (u : ℕ → ℕ) : Prop where
  strict : StrictMono u
  double : ∀ n, gap u (n + 1) = gap u n * 2

/-- Each column may be any subset of the index set, including the empty set. -/
def Binary {I : Type} (u : ℕ → ℕ) (a b : ℤ) (d : I → ℕ → ℤ) :=
  ∀ n i, d i (u n) = a ∨ d i (u n) = b

open scoped Classical in
def digits (b : ℤ) (S : Set ℕ) (k : ℕ) : ℤ :=
  if k ∈ dyadic '' S then b else 1

end TruthMines.DyadicFractions

namespace TruthMines.Results.DyadicFractions

open scoped symmDiff
open TruthMines.Core.NumberTheory.Transcendence
open TruthMines.Core.NumberTheory.ContinuedFractions TruthMines.SparseFractions
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions (ProductField)
open TruthMines.DyadicFractions

def Claim.independent_iff : Prop :=
  ∀ {a b : ℤ} {I : Type} {u : ℕ → ℕ} {d : I → ℕ → ℤ},
    1 ≤ a → a < b → 2 * (b - a) ^ 2 ≠ a ^ 2 + 4 →
    Doubling u → (∀ i, Sparse u a (d i)) → Binary u a b d →
    (AlgebraicIndependent ℚ (fun i => value (d i)) ↔ DistinctTails a d)

def Claim.over_iff : Prop :=
  ∀ {a b : ℤ} {I : Type} {u : ℕ → ℕ} {d : I → ℕ → ℤ} {K : IntermediateField qbar ℂ},
    ProductField K → 1 ≤ a → a < b → 2 * (b - a) ^ 2 ≠ a ^ 2 + 4 →
    Doubling u → (∀ i, Sparse u a (d i)) → Binary u a b d →
    (AlgebraicIndependent K.acl (fun i => (value (d i) : ℂ)) ↔ DistinctTails a d)

def Claim.rational_iff : Prop :=
  ∀ {b : ℤ} {I : Type}, 1 < b → ∀ (S : I → Set ℕ),
    (AlgebraicIndependent ℚ (fun i => value (digits b (S i))) ↔
      (∀ i, (S i).Infinite) ∧ (∀ i j, i ≠ j → (S i ∆ S j).Infinite))

def Claim.powers_iff : Prop :=
  ∀ {b : ℤ} {I : Type} {K : IntermediateField qbar ℂ}, ProductField K →
    1 < b → ∀ (S : I → Set ℕ),
    (AlgebraicIndependent K.acl (fun i => (value (digits b (S i)) : ℂ)) ↔
      (∀ i, (S i).Infinite) ∧ (∀ i j, i ≠ j → (S i ∆ S j).Infinite))

def Claim.curve_iff : Prop :=
  ∀ {b : ℤ} {I : Type}, 1 < b → ∀ (S : I → Set ℕ),
    (AlgebraicIndependent Curves.periodField.acl (fun i => (value (digits b (S i)) : ℂ)) ↔
      (∀ i, (S i).Infinite) ∧ (∀ i j, i ≠ j → (S i ∆ S j).Infinite))

def Claim.e_iff : Prop :=
  ∀ {b : ℤ} {I : Type}, 1 < b → ∀ (S : I → Set ℕ),
    (AlgebraicIndependent TruthMines.EFunctions.eExtension.acl (fun i => (value (digits b (S i)) : ℂ)) ↔
      (∀ i, (S i).Infinite) ∧ (∀ i j, i ≠ j → (S i ∆ S j).Infinite))

end TruthMines.Results.DyadicFractions
