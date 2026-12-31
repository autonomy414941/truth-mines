module

public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import TruthMines.Core.NumberTheory.Transcendence.Basic
public import TruthMines.Core.NumberTheory.Transcendence.Curves.PeriodDefs
public import TruthMines.Core.NumberTheory.Transcendence.Fields.Disjoint
public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions.Spec
public import TruthMines.Results.EFunctions.Statement
public import TruthMines.Core.NumberTheory.ContinuedFractions.Basic

/-!
# Statement: Algebraic independence for sparse continued fractions

Specification for `Grid`, `Sparse`, `DistinctTails`, and exact algebraic independence
criteria over `ℚ`, arbitrary `ProductField`s, `Curves.periodField.acl`, and
`EFunctions.eExtension.acl`.
-/

@[expose] public section
noncomputable section

namespace TruthMines.SparseFractions

open Filter TruthMines.Core.NumberTheory.ContinuedFractions

/-- Strictly increasing positions, with consecutive ratios tending to
infinity. The denominator is incremented so that position zero is allowed. -/
structure Grid (u : ℕ → ℕ) : Prop where
  strict : StrictMono u
  grows : ∀ C : ℕ, ∀ᶠ n in atTop, C * (u n + 1) ≤ u (n + 1)

/-- The digits are positive and bounded, with a constant background off the grid. -/
structure Sparse (u : ℕ → ℕ) (a : ℤ) (d : ℕ → ℤ) : Prop where
  bounded : ∃ b, Alphabet d b
  outside : ∀ k, k ∉ Set.range u → d k = a

/-- Every word differs infinitely often from the background and from every other word. -/
def DistinctTails {I : Type} (a : ℤ) (d : I → ℕ → ℤ) : Prop :=
  (∀ i, ∃ᶠ n in atTop, d i n ≠ a) ∧ (∀ i j, i ≠ j → ∃ᶠ n in atTop, d i n ≠ d j n)

end TruthMines.SparseFractions

namespace TruthMines.Results.SparseFractions

open TruthMines.Core.NumberTheory.Transcendence
open TruthMines.Core.NumberTheory.ContinuedFractions
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions (ProductField)
open TruthMines.SparseFractions

def Claim.independent_iff : Prop :=
  ∀ {I : Type} {a : ℤ} {u : ℕ → ℕ} {d : I → ℕ → ℤ},
    1 ≤ a → Grid u → (∀ i, Sparse u a (d i)) →
    (∀ n i j, d i n + d j n = 2 * a → d i n = d j n) →
    (AlgebraicIndependent ℚ (fun i => value (d i)) ↔ DistinctTails a d)

def Claim.one_iff : Prop :=
  ∀ {I : Type} {u : ℕ → ℕ} {d : I → ℕ → ℤ},
    Grid u → (∀ i, Sparse u 1 (d i)) →
    (AlgebraicIndependent ℚ (fun i => value (d i)) ↔ DistinctTails 1 d)

def Claim.over_of_linear : Prop :=
  ∀ {I : Type} {d : I → ℕ → ℤ} {K : IntermediateField qbar ℂ},
    ProductField K → (∀ i, ∃ b, Alphabet (d i) b) →
    (∀ i, TruthMines.Core.NumberTheory.ContinuedFractions.LinearComplexity (d i)) →
    (AlgebraicIndependent K.acl (fun i => (value (d i) : ℂ)) ↔
      AlgebraicIndependent ℚ (fun i => value (d i)))

def Claim.over_iff : Prop :=
  ∀ {I : Type} {a : ℤ} {u : ℕ → ℕ} {d : I → ℕ → ℤ} {K : IntermediateField qbar ℂ},
    ProductField K → 1 ≤ a → Grid u → (∀ i, Sparse u a (d i)) →
    (∀ n i j, d i n + d j n = 2 * a → d i n = d j n) →
    (AlgebraicIndependent K.acl (fun i => (value (d i) : ℂ)) ↔ DistinctTails a d)

def Claim.curve_iff : Prop :=
  ∀ {I : Type} {u : ℕ → ℕ} {d : I → ℕ → ℤ},
    Grid u → (∀ i, Sparse u 1 (d i)) →
    (AlgebraicIndependent Curves.periodField.acl (fun i => (value (d i) : ℂ)) ↔
      DistinctTails 1 d)

def Claim.e_iff : Prop :=
  ∀ {I : Type} {u : ℕ → ℕ} {d : I → ℕ → ℤ},
    Grid u → (∀ i, Sparse u 1 (d i)) →
    (AlgebraicIndependent TruthMines.EFunctions.eExtension.acl (fun i => (value (d i) : ℂ)) ↔
      DistinctTails 1 d)

end TruthMines.Results.SparseFractions
