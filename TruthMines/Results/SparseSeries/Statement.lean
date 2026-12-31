module

public import Mathlib.Data.Set.Card
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import TruthMines.Core.NumberTheory.Transcendence.Basic
public import TruthMines.Core.NumberTheory.Transcendence.Curves.PeriodDefs
public import TruthMines.Core.NumberTheory.Transcendence.Fields.Disjoint
public import TruthMines.Results.MahlerPeriods.Statement
public import TruthMines.Results.EFunctions.Statement
public import TruthMines.Core.NumberTheory.ContinuedFractions.FractionField
public import TruthMines.Results.LacunarySeries.Statement

/-!
# Statement: Linear disjointness for sparse algebraic series

Specification for `Sparse`, `weight`, `mon`, `degrees`, `entry`, `value`, `IsValue`,
`sparseField`, `jointField`, and linear disjointness of `jointField.acl` from
`ProductField`s, `Curves.periodField.acl`, and `EFunctions.eExtension.acl`.
-/

@[expose] public section
noncomputable section

namespace TruthMines.SparseSeries

open Filter
open TruthMines.Core.NumberTheory.Transcendence
open TruthMines.MahlerPeriods TruthMines.Core.NumberTheory.ContinuedFractions
open TruthMines.LacunarySeries (Small)

/-- The number of terms below degree X is O(log X). -/
structure Sparse (d : ℕ → ℕ) : Prop where
  grows : Tendsto d atTop atTop
  count : ∃ R : ℝ, 0 ≤ R ∧ ∀ᶠ t : ℕ in atTop,
    (({k | d k < 2 ^ t} : Set ℕ).ncard : ℝ) ≤ R * t

def weight {I : Type} [Fintype I] (v : I → ℕ) := ∑ i, v i

def mon {K I : Type} [Field K] [Fintype I] (α : I → K) (u : I → ℕ) : K := ∏ i, α i ^ u i

def degrees {I : Type} [Fintype I] (u : ℕ → I → ℕ) (k : ℕ) := weight (u k)

def entry {K I : Type} [Field K] [Fintype I]
    (α : I → K) (u : ℕ → I → ℕ) (c : ℕ → K) (k : ℕ) := c k * mon α (u k)

def value {K I : Type} [Field K] [NumberField K] [Fintype I]
    (σ : K →ₐ[ℚ] ℂ) (α : I → K) (u : ℕ → I → ℕ) (c : ℕ → K) :=
  ∑' k, σ (entry α u c k)

/-- A value of a multivariate sparse algebraic series with logarithmic
counting in total degree and sublinear coefficient heights. -/
def IsValue (z : ℂ) : Prop :=
  ∃ (K I : Type) (_ : Field K) (_ : NumberField K) (_ : Fintype I)
    (σ : K →ₐ[ℚ] ℂ) (α : I → K) (u : ℕ → I → ℕ) (c : ℕ → K),
    (∀ i, ‖σ (α i)‖ < 1) ∧ Sparse (degrees u) ∧ Small (degrees u) c ∧ z = value σ α u c

def sparseField : IntermediateField qbar ℂ :=
  IntermediateField.adjoin qbar {z | IsValue z}

/-- Adjoin the series together with all the generators from the
continued fraction and Mahler disjointness theorem. -/
def jointField := sparseField ⊔ (fractionField ⊔ combinedField)

end TruthMines.SparseSeries

namespace TruthMines.Results.SparseSeries

open TruthMines.Core.NumberTheory.Transcendence
open TruthMines.MahlerPeriods
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions (ProductField)
open TruthMines.SparseSeries

def Claim.disjoint : Prop :=
  ∀ {E : IntermediateField qbar ℂ}, ProductField E →
    jointField.acl.LinearDisjoint E.acl

def Claim.curve_disjoint : Prop :=
  jointField.acl.LinearDisjoint Curves.periodField.acl

def Claim.e_disjoint : Prop :=
  jointField.acl.LinearDisjoint TruthMines.EFunctions.eExtension.acl

end TruthMines.Results.SparseSeries
