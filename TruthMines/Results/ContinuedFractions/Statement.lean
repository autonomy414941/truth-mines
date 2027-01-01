module

public import TruthMines.Core.NumberTheory.ContinuedFractions.FractionField
public import TruthMines.Core.NumberTheory.Transcendence.Curves.PeriodDefs
public import TruthMines.Core.NumberTheory.Transcendence.Fields.Disjoint
public import TruthMines.Results.MahlerPeriods.Statement
public import TruthMines.Results.EFunctions.Statement

/-!
# Statement: Superlinear complexity and linear disjointness for continued fractions

Specification for superlinear factor complexity of regular continued fractions with
bounded partial quotients over `ProductField`s (including curve periods and strict
E-values), transcendence of linear-complexity and automatic continued fractions, and
linear disjointness of `fractionField ⊔ combinedField`.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Results.ContinuedFractions

open Filter Core.Combinatorics.Words Core.NumberTheory.Transcendence
open TruthMines.MahlerPeriods TruthMines.Core.NumberTheory.ContinuedFractions
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions (ProductField)

def Claim.complexity_growth : Prop :=
  ∀ {b : ℕ} {d : ℕ → ℤ} {K : IntermediateField qbar ℂ},
    ProductField K → Alphabet d b → ¬ UltimatelyPeriodic d →
    IsAlgebraic K (value d : ℂ) →
    Tendsto (fun n : ℕ => (words d n : ℝ) / n) atTop atTop

def Claim.curve_complexity : Prop :=
  ∀ {b : ℕ} {d : ℕ → ℤ},
    Alphabet d b → ¬ UltimatelyPeriodic d →
    IsAlgebraic Curves.periodField (value d : ℂ) →
    Tendsto (fun n : ℕ => (words d n : ℝ) / n) atTop atTop

def Claim.e_complexity : Prop :=
  ∀ {b : ℕ} {d : ℕ → ℤ},
    Alphabet d b → ¬ UltimatelyPeriodic d →
    IsAlgebraic TruthMines.EFunctions.eExtension (value d : ℂ) →
    Tendsto (fun n : ℕ => (words d n : ℝ) / n) atTop atTop

def Claim.transcendental : Prop :=
  ∀ {b : ℕ} {d : ℕ → ℤ} {K : IntermediateField qbar ℂ},
    ProductField K → Alphabet d b → ¬ UltimatelyPeriodic d →
    LinearComplexity d → Transcendental K (value d : ℂ)

def Claim.automatic : Prop :=
  ∀ {q : ℕ} {d : ℕ → ℤ},
    1 < q → (∀ i, 1 ≤ d i) → IsAutomatic q d → ¬ UltimatelyPeriodic d →
    Transcendental Curves.periodField (value d : ℂ) ∧
    Transcendental TruthMines.EFunctions.eExtension (value d : ℂ)

def Claim.disjoint : Prop :=
  ∀ {K : IntermediateField qbar ℂ}, ProductField K →
    (fractionField ⊔ combinedField).acl.LinearDisjoint K.acl

def Claim.curve_disjoint : Prop :=
  (fractionField ⊔ combinedField).acl.LinearDisjoint Curves.periodField.acl

def Claim.e_disjoint : Prop :=
  (fractionField ⊔ combinedField).acl.LinearDisjoint TruthMines.EFunctions.eExtension.acl

def Claim.algebraic_of_not_growth : Prop :=
  ∀ {K : IntermediateField qbar ℂ}, ProductField K →
    ∀ {d : ℕ → ℤ} {b : ℕ}, Alphabet d b →
    IsAlgebraic K (value d : ℂ) →
    ¬ Tendsto (fun n : ℕ => (words d n : ℝ) / n) atTop atTop →
    (value d : ℂ) ∈ qbar

end TruthMines.Results.ContinuedFractions
