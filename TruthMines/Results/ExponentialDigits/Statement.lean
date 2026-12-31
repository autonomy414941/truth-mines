module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import TruthMines.Core.Combinatorics.Words.SubwordComplexity
public import TruthMines.Core.NumberTheory.Transcendence.Basic
public import TruthMines.Core.NumberTheory.Transcendence.Fields.Disjoint
public import TruthMines.Results.MahlerPeriods.Statement

/-!
# Statement: Digit complexity and algebraic disjointness for exponentials of algebraic numbers

Specification for `exponentialExtension`, its `ProductField` property, linear disjointness
from `combinedField`, Lindemann–Weierstrass over `combinedField.acl`, and base-`b` digit
complexity and prefix-distance lower bounds (including for `e = Real.exp 1`).
-/

@[expose] public section
noncomputable section

namespace TruthMines.ExponentialDigits

open TruthMines.Core.NumberTheory.Transcendence

/-- Adjoin all exponentials of algebraic numbers to the algebraic numbers. -/
def exponentialExtension : IntermediateField qbar ℂ :=
  IntermediateField.adjoin qbar (Set.range fun a : qbar => Complex.exp (a : ℂ))

end TruthMines.ExponentialDigits

namespace TruthMines.Results.ExponentialDigits

open Filter
open TruthMines.Core.Combinatorics.Words
open TruthMines.Core.NumberTheory.Transcendence
open TruthMines.MahlerPeriods TruthMines.MahlerPeriods.Digits
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions (ProductField)
open TruthMines.ExponentialDigits

def Claim.product_field : Prop :=
  ProductField exponentialExtension

def Claim.exp_mem : Prop :=
  ∀ a : qbar, Complex.exp a ∈ exponentialExtension

def Claim.combined_disjoint : Prop :=
  combinedField.acl.LinearDisjoint exponentialExtension.acl

def Claim.lindemann_weierstrass_over_combined : Prop :=
  ∀ {I : Type} {a : I → qbar},
    LinearIndependent ℚ a →
    AlgebraicIndependent combinedField.acl (fun i => Complex.exp (a i))

def Claim.exponential_complexity_growth : Prop :=
  ∀ {b : ℕ} {x : ℝ}, 1 < b → Irrational x →
    IsAlgebraic exponentialExtension (x : ℂ) →
    Tendsto (fun n : ℕ => (complexity b x n : ℝ) / n) atTop atTop

def Claim.exponential_prefix_distance : Prop :=
  ∀ {b : ℕ} {x : ℝ}, 1 < b → Irrational x →
    IsAlgebraic exponentialExtension (x : ℂ) → ∀ (K : ℕ) (C : ℝ),
    ∀ᶠ N : ℕ in atTop, ∀ d : ℕ → ℤ, (∀ i < N, 0 ≤ d i ∧ d i < (b : ℤ)) →
      PrefixBound d N K → C * Real.log N < (Digits.distance b x d N : ℝ)

def Claim.e_complexity_growth : Prop :=
  ∀ {b : ℕ}, 1 < b →
    Tendsto (fun n : ℕ => (complexity b (Real.exp 1) n : ℝ) / n) atTop atTop

end TruthMines.Results.ExponentialDigits
