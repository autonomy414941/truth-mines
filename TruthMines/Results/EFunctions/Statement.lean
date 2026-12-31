module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
public import TruthMines.Core.Combinatorics.Words.SubwordComplexity
public import TruthMines.Core.NumberTheory.Transcendence.Basic
public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Geometry.Local
public import TruthMines.Core.NumberTheory.Transcendence.Fields.Disjoint
public import TruthMines.Core.NumberTheory.Transcendence.Shared.RationalIntegers
public import TruthMines.Results.MahlerPeriods.Statement

/-!
# Statement: The Subspace Theorem for values of strict E-functions

Specification for the Archimedean Subspace Theorem for `eField`, the `IntegerProduct`
and `ProductField` interfaces for `eExtension`, linear disjointness from `combinedField`,
digit complexity and prefix-distance bounds, and Bessel digit complexity growth.
-/

@[expose] public section
noncomputable section

namespace TruthMines.EFunctions

open PowerSeries Module Finset NumberField
open scoped Nat Polynomial
open TruthMines.Core.NumberTheory.Transcendence
open TruthMines.Core.NumberTheory.Transcendence.Shared.RationalIntegers (integers)

abbrev Poly := ℚ[X]

abbrev Series := PowerSeries ℚ

def jet (n : ℕ) : Series →ₗ[ℚ] ℚ := (n ! : ℚ) • coeff n

def Clears (d n : ℕ) (a : Series) : Prop :=
  ∀ i ≤ n, (d : ℚ) * jet i a ∈ integers

/-- The arithmetic conditions on an E-function in the strict sense. -/
structure Height (a : Series) (H : ℝ) : Prop where
  one : 1 ≤ H
  norm : ∀ n : ℕ, ‖jet n a‖ ≤ H ^ (n + 1)
  den : ∀ n : ℕ, ∃ d : ℕ, 0 < d ∧ (d : ℝ) ≤ H ^ (n + 1) ∧ Clears d n a

def Arithmetic (a : Series) : Prop := ∃ H, Height a H

/-- A nontrivial homogeneous linear differential equation over ℚ[z]. -/
def Holonomic (f : Series) : Prop :=
  ∃ (n : ℕ) (p : Poly) (q : Fin n → Poly), p ≠ 0 ∧
    p • derivative^[n] f = ∑ i, q i • derivative^[i.val] f

/-- A strict E-function with rational Taylor coefficients. -/
def IsEFunction (f : Series) : Prop := Arithmetic f ∧ Holonomic f

def value (a : Series) : ℂ := ∑' n : ℕ, (↑(coeff n a) : ℂ)

/-- Values at 1 of all strict E-functions with rational Taylor coefficients. -/
def eValues : Set ℂ := {z | ∃ f, IsEFunction f ∧ value f = z}

/-- Arbitrary rational expressions in E-values. -/
def eField : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ eValues

/-- Adjoin all rational Taylor E-values to the algebraic numbers. -/
def eExtension : IntermediateField qbar ℂ := IntermediateField.adjoin qbar eValues

def DFinite {K : Type} [Field K] (f : PowerSeries K) : Prop :=
  ∃ (n : ℕ) (p : Polynomial K) (q : Fin n → Polynomial K), p ≠ 0 ∧
    p • derivative^[n] f = ∑ i, q i • derivative^[i.val] f

def jets {K : Type} [Field K] (n : ℕ) (f : PowerSeries K) : K :=
  (n ! : K) * coeff n f

/-- The arithmetic conditions for strict E-functions over a number field. -/
def EArithmetic {K : Type} [Field K] [NumberField K] (f : PowerSeries K) : Prop :=
  ∃ H : ℝ, 1 ≤ H ∧ (∀ n : ℕ, ∀ σ : K →ₐ[ℚ] ℂ, ‖σ (jets n f)‖ ≤ H ^ (n + 1)) ∧
    ∀ n : ℕ, ∃ d : ℕ, 0 < d ∧ (d : ℝ) ≤ H ^ (n + 1) ∧
      ∀ i ≤ n, IsIntegral ℤ ((d : K) * jets i f)

/-- A strict E-function over a number field, with arbitrary singularities. -/
def IsStrict {K : Type} [Field K] [NumberField K] (f : PowerSeries K) : Prop :=
  EArithmetic f ∧ DFinite f

def evalAt {K : Type} [Field K] [NumberField K] (σ : K →ₐ[ℚ] ℂ) (f : PowerSeries K) (a : K) :=
  ∑' n : ℕ, σ (coeff n f) * (σ a) ^ n

end TruthMines.EFunctions

namespace TruthMines.Results.EFunctions

open Matrix Filter
open scoped Nat
open TruthMines.Core.Combinatorics.Words
open TruthMines.Core.NumberTheory.Transcendence
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods
open TruthMines.MahlerPeriods TruthMines.MahlerPeriods.Digits
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions (ProductField)
open TruthMines.EFunctions

def Claim.subspace_theorem : Prop :=
  ∀ {ι : Type} [Fintype ι] {M : Matrix ι ι ℂ},
    2 ≤ Fintype.card ι → LinearIndependent ℂ M.row →
    (∀ i j, M i j ∈ eField) → ∀ {ε : ℝ}, 0 < ε →
    ∃ W : Finset (Submodule ℚ (ι → ℚ)), (∀ w ∈ W, w ≠ ⊤) ∧
      ∀ x : ι → ℤ, x ≠ 0 → (∏ i, ‖(M *ᵥ fun j => x j) i‖) ≤ ‖x‖ ^ (-ε) →
        ∃ w ∈ W, (fun j => (x j : ℚ)) ∈ w

def Claim.integerProduct : Prop :=
  IntegerProduct ∅ eField (P := fun _ => ℚ) (fun _ => ⊥)

def Claim.product_field : Prop :=
  ProductField eExtension

def Claim.combined_disjoint : Prop :=
  combinedField.acl.LinearDisjoint eExtension.acl

def Claim.complexity_growth : Prop :=
  ∀ {b : ℕ} {x : ℝ}, 1 < b → Irrational x →
    IsAlgebraic eExtension (x : ℂ) →
    Tendsto (fun n : ℕ => (complexity b x n : ℝ) / n) atTop atTop

def Claim.prefix_distance : Prop :=
  ∀ {b : ℕ} {x : ℝ}, 1 < b → Irrational x →
    IsAlgebraic eExtension (x : ℂ) → ∀ (K : ℕ) (C : ℝ),
    ∀ᶠ N : ℕ in atTop, ∀ d : ℕ → ℤ, (∀ i < N, 0 ≤ d i ∧ d i < (b : ℤ)) →
      PrefixBound d N K → C * Real.log N < (Digits.distance b x d N : ℝ)

def Claim.bessel_digit_growth : Prop :=
  ∀ {b : ℕ}, 1 < b →
    Tendsto (fun m : ℕ => (complexity b (∑' n, 1 / ((n ! : ℝ) ^ 2)) m : ℝ) / m)
      atTop atTop

end TruthMines.Results.EFunctions
