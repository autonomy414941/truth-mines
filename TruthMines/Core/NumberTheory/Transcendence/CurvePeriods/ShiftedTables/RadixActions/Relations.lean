module

public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions.Disjoint
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
public import TruthMines.Core.FieldTheory.LinearDisjointIndependence
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Algebraic independence over periods

The monomials in an algebraically independent family are linearly
independent. They belong to the same field as the family, so we can
apply the transfer theorem to the whole collection of monomials.
-/

public section
noncomputable section

namespace TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions

open TruthMines.Core.Combinatorics.Words (Sampling)

open Core.NumberTheory.Transcendence MvPolynomial

variable {I : Type} {y : I → ℂ}

variable [Sampling]

theorem period_algebraicIndependent (h : ∀ i, y i ∈ approximationField)
    (hy : AlgebraicIndependent qbar y) : AlgebraicIndependent Curves.periodField y :=
  TruthMines.Core.FieldTheory.algebraicIndependent_of_disjoint approximationField_linearDisjoint h hy

theorem period_transcendental {z : ℂ} (h : z ∈ approximationField)
    (hz : Transcendental qbar z) : Transcendental Curves.periodField z := by
  rw [← algebraicIndependent_unique_type_iff (x := fun _ : Unit => z)] at hz ⊢
  exact period_algebraicIndependent (fun _ => h) hz

end TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions
