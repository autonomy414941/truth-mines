module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import TruthMines.Core.NumberTheory.Transcendence.Basic
public import TruthMines.Core.NumberTheory.Transcendence.Fields.Disjoint
public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.Sequences

/-!
# Sampled products and coefficient fields

The previously used Archimedean product hypothesis for independent rational
sampling germs, and the field condition that transfers it across algebraic
extension. These are hypotheses, not unconditionally asserted product bounds.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions

open Filter TruthMines.Core.NumberTheory.Transcendence
open TruthMines.Core.Combinatorics.Words (Sampling along)
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables (atScale)

/-- Archimedean product lower bound along a free ultrafilter. -/
def ProductBound [Sampling] (L : Type) [Field L] [Algebra L ℂ] : Prop :=
  ∀ {ι : Type} [Fintype ι] {x : ι → ℕ → ℚ} {p : ℕ → ι → ℤ} {d : ℕ → ℤ},
    2 ≤ Fintype.card ι → LinearIndependent ℚ (atScale ∘ x) →
    (∀ᶠ n in along, d n ≠ 0 ∧ ∀ i, (p n i : ℚ) = d n * x i n) →
    ∀ A : Matrix ι ι ℂ, LinearIndependent ℂ A.row →
    (∀ i j, A i j ∈ Set.range (algebraMap L ℂ)) →
    ∀ᶠ n in along, 1 < (∏ i, ‖A.mulVec (fun j => (p n j : ℂ)) i‖) * ‖p n‖

/-- An algebraic extension of a subfield of the algebraic closure of
a field with the product estimate suffices. -/
def ProductField (K : IntermediateField qbar ℂ) : Prop :=
  ∃ E : IntermediateField ℚ ℂ, (∀ [Sampling], ProductBound E) ∧ K.restrictScalars ℚ ≤ E.acl

end TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions
