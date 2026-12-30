module

public import TruthMines.Core.NumberTheory.ContinuedFractions.Basic
public import TruthMines.Core.NumberTheory.Transcendence.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs

/-! # The field of bounded linear-complexity continued fractions -/

@[expose] public section
noncomputable section

namespace TruthMines.Core.NumberTheory.ContinuedFractions

open TruthMines.Core.NumberTheory.Transcendence

/-- Adjoin all regular continued fractions with bounded partial quotients
and linear factor complexity, with no restriction on the alphabet size
or the linear constant shared between different generators. -/
def fractionField : IntermediateField qbar ℂ :=
  IntermediateField.adjoin qbar {z | ∃ d b, Alphabet d b ∧ LinearComplexity d ∧ z = value d}

end TruthMines.Core.NumberTheory.ContinuedFractions
