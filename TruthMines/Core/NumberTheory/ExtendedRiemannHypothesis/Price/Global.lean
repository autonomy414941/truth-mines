-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
module

public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Price.ProductFormula
import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Price.Descent
import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Price.Height.Close
import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Price.Envelope.Close


namespace TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis

/-- Arithmetic tensor price input over a single number field
in ℂ containing i. -/
public theorem Price.localProductFormula : Price.LocalProductFormula :=
  Envelope.localProductFormula_of_height Price.Height.exists_price

/-- Arithmetic price comparison (`r:input`, finite form).
Build **one** price on the algebraic closure (even, any given
algebraic extension) of ℚ, providing the product formula estimate for
all number fields in it and all nonzero placed integral tensors. -/
public theorem ColdPrice.exists_pf (A : Type)
    [Field A] [CharZero A] [Algebra.IsAlgebraic ℚ A] :
    ∃ H : ColdPrice A, H.ProductFormula :=
  Price.localProductFormula.global

end TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis
