-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Modified for Truth Mines. Extract IsEval, using the existing local penalty and step.
module

public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import TruthMines.Core.NumberTheory.Arith.AlgHeight.Defs
public import TruthMines.Core.NumberTheory.Arith.Place.Defs
public import TruthMines.Core.NumberTheory.Vojta.Geometry.LogDifferential.Basic

public import TruthMines.Core.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Ramification

/-! # Specialization along an ultrafilter -/

@[expose] public section
noncomputable section

namespace TruthMines.Core.NumberTheory.Vojta.Geometry.ArithmeticJacobian

open Module Filter TruthMines.Core.NumberTheory.Arith

structure IsEval {ι K : Type} {F : ι → Type} [Field K] [∀ i, Field (F i)]
    (u : Ultrafilter ι) (eval : K → ∀ i, F i) : Prop where
  zero : ∀ᶠ i in u, eval 0 i = 0
  one : ∀ᶠ i in u, eval 1 i = 1
  add (x y : K) : ∀ᶠ i in u, eval (x + y) i = eval x i + eval y i
  mul (x y : K) : ∀ᶠ i in u, eval (x * y) i = eval x i * eval y i

end TruthMines.Core.NumberTheory.Vojta.Geometry.ArithmeticJacobian
