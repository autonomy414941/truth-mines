-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
module

public import Mathlib.Logic.Equiv.Prod

/-! # Swapping the last two coordinates of a triple -/

@[expose] public section

namespace TruthMines.Core.NumberTheory.Transcendence

variable (A B C : Type*)

/-- Flip the last two coordinates. -/
def prodRightComm : (A × B) × C ≃ (A × C) × B :=
  (Equiv.prodAssoc ..).trans
    ((Equiv.prodCongr (.refl _) (Equiv.prodComm ..)).trans (Equiv.prodAssoc ..).symm)

lemma prodRightComm_symm : (prodRightComm A B C).symm = prodRightComm A C B := rfl

lemma prodRightComm_apply (x : (A × B) × C) :
    prodRightComm A B C x = ((x.1.1, x.2), x.1.2) := rfl

end TruthMines.Core.NumberTheory.Transcendence
