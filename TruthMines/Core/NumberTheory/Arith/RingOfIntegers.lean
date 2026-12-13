-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Modified for Truth Mines to use the shared number-field arithmetic API.
module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.FieldTheory.Galois.Basic

/-! # Relative automorphisms on rings of integers -/

public section

namespace TruthMines.Core.NumberTheory.Arith

open NumberField

instance {K L : Type*} [Field K] [Field L] [Algebra K L] :
    SMulCommClass Gal(L/K) (𝓞 K) (𝓞 L) where
  smul_comm g a x := by
    simp only [Algebra.smul_def]
    apply RingOfIntegers.coe_injective
    change g (algebraMap K L (a : K) * (x : L)) =
      algebraMap K L (a : K) * g (x : L)
    rw [map_mul, AlgEquiv.commutes]

end TruthMines.Core.NumberTheory.Arith
