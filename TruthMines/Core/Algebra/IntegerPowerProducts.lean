/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Finite sums of integer exponents in commutative groups. -/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Algebra

/-- The product of integer powers of one base is the power of the sum. -/
theorem zpow_sum_units {ι M : Type*} [CommGroup M] (s : Finset ι)
    (u : M) (f : ι → ℤ) : u ^ (∑ i ∈ s, f i) = ∏ i ∈ s, u ^ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => simp [ha, _root_.zpow_add, ih]

end TruthMines.Core.Algebra
