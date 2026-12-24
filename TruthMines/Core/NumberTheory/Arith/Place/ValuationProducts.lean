/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Arith.Place.Relative

/-! Finite products for the canonical discrete valuation at a finite place. -/

@[expose] public section

open scoped BigOperators

namespace TruthMines.Core.NumberTheory.Arith.FinPlace

variable {K ι : Type*} [Field K] [NumberField K]

/-- The normalized order takes a finite product of units to the sum of their orders. -/
theorem ord_prod (v : FinPlace K) (s : Finset ι) (f : ι → (Place.fin v).Completionˣ) :
    v.ord (∏ i ∈ s, f i) = ∑ i ∈ s, v.ord (f i) :=
  (congrArg Multiplicative.toAdd (map_prod v.ordHom f s)).trans (toAdd_prod s _)

end TruthMines.Core.NumberTheory.Arith.FinPlace
