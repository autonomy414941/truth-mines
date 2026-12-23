/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.LocalGL
public import TruthMines.Core.LinearAlgebra.GeneralLinear.Unitriangular

/-!
# Integral Weyl representatives at a finite place

Use the existing universe-polymorphic `GeneralLinear.Gn.perm`; this module only
relates it to the integer subgroup in the local and adelic interfaces.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic

open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Arith

variable {n : ℕ}

theorem perm_mem_integralSubgroup {F : Type*} [Field F]
    (O : Subring F) (w : Equiv.Perm (Fin n)) :
    Gn.perm F w ∈ integralSubgroup n O :=
  ⟨Gn.perm O w, Gn.map_perm O.subtype w⟩

theorem perm_mem_finitePlaceIntegralSubgroup
    {K : Type*} [Field K] [NumberField K] (v : FinPlace K) (w : Equiv.Perm (Fin n)) :
    Gn.perm (Place.fin v).Completion w ∈ finitePlaceIntegralSubgroup n v :=
  perm_mem_integralSubgroup (Place.fin v).subring w

end TruthMines.Core.NumberTheory.Automorphic
