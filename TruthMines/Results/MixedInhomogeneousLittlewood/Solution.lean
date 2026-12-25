/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.MixedInhomogeneousLittlewood.Statement
import TruthMines.Results.MixedInhomogeneousLittlewood.DisproofAndSharpConstant

set_option autoImplicit false

namespace TruthMines.Results.MixedInhomogeneousLittlewood

public theorem chowJonesMixedInhomogeneousLittlewoodDisproof :
    Claim.chowJonesMixedInhomogeneousLittlewoodDisproof :=
  ⟨chow_jones_conjecture_3_1_false_unit_dividing_primitives,
    chow_jones_conjecture_3_1_false_mathlib_primitives⟩

public theorem mixedInhomogeneousLittlewoodSharpSupremum :
    Claim.mixedInhomogeneousLittlewoodSharpSupremum :=
  mixed_inhomogeneous_sharp_supremum_one_fourth

end TruthMines.Results.MixedInhomogeneousLittlewood
