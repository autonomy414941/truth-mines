/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.UnboundedAncillaMagicHamiltonians.Statement
import TruthMines.Results.UnboundedAncillaMagicHamiltonians.SingleQubitSharpThresholds

/-!
# Tactic-Free Entry Point for `TruthMines.Results.UnboundedAncillaMagicHamiltonians`

Connects the main specification theorems in `Statement.lean` to their machine-checked proofs in
`SingleQubitSharpThresholds.lean`, `ConvexAncillaSaturation.lean`, and
`ReverseMagicCczSeparation.lean`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.UnboundedAncillaMagicHamiltonians

theorem subspaceAncillaSaturationAndSharpThreshold :
    Claim.subspaceAncillaSaturationAndSharpThreshold :=
  prove_subspaceAncillaSaturationAndSharpThreshold

theorem unboundedAncillaMagicInjectionAndTwoWaySeparation :
    Claim.unboundedAncillaMagicInjectionAndTwoWaySeparation :=
  prove_unboundedAncillaMagicInjectionAndTwoWaySeparation unbounded_ancilla_psi2_upper_bound

end TruthMines.Results.UnboundedAncillaMagicHamiltonians
