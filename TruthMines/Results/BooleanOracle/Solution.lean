-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.BooleanOracle.Statement
import TruthMines.Results.BooleanOracle.World

/-!
# Proofs for the Boolean-Closure Oracle Separation
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.BooleanOracle

public theorem world : Claim.world :=
  Oracle.Stack.world_aux

public theorem quantum_world : Claim.quantum_world :=
  Oracle.Stack.quantum_world_aux

end TruthMines.Results.BooleanOracle
