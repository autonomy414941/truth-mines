/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.HamiltonianDilutionImpossibility.Statement
import TruthMines.Results.HamiltonianDilutionImpossibility.MultiScaleSelection

/-!
# Solution: Impossibility of Constant-Unfaithfulness Quantum Hamiltonian Dilution
-/

namespace TruthMines.Results.HamiltonianDilutionImpossibility

public theorem impossibility_of_constant_unfaithfulness_quantum_dilution :
    Claim.impossibility_of_constant_unfaithfulness_quantum_dilution :=
  main_dilution_impossibility

end TruthMines.Results.HamiltonianDilutionImpossibility
