module

public import TruthMines.Results.IsingGap.Statement
import TruthMines.Results.IsingGap.Monotonicity
import TruthMines.Results.IsingGap.DegreeTwoMono

/-!
# Proofs for Coupling Monotonicity of the Ising Heat-Bath Spectral Gap
-/

namespace TruthMines.Results.IsingGap

public theorem gap_drop.{u} : Claim.gap_drop.{u} :=
  @gap_drop_aux.{u}

public theorem gap_antitone.{u} : Claim.gap_antitone.{u} :=
  @gap_antitone_aux.{u}

public theorem gap_strictAnti.{u} : Claim.gap_strictAnti.{u} :=
  @gap_strictAnti_aux.{u}

public theorem gap_antitone_maxDegTwo.{u} : Claim.gap_antitone_maxDegTwo.{u} :=
  @gap_antitone_maxDegTwo_aux.{u}

end TruthMines.Results.IsingGap
