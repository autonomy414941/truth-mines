module

public import TruthMines.Results.LatticeSpectralCondition.Statement
import TruthMines.Results.LatticeSpectralCondition.Dimensions
import TruthMines.Results.LatticeSpectralCondition.Observables
import TruthMines.Results.LatticeSpectralCondition.Scaling
import TruthMines.Results.LatticeSpectralCondition.Wilson.Dispersion

/-!
# Proofs for Fixed-Spacing Lattice Spectral Condition
-/

set_option autoImplicit false

namespace TruthMines.Results.LatticeSpectralCondition

public theorem spectral_condition_le_three : Claim.spectral_condition_le_three :=
  @TruthMines.LatticeSpectralCondition.spectral_condition_le_three

public theorem spectral_condition : Claim.spectral_condition :=
  @TruthMines.LatticeSpectralCondition.Reflection.spectral_condition

public theorem scaling_bound : Claim.scaling_bound :=
  @TruthMines.LatticeSpectralCondition.scaling_bound

public theorem scaled_two_point_spectral_condition : Claim.scaled_two_point_spectral_condition :=
  @TruthMines.LatticeSpectralCondition.scaled_two_point_spectral_condition

public theorem wilson_physical_dispersion : Claim.wilson_physical_dispersion :=
  @TruthMines.LatticeSpectralCondition.Wilson.physical_dispersion

public theorem wilson_strong_coupling_dispersion : Claim.wilson_strong_coupling_dispersion :=
  @TruthMines.LatticeSpectralCondition.Wilson.strong_coupling_dispersion

end TruthMines.Results.LatticeSpectralCondition
