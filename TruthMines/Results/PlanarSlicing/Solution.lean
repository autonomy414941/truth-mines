module

public import TruthMines.Results.PlanarSlicing.Statement
import TruthMines.Results.PlanarSlicing.Endpoint
import TruthMines.Results.PlanarSlicing.Modular
import TruthMines.Results.PlanarSlicing.Luxemburg
import TruthMines.Results.PlanarSlicing.Powers

/-!
# Proofs for Planar Sliced Wasserstein Critical Endpoint Bounds
-/

namespace TruthMines.Results.PlanarSlicing

public theorem endpoint : Claim.endpoint :=
  fun μ ν _ _ => endpoint_proof μ ν

public theorem modular : Claim.modular :=
  fun μ ν _ _ hh => modular_proof μ ν hh

public theorem logarithmic_endpoint : Claim.logarithmic_endpoint :=
  fun μ ν _ _ => logarithmic_endpoint_proof μ ν

public theorem logTransport_le_power : Claim.logTransport_le_power :=
  fun μ ν _ _ hq => logTransport_le_power_proof μ ν hq

public theorem power_endpoint : Claim.power_endpoint :=
  fun μ ν _ _ hq => power_endpoint_proof μ ν hq

end TruthMines.Results.PlanarSlicing
