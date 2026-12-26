module

public import TruthMines.Results.GraphReconstruction.Statement
import TruthMines.Results.GraphReconstruction.LargeSamples
import TruthMines.Results.GraphReconstruction.LinearNoise
import TruthMines.Results.GraphReconstruction.Multiplicity
import TruthMines.Results.GraphReconstruction.Repair

namespace TruthMines.Results.GraphReconstruction

public theorem reconstruction_list_bound.{u_1, u_2} :
    Claim.reconstruction_list_bound.{u_1, u_2} :=
  fun ht D G hpair h => reconstruction_list_bound_aux ht D G hpair h

public theorem reconstruction_multiplicity.{u_1, u_2} :
    Claim.reconstruction_multiplicity.{u_1, u_2} :=
  fun hn H G hpair h => reconstruction_multiplicity_aux hn H G hpair h

public theorem reconstruction_quadratic.{u_1, u_2} :
    Claim.reconstruction_quadratic.{u_1, u_2} :=
  fun hn H G hpair h => reconstruction_quadratic_aux hn H G hpair h

public theorem linear_noise_resilience.{u_1} :
    Claim.linear_noise_resilience.{u_1} :=
  fun hn hw => linear_noise_resilience_aux hn hw

public theorem independent_linear_noise.{u_1} :
    Claim.independent_linear_noise.{u_1} :=
  fun hn hp => independent_linear_noise_aux hn hp

public theorem linear_random_perturbation.{u_1} :
    Claim.linear_random_perturbation.{u_1} :=
  fun H hn => linear_random_perturbation_aux H hn

public theorem reconstruction_logarithmic_draws.{u_1} :
    Claim.reconstruction_logarithmic_draws.{u_1} :=
  fun hn hq hl hp hk => reconstruction_logarithmic_draws_aux hn hq hl hp hk

public theorem reconstruction_almost_all_locations.{u_1} :
    Claim.reconstruction_almost_all_locations.{u_1} :=
  fun hn hq hl hp hk hs => reconstruction_almost_all_locations_aux hn hq hl hp hk hs

public theorem worst_case_reconstruction_distance.{u_1} :
    Claim.worst_case_reconstruction_distance.{u_1} :=
  fun G hn => worst_case_reconstruction_distance_aux G hn

public theorem reconstruction_resilience.{u_1} :
    Claim.reconstruction_resilience.{u_1} :=
  fun hw hq hsize => reconstruction_resilience_aux hw hq hsize

public theorem uniform_reconstruction_resilience.{u_1} :
    Claim.uniform_reconstruction_resilience.{u_1} :=
  fun hn => uniform_reconstruction_resilience_aux hn

public theorem independent_reconstruction_resilience.{u_1} :
    Claim.independent_reconstruction_resilience.{u_1} :=
  @independent_reconstruction_resilience_aux.{u_1}

end TruthMines.Results.GraphReconstruction
