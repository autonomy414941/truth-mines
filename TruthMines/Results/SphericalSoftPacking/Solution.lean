module

public import TruthMines.Results.SphericalSoftPacking.Statement
import TruthMines.Results.SphericalSoftPacking.GramEnergy
import TruthMines.Results.SphericalSoftPacking.UpperBound
import TruthMines.Results.SphericalSoftPacking.LowerBound
import TruthMines.Results.SphericalSoftPacking.SubspaceCrossCut

/-!
# Proofs for Spherical Soft-Packing Energy and Subspace Cross-Cut Bounds
-/

set_option autoImplicit false

namespace TruthMines.Results.SphericalSoftPacking

private theorem tendsto_proof : Claim.tendsto_minSoftPackingEnergy_orthoplex :=
  fun hk2 hkn =>
    tendsto_minSoftPackingEnergy_orthoplex_aux hk2 hkn
      (fun ε hε => eventually_minSoftPackingEnergy_le hk2 hkn ε hε)

public theorem tendsto_minSoftPackingEnergy_orthoplex :
    Claim.tendsto_minSoftPackingEnergy_orthoplex :=
  tendsto_proof

public theorem zlatanovConjecture1_proved : Claim.zlatanovConjecture1_proved :=
  fun _ _ _ hk3 hkn1 => tendsto_proof (by omega) (by omega)

public theorem orthoplexSoftPackingLimit_proved : Claim.orthoplexSoftPackingLimit_proved :=
  fun _ _ hk2 hkn => tendsto_proof hk2 hkn

public theorem convexKernelGramEnergyLowerBound_proved :
    Claim.convexKernelGramEnergyLowerBound_proved :=
  fun _ _ hs x _ hf_conv hf_mono hf_nn =>
    convex_kernel_gram_energy_lower_bound hs x hf_conv hf_mono hf_nn

public theorem subspaceCrossCutLogEnergyLowerBound_proved :
    Claim.subspaceCrossCutLogEnergyLowerBound_proved :=
  fun _ U H _hd hH hcut =>
    subspace_crosscut_log_energy_lower_bound U H hH hcut

end TruthMines.Results.SphericalSoftPacking
