module

public import TruthMines.Results.HadamardOpenOrders.Statement
import TruthMines.Results.HadamardOpenOrders.SignedAutomorphisms
import TruthMines.Results.HadamardOpenOrders.NormalizerObstructions
import TruthMines.Results.HadamardOpenOrders.OrbitFrameLift

/-!
# Proofs for Signed Automorphisms and Orbit Frames of Open Hadamard Orders
-/

set_option autoImplicit false

namespace TruthMines.Results.HadamardOpenOrders

public theorem oddOrbitFrameOrder2676Exists_proved :
    Claim.oddOrbitFrameOrder2676Exists_proved :=
  exists_oddOrbitFrameOrder2676

public theorem order2676PrimeAutomorphismSpectrumTheorem_proved :
    Claim.order2676PrimeAutomorphismSpectrumTheorem_proved :=
  ⟨fun _ hH _ _ _ hq hqOdd haut hRq hCq hne =>
    order2676_prime_automorphism_spectrum hq hqOdd hH haut hRq hCq hne,
   order2676_prime223_automorphism_iff_orbitLift⟩

public theorem openHadamardOrdersForbiddenSylowNormalizersTheorem_proved :
    Claim.openHadamardOrdersForbiddenSylowNormalizersTheorem_proved :=
  ⟨fun m _ _ _ _ _ hH hP hL hRP hCP hneP hRL hCL hneL hnR hnC =>
    order2676_no_prime37_normalizer_of_prime223 m hH hP hL hRP hCP hneP hRL hCL hneL hnR hnC,
   fun m _ _ _ _ _ hH hP hL hRP hCP hneP hRL hCL hneL hnR hnC =>
    order2876_no_prime359_normalizer_of_prime719 m hH hP hL hRP hCP hneP hRL hCL hneL hnR hnC,
   fun m _ _ _ _ _ hH hP hL hRP hCP hneP hRL hCL hneL hnR hnC =>
    order4460_no_prime37_normalizer_of_prime223 m hH hP hL hRP hCP hneP hRL hCL hneL hnR hnC,
   fun m _ _ _ _ _ hH hP hL hRP hCP hneP hRL hCL hneL hnR hnC =>
    order3788_no_prime11_normalizer_of_prime947 m hH hP hL hRP hCP hneP hRL hCL hneL hnR hnC,
   fun _ m _ _ _ _ _ hℓ hH hP hL hRP hCP hneP hRL hCL hneL hnR hnC =>
    order5308_no_prime13_or_17_normalizer_of_prime1327 m hℓ hH hP hL hRP hCP hneP hRL hCL hneL hnR hnC⟩

public theorem fourOddFrameStabilizerSharpBoundEightTheorem_proved :
    Claim.fourOddFrameStabilizerSharpBoundEightTheorem_proved :=
  ⟨fun _ _ S hp12 hA hS => fourOddFrame_stabilizer_card_le_eight hp12 hA S hS,
   fun _ _ _ _ _ hp12 hA hstab hk hpow => fourOddFrame_stabilizer_eq_one_of_odd_pow hp12 hA hstab hk hpow,
   hurwitzFrameOrder44_stabilizer_attains_eight⟩

end TruthMines.Results.HadamardOpenOrders
