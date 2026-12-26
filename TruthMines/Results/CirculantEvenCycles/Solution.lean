module

public import TruthMines.Results.CirculantEvenCycles.Statement
import TruthMines.Results.CirculantEvenCycles.DisconnectedPairs

/-!
# Solution for Circulant Even Cycle Decompositions
-/

set_option autoImplicit false

namespace TruthMines.Results.CirculantEvenCycles

public theorem circulantFourOddClassification :
    Claim.circulantFourOddClassification :=
  fun _ _ _ _ hodd ha hab hb hconn =>
    circulant4_odd_complete_classification hodd ha hab hb hconn

public theorem circulantFourInvertibleSupportEight :
    Claim.circulantFourInvertibleSupportEight :=
  fun _ _ _ _ hodd hn ha hab hb hca hcb =>
    circulant4_invertible_has3Ecd_support_le_8 hodd hn ha hab hb hca hcb

public theorem circulantFourRInvertibleLargeEcdIndex :
    Claim.circulantFourRInvertibleLargeEcdIndex :=
  fun _ _ _ hr hodd hn hnr S hcard hbounds =>
    circulant_4r_invertible_large_ecdIndex hr hodd hn hnr S hcard hbounds

public theorem circulantFourRPrimeLargeEcdIndex :
    Claim.circulantFourRPrimeLargeEcdIndex :=
  fun _ _ _ hr hp hp7 hpr S hcard hbounds =>
    circulant_4r_prime_large_ecdIndex hr hp hp7 hpr S hcard hbounds

public theorem circulantFourUniversalBoundedSupport :
    Claim.circulantFourUniversalBoundedSupport :=
  ⟨4, fun _ _ _ _ hodd hn ha hab hb hconn =>
    circulant4_odd_connected_has3Ecd_support_le_4 hodd hn ha hab hb hconn⟩

public theorem circulantFourUniversalExactSupportFour :
    Claim.circulantFourUniversalExactSupportFour :=
  fun _ _ _ _ hodd hn ha hab hb hconn =>
    circulant4_odd_connected_has3Ecd_support_eq_4 hodd hn ha hab hb hconn

public theorem circulantFourRPairedConnectedSixteenEcdIndex :
    Claim.circulantFourRPairedConnectedSixteenEcdIndex :=
  fun _ _ _ hr hodd hn hnr a b hbounds hdisj hconn =>
    circulant_4r_paired_connected_ecdIndex hr hodd hn hnr a b hbounds hdisj hconn

public theorem circulantFourRInvertibleSixteenEcdIndex :
    Claim.circulantFourRInvertibleSixteenEcdIndex :=
  fun _ _ _ hr hodd hn hnr S hcard hbounds =>
    circulant_4r_invertible_16_ecdIndex hr hodd hn hnr S hcard hbounds

public theorem circulant4ROddConjecture_iff_short_steps :
    Claim.circulant4ROddConjecture_iff_short_steps := by
  constructor
  · intro h n r _ hr ho S hc hb hconn _ _
    exact h n r hr ho S hc hb hconn
  · intro h n r _ hr ho S hc hb hconn
    by_cases hsmall : ∃ x ∈ S, addOrderOf (x : ZMod n) ≤ 16 * (r-1)
    · by_cases hfew : (S.filter fun x : ℕ => 32 * (r-1) < addOrderOf (x : ZMod n)).card < r
      · exact h n r hr ho S hc hb hconn hsmall hfew
      · exact circulant_4r_large_steps_ecdIndex hr ho S hc hb (.inr (le_of_not_gt hfew))
    · exact circulant_4r_large_steps_ecdIndex hr ho S hc hb
        (.inl fun x hx => lt_of_not_ge fun he => hsmall ⟨x, hx, he⟩)

end TruthMines.Results.CirculantEvenCycles
