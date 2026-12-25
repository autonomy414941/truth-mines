module

public import TruthMines.Results.CollatzBurstMixingAndParadoxicalCollapse.Statement
import TruthMines.Results.CollatzBurstMixingAndParadoxicalCollapse.OneBitMixingRefutationAndTailRepair

/-!
# Proofs for Collatz Burst Mixing, Map Balance, and Valuation-Reserve Collapse

Proves all three headline claims in
`TruthMines.Results.CollatzBurstMixingAndParadoxicalCollapse.Statement`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.CollatzBurstMixingAndParadoxicalCollapse

public theorem changDominantModThirtyTwoBurstEndBalanceQuestion_refuted :
    Claim.changDominantModThirtyTwoBurstEndBalanceQuestion_refuted :=
  not_changOneBitBurstEndBalanceStatement

public theorem changAllDepthMapBalanceAndParityAlternationSettlement_proved :
    Claim.changAllDepthMapBalanceAndParityAlternationSettlement_proved :=
  ⟨dominantClass_gap_dichotomy,
    fun hBound => burstEnd_lift_invariance hBound,
    fun _ hDepth => mapBalance_all_depths hDepth⟩

public theorem changDualPolarityConvergentExtremesAndApertureSettlement_proved :
    Claim.changDualPolarityConvergentExtremesAndApertureSettlement_proved :=
  ⟨fun ha hb => exists_twoSided_pow_two_linear_mod_3_pow ha hb,
    exists_convergent_all_25_burstEnd_orbit,
    exists_convergent_all_9_burstEnd_orbit,
    fun hPos hFloor =>
      ⟨floorSustained_syracuse_upper_aperture hPos (fun t ht => hFloor t (le_of_lt ht))
        (hFloor _ (le_refl _)),
       fun hSteps hHalv => floorSustained_double_halving_collapses_to_one hPos hSteps hFloor hHalv⟩⟩

end TruthMines.Results.CollatzBurstMixingAndParadoxicalCollapse
