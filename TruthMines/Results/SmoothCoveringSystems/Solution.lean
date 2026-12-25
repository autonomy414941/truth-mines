module

public import TruthMines.Results.SmoothCoveringSystems.Statement
import TruthMines.Results.SmoothCoveringSystems.BonferroniCounterexamples
import TruthMines.Results.SmoothCoveringSystems.ClusterBonferroniBound
import TruthMines.Results.SmoothCoveringSystems.MinModulus6Stabilization

/-!
# Proofs for `{2, 3, 5}`-Smooth and Coprime-Bonferroni Covering Systems

Proves all six headline claims in
`TruthMines.Results.SmoothCoveringSystems.Statement`.
-/

set_option autoImplicit false

namespace TruthMines.Results.SmoothCoveringSystems

public theorem smoothMin6Constant52Stabilization_proved :
    Claim.smoothMin6Constant52Stabilization_proved :=
  ⟨fun _ hS => uncoveredCount_45_ge_36 hS,
    fun _ hS => uncoveredCount_90_ge_40 hS,
    fun a ha => ⟨minMod6ChainSystem a, isSmooth235Min6System_chain ha,
      systemLcm_minMod6ChainSystem ha, uncoveredCount_minMod6ChainSystem_eq_52 ha⟩⟩

public theorem nonChordalSingleHeavyClusterBonferroniBound_proved :
    Claim.nonChordalSingleHeavyClusterBonferroniBound_proved :=
  ⟨fun _ _ _ h₀ hc₀ htail hc₁ hpair hpt =>
    nonchordal_single_heavy_cluster_bonferroni h₀ hc₀ htail hc₁ hpair hpt,
   fun _ hcl hpair hfail =>
    exists_two_heavy_clusters_of_bonferroni_failure hcl hpair hfail⟩

public theorem unrestrictedCoprimeBonferroniQuestion_refuted :
    Claim.unrestrictedCoprimeBonferroniQuestion_refuted := by
  intro h
  rcases exists_distinct_covering_bonferroni_neg with
    ⟨S, hval, hdist, _, _, _, _, hlt⟩
  exact not_le_of_gt hlt (h S hval hdist)

public theorem triangleFreeCoveringArbitrarilyNegativeBonferroni_proved :
    Claim.triangleFreeCoveringArbitrarilyNegativeBonferroni_proved :=
  exists_distinct_covering_bonferroni_lt_any

public theorem threeModulusCoprimeBonferroniBound_proved :
    Claim.threeModulusCoprimeBonferroniBound_proved :=
  fun _ hS hcard => coveredDensity_le_bonferroni_of_card_le_3 hS hcard

public theorem hubPlusCoprimeTailBonferroniBound_proved :
    Claim.hubPlusCoprimeTailBonferroniBound_proved :=
  fun _ _ hH hTv hTd hTc hdisj hcross =>
    coveredDensity_le_bonferroni_of_hub_plus_coprime_tail hH hTv hTd hTc hdisj hcross

end TruthMines.Results.SmoothCoveringSystems
