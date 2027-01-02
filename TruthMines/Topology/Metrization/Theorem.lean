/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Topology.Metrization.Statement
import TruthMines.Topology.Metrization.Proof.SigmaLocallyFinite
import TruthMines.Topology.Metrization.Proof.WeightedSupremumMetric

/-!
# Theorems on Topological Metrization
-/

set_option autoImplicit false

universe u v

namespace TruthMines.Topology.Metrization

public theorem regular_sigmaLocallyFinite_normality_and_pseudometrization :
    Claim.regular_sigmaLocallyFinite_normality_and_pseudometrization.{u, v} :=
  ⟨fun hf => ⟨hf.locallyFinite, hf.on_range⟩,
   fun h => h.hasSigmaLocallyFiniteBasis,
   fun hB =>
     ⟨fun hU => ⟨exists_open_iUnion_closure_subset_of_sigmaLocallyFiniteBasis hB hU,
                 isFsigma_of_isOpen_of_sigmaLocallyFiniteBasis hB hU⟩,
      normalSpace_of_sigmaLocallyFiniteBasis hB,
      pseudoMetrizableSpace_of_sigmaLocallyFiniteBasis hB⟩,
   fun hUo hU => exists_continuous_pos_iff_mem hUo hU⟩

public theorem pseudoMetric_sigmaDiscrete_refinement_and_basis :
    Claim.pseudoMetric_sigmaDiscrete_refinement_and_basis.{u, v} :=
  ⟨fun U hUo hUcov => exists_sigmaDiscrete_open_refinement_of_pseudoMetricSpace U hUo hUcov,
   fun X _ _ => hasSigmaDiscreteBasis_of_pseudoMetrizableSpace X,
   fun X _ _ => ⟨hasSigmaDiscreteBasis_of_metrizableSpace X,
                 hasSigmaLocallyFiniteBasis_of_metrizableSpace X⟩⟩

public theorem sigmaLocallyFinite_metrization_iff :
    Claim.sigmaLocallyFinite_metrization_iff.{u} :=
  fun X _ => nagata_smirnov_metrization X

public theorem sigmaDiscrete_metrization_iff :
    Claim.sigmaDiscrete_metrization_iff.{u} :=
  fun X _ => bing_metrization X

public theorem paracompact_locallyMetrizable_iff :
    Claim.paracompact_locallyMetrizable_iff.{u} :=
  fun X _ => smirnov_metrization_iff X

end TruthMines.Topology.Metrization
