module

public import TruthMines.Results.DisconnectedRealizationSpace.Statement
import TruthMines.Results.DisconnectedRealizationSpace.Automorphisms

set_option autoImplicit false

namespace TruthMines.Results.DisconnectedRealizationSpace

public theorem disconnectedRealizationSpace12_proved :
    Claim.disconnectedRealizationSpace12_proved := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨matrixChirotope_matX1, matrixChirotope_matX2, lines13_card, lineTriples_card,
      fun i j k hij hik hjk ↦ chi12_eq_zero_iff_lineTriple hij hik hjk⟩
  · exact ⟨det3_paramVec_1_10_11, continuous_sepOnSpace, sepOnSpace_ne_zero,
      sepOnSpace_classX1, sepOnSpace_classX2⟩
  · exact ⟨realizationSpace_disconnected,
      ⟨realizationSpaceHomeomorphPos⟩,
      posRealizationSpace_disconnected,
      realizationSet_disconnected,
      posRealizationSet_disconnected⟩
  · exact ⟨signed_automorphism_trivial,
      ⟨relabelingQuotientHomeomorph⟩,
      relabelingQuotient_disconnected⟩

public theorem exists_disconnected_realization_space_12_points :
    Claim.exists_disconnected_realization_space_12_points :=
  ⟨chi12,
   ⟨0, 1, 2, by decide⟩,
   ⟨classX1⟩,
   ⟨posClassX1⟩,
   ⟨relabelClassX1⟩,
   realizationSpace_disconnected.1,
   posRealizationSpace_disconnected.1,
   relabelingQuotient_disconnected.1,
   signed_automorphism_trivial⟩

end TruthMines.Results.DisconnectedRealizationSpace
