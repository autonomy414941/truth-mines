module

public import TruthMines.Results.ProjectivePlaneOrder12.Statement
import TruthMines.Results.ProjectivePlaneOrder12.Main

set_option autoImplicit false

namespace TruthMines.Results.ProjectivePlaneOrder12

public theorem order12MaximalArcSubplaneCap10_proved :
    Claim.order12MaximalArcSubplaneCap10_proved :=
  fun _ _ _ _ _ _ _ _ _ π₀ hord ℱ hsub hinj htwo =>
    π₀.order12_maximalArc_subplane_card_le_10 hord ℱ hsub hinj htwo

public theorem steiner4_40Barlotti9To10Extension_proved :
    Claim.steiner4_40Barlotti9To10Extension_proved :=
  fun _ _ _ D _ hS h9 => D.subplanes_9_extend_to_10 hS h9

public theorem steiner4_40_9SubplanesCharacterizesPG3_3_proved :
    Claim.steiner4_40_9SubplanesCharacterizesPG3_3_proved :=
  ⟨fun _ _ _ D => steiner4_40_twoBounded_classification_aux.2.2.2.1 D,
    steiner4_40_twoBounded_classification_aux.2.2.2.2⟩

public theorem steiner4_40_twoBounded_classification :
    Claim.steiner4_40_twoBounded_classification :=
  steiner4_40_twoBounded_classification_aux

end TruthMines.Results.ProjectivePlaneOrder12
