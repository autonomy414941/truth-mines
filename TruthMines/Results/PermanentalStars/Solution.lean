module

public import TruthMines.Results.PermanentalStars.Statement
import TruthMines.Results.PermanentalStars.IdentityAndDirectSum
import TruthMines.Results.PermanentalStars.CentralBlock
import TruthMines.Results.PermanentalStars.EdgeClassification
import TruthMines.Results.PermanentalStars.TopologicalIsolation

set_option autoImplicit false

namespace TruthMines.Results.PermanentalStars

public theorem directSum_disproof : Claim.directSum_disproof :=
  directSum_disproof_aux

public theorem centralBlock_isPermanentalStar : Claim.centralBlock_isPermanentalStar :=
  centralBlock_isPermanentalStar_aux

public theorem transpositionEdge_classification : Claim.transpositionEdge_classification :=
  transpositionEdge_classification_aux

public theorem topological_isolation : Claim.topological_isolation :=
  topological_isolation_aux

public theorem permanentalStarsDirectSumClassificationAndIsolation_proved :
    Claim.permanentalStarsDirectSumClassificationAndIsolation_proved :=
  ⟨directSum_disproof_aux,
   centralBlock_isPermanentalStar_aux,
   transpositionEdge_classification_aux,
   topological_isolation_aux⟩

end TruthMines.Results.PermanentalStars
