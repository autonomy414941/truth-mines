module

public import TruthMines.Results.BivariateFModes.Statement
import TruthMines.Results.BivariateFModes.Classification

namespace TruthMines.Results.BivariateFModes

public theorem bivariateFJointModesAndTP2Classification :
    Claim.bivariateFJointModesAndTP2Classification :=
  bivariateFJointModesAndTP2Classification_aux

public theorem bivariateFConditionalBimodality :
    Claim.bivariateFConditionalBimodality :=
  bivariateFConditionalBimodality_aux

end TruthMines.Results.BivariateFModes
