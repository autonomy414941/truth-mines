module

public import TruthMines.Results.DavenportConstantHomocyclicBounds.Statement
import TruthMines.Results.DavenportConstantHomocyclicBounds.SharpenedHomocyclicBounds

set_option autoImplicit false

namespace TruthMines.Results.DavenportConstantHomocyclicBounds

public theorem vanEmdeBoasKruyswijkHomocyclicConjecture_disproved :
    Claim.vanEmdeBoasKruyswijkHomocyclicConjecture_disproved :=
  vanEmdeBoasKruyswijkHomocyclicConjecture_disproved_aux

public theorem vanEmdeBoasKruyswijkPrimePowerDichotomy :
    Claim.vanEmdeBoasKruyswijkPrimePowerDichotomy :=
  vanEmdeBoasKruyswijkPrimePowerDichotomy_aux

public theorem sharpenedCompositeHomocyclicDavenportBound :
    Claim.sharpenedCompositeHomocyclicDavenportBound :=
  sharpenedCompositeHomocyclicDavenportBound_aux

public theorem oddDoubleStarLeafLinearDavenportBound :
    Claim.oddDoubleStarLeafLinearDavenportBound :=
  oddDoubleStarLeafLinearDavenportBound_aux

end TruthMines.Results.DavenportConstantHomocyclicBounds
