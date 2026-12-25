module

public import TruthMines.Results.BellRealignment.Statement
import TruthMines.Results.BellRealignment.Horodecki

namespace TruthMines.Results.BellRealignment

public theorem filtered_nonlocality : Claim.filtered_nonlocality :=
  fun hρ U V hu hv hs h => filtered_nonlocality_proof hρ U V hu hv hs h

public theorem realignment_nonlocality : Claim.realignment_nonlocality :=
  fun hρ h => realignment_nonlocality_proof hρ h

public theorem horodecki_nonlocality : Claim.horodecki_nonlocality :=
  fun ha ha' hp hp' hgap => Horodecki.horodecki_nonlocality_proof ha ha' hp hp' hgap

end TruthMines.Results.BellRealignment
