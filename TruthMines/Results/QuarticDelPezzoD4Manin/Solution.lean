module

public import TruthMines.Results.QuarticDelPezzoD4Manin.Statement
import TruthMines.Results.QuarticDelPezzoD4Manin.Asymptotic

set_option autoImplicit false

namespace TruthMines.Results.QuarticDelPezzoD4Manin

public theorem peyreConstant_pos : Claim.peyreConstant_pos :=
  _root_.QuarticDelPezzoD4Manin.peyreConstant_pos

public theorem manin_peyre_error : Claim.manin_peyre_error :=
  _root_.QuarticDelPezzoD4Manin.manin_peyre_error

public theorem manin_peyre_asymptotic : Claim.manin_peyre_asymptotic :=
  _root_.QuarticDelPezzoD4Manin.manin_peyre_asymptotic

end TruthMines.Results.QuarticDelPezzoD4Manin
