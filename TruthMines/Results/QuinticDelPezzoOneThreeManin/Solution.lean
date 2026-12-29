module

public import TruthMines.Results.QuinticDelPezzoOneThreeManin.Statement
import TruthMines.Results.QuinticDelPezzoOneThreeManin.Asymptotic

open Filter
open scoped Topology

namespace TruthMines.Results.QuinticDelPezzoOneThreeManin

public theorem peyreConstant_pos : Claim.peyreConstant_pos :=
  fun {_c} hc => _root_.QuinticDelPezzoOneThreeManin.peyreConstant_pos hc

public theorem manin_peyre_error : Claim.manin_peyre_error :=
  fun {_c} hc => _root_.QuinticDelPezzoOneThreeManin.manin_peyre_error hc

public theorem manin_peyre_nonsplit_one_three_quintic_del_pezzo :
    Claim.manin_peyre_nonsplit_one_three_quintic_del_pezzo :=
  fun {_c} hc => _root_.QuinticDelPezzoOneThreeManin.manin_peyre_nonsplit_one_three_quintic_del_pezzo hc

public theorem manin_peyre_general_one_three_pencil :
    Claim.manin_peyre_general_one_three_pencil :=
  fun {_K} _ _ _ {_v0} {_w} {_Q_a} {_Q_b} hp =>
    _root_.QuinticDelPezzoOneThreeManin.manin_peyre_general_one_three_pencil hp

public theorem exampleCyclicCubic_manin_peyre :
    Claim.exampleCyclicCubic_manin_peyre :=
  _root_.QuinticDelPezzoOneThreeManin.exampleCyclicCubic_manin_peyre

public theorem exampleNonAbelianCubic_manin_peyre :
    Claim.exampleNonAbelianCubic_manin_peyre :=
  _root_.QuinticDelPezzoOneThreeManin.exampleNonAbelianCubic_manin_peyre

end TruthMines.Results.QuinticDelPezzoOneThreeManin
