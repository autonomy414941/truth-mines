module

public import TruthMines.Results.QuinticDelPezzoManin.Statement
import TruthMines.Results.QuinticDelPezzoManin.Asymptotic

open Filter
open scoped Topology

namespace TruthMines.Results.QuinticDelPezzoManin

/-- **Strict positivity of Peyre's Tamagawa constant**:
For every non-square integer `d`, `0 < peyreConstant d`. -/
public theorem peyreConstant_pos : Claim.peyreConstant_pos :=
  fun {_d} hd => _root_.QuinticDelPezzoManin.peyreConstant_pos hd

/-- **Quantitative Manin–Peyre asymptotic with `O_d(B (log B)² log log B)` error term**:
For every non-square integer `d`, there exists `C > 0` such that for all `B ≥ 16`,
`|#(openPoints d B) - peyreConstant d · B · (log B)³| ≤ C · B · (log B)² · log (log B)`. -/
public theorem manin_peyre_error : Claim.manin_peyre_error :=
  fun {_d} hd => _root_.QuinticDelPezzoManin.manin_peyre_error hd

/-- **Manin–Peyre Conjecture for non-split `(1, 1, 2)` smooth quintic del Pezzo surfaces**:
For every non-square integer `d`,
`#(openPoints d B) / (B (log B)³) → peyreConstant d` as `B → ∞`. -/
public theorem manin_peyre_nonsplit_quintic_del_pezzo :
    Claim.manin_peyre_nonsplit_quintic_del_pezzo :=
  fun {_d} hd => _root_.QuinticDelPezzoManin.manin_peyre_nonsplit_quintic_del_pezzo hd

end TruthMines.Results.QuinticDelPezzoManin
