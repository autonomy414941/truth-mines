module

public import TruthMines.Combinatorics.FourCellRectangleContent.Statement
import TruthMines.Combinatorics.FourCellRectangleContent.Proof.RectangleContent

/-!
# Proofs of the Four-Cell Rectangle-Content Claims
-/

namespace TruthMines.Combinatorics.FourCellRectangleContent

public theorem fourCell_discrete_trade_spectrum.{uA, uLoc, uF, uI} :
    Claim.fourCell_discrete_trade_spectrum.{uA, uLoc, uF, uI} :=
  fourCell_discrete_trade_spectrum_proof

public theorem fourCell_midpoint_simultaneous_bound.{uA, uLoc, uF, uI} :
    Claim.fourCell_midpoint_simultaneous_bound.{uA, uLoc, uF, uI} :=
  fourCell_midpoint_simultaneous_bound_proof

public theorem fourCell_no_trade_of_rectContent_zero.{uA, uLoc, uF, uI} :
    Claim.fourCell_no_trade_of_rectContent_zero.{uA, uLoc, uF, uI} :=
  fourCell_no_trade_of_rectContent_zero_proof

public theorem k4MinusDiagonal_no_trade.{uA, uLoc, uF, uI} :
    Claim.k4MinusDiagonal_no_trade.{uA, uLoc, uF, uI} :=
  k4MinusDiagonal_no_trade_proof

public theorem fourCycle_no_trade_overfull.{uA, uLoc, uF, uI} :
    Claim.fourCycle_no_trade_overfull.{uA, uLoc, uF, uI} :=
  fourCycle_no_trade_overfull_proof

public theorem fourCell_midpoint_log_rank_bound.{uA, uLoc, uF, uI} :
    Claim.fourCell_midpoint_log_rank_bound.{uA, uLoc, uF, uI} :=
  fourCell_midpoint_log_rank_bound_proof

public theorem fourCell_continuous_mixture_trade_bound.{uA, uLoc, uF, uI} :
    Claim.fourCell_continuous_mixture_trade_bound.{uA, uLoc, uF, uI} :=
  fourCell_continuous_mixture_trade_bound_proof

end TruthMines.Combinatorics.FourCellRectangleContent
