module

public import TruthMines.Results.DelPezzoDegreeTwo.Statement
import TruthMines.Results.DelPezzoDegreeTwo.Balance
import TruthMines.Results.DelPezzoDegreeTwo.FermatDoublePlane

namespace TruthMines.Results.DelPezzoDegreeTwo

public theorem manin_degree_two_upper : Claim.manin_degree_two_upper :=
  @manin_degree_two_upper_proof

public theorem fermatQuartic_offExceptional : Claim.fermatQuartic_offExceptional :=
  @fermatQuartic_offExceptional_proof

public theorem fermat_double_plane_upper : Claim.fermat_double_plane_upper :=
  @fermat_double_plane_upper_proof

public theorem card_sum_three_fourth_powers_eq_square_le :
    Claim.card_sum_three_fourth_powers_eq_square_le :=
  @card_sum_three_fourth_powers_eq_square_le_proof

end TruthMines.Results.DelPezzoDegreeTwo
