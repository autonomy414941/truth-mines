module

public import TruthMines.Results.AreaLawLocalDimension.Statement
import TruthMines.Results.AreaLawLocalDimension.Main

namespace TruthMines.Results.AreaLawLocalDimension

public theorem exists_chain : Claim.exists_chain :=
  fun q _ hq {_} hn => exists_chain_aux q hq hn

public theorem exists_entropy_eq_sq : Claim.exists_entropy_eq_sq :=
  fun {_} hn => exists_entropy_eq_sq_aux hn

public theorem no_subquadratic_area_law : Claim.no_subquadratic_area_law :=
  fun {_} hδ K => no_subquadratic_area_law_aux hδ K

end TruthMines.Results.AreaLawLocalDimension
