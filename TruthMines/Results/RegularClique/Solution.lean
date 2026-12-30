module

public import TruthMines.Results.RegularClique.Statement
import TruthMines.Results.RegularClique.Dimensions

namespace TruthMines.Results.RegularClique

public theorem regularization : Claim.regularization := regularize
public theorem projection : Claim.projection := project
public theorem transfer : Claim.transfer := transfer_size
public theorem amplification : Claim.amplification := quantitative

end TruthMines.Results.RegularClique
