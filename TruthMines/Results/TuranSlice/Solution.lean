module

public import TruthMines.Results.TuranSlice.Statement
import TruthMines.Results.TuranSlice.Extension

namespace TruthMines.Results.TuranSlice

public theorem stability : Claim.stability := stable
public theorem criterion : Claim.criterion := criterion_layer
public theorem selection : Claim.selection := prune

end TruthMines.Results.TuranSlice
