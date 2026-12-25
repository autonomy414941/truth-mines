module

public import TruthMines.Results.AbcDensity.Statement
import TruthMines.Results.AbcDensity.Limits

namespace TruthMines.Results.AbcDensity

public theorem mazur_lower : Claim.mazur_lower :=
  fun ha ha' hb hb' hc hc' hd hr => mazur_lower_aux ha ha' hb hb' hc hc' hd hr

public theorem product_lower : Claim.product_lower :=
  fun ht ht' hr => product_lower_aux ht ht' hr

public theorem mazur_limit : Claim.mazur_limit :=
  fun ha ha' hb hb' hc hc' hd => mazur_limit_aux ha ha' hb hb' hc hc' hd

public theorem product_limit : Claim.product_limit :=
  fun ht ht' => product_limit_aux ht ht'

end TruthMines.Results.AbcDensity
