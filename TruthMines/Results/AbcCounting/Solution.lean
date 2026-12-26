module

public import TruthMines.Results.AbcCounting.Statement
import TruthMines.Results.AbcCounting.Results

/-!
# Solutions for Sharp Exponents of `abc` Triple Counts
-/

namespace TruthMines.Results.AbcCounting

public theorem mazur_count : Claim.mazur_count :=
  fun ha ha' hb hb' hc hc' hd he => mazur_count_proof ha ha' hb hb' hc hc' hd he

public theorem powered_count : Claim.powered_count :=
  fun ha hb hc hd he => powered_count_proof ha hb hc hd he

public theorem power_count : Claim.power_count :=
  fun hr he => power_count_proof hr he

public theorem abc_hits : Claim.abc_hits :=
  fun he => abc_hits_proof he

end TruthMines.Results.AbcCounting
