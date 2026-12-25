module

public import TruthMines.Results.RandomTranslateCoverage.Statement
import TruthMines.Results.RandomTranslateCoverage.Main

namespace TruthMines.Results.RandomTranslateCoverage

public theorem sharp_random_translate_coverage : Claim.sharp_random_translate_coverage :=
  sharp_random_translate_coverage_aux

end TruthMines.Results.RandomTranslateCoverage
