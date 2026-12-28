module

public import TruthMines.Results.SquarefulTriples.Sieve

/-!
# A uniform positive density of primitive directions

Re-exported from `TruthMines.Core.NumberTheory.Campana.EllipseSieve`.
-/

@[expose] public section

namespace SquarefulTriples

export TruthMines.Core.NumberTheory.Campana
  (factor density factor_bound density_pos sieveCost sieveCost_nonneg)

end SquarefulTriples
