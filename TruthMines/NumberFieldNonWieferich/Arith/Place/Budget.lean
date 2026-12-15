-- SPDX-License-Identifier: Apache-2.0
-- Backward-compatible re-export shim for `TruthMines.Core.NumberTheory.Arith`.
module

public import TruthMines.Core.NumberTheory.Arith.Place.Budget
public import TruthMines.NumberFieldNonWieferich.Arith.Place.Product

@[expose] public section

namespace TruthMines.NumberFieldNonWieferich.Arith

export TruthMines.Core.NumberTheory.Arith (dvd_finprod)

namespace Emb
export TruthMines.Core.NumberTheory.Arith.Emb (light_log_abvMax mean_log_abvMax)
end Emb

namespace FinPlace
export TruthMines.Core.NumberTheory.Arith.FinPlace (exists_nat_denom exists_nat_denom_all exists_nat_pow)
end FinPlace

namespace Place
export TruthMines.Core.NumberTheory.Arith.Place (abvMax abvMax_fin_pow abvMax_le abvMax_le_exp_logHeight abvMax_nonneg abvMax_pos abvMax_zero abv_le_exp_logHeight eventually_abvMax eventually_abvMax_le_one exists_denominator exists_denominator' exists_eq_abvMax exists_nat_denom exp_logHeight_eq finite_range_elim hasFiniteMulSupport_abvMax hasFiniteMulSupport_abvMax_pow hasFiniteSupport_log_abvMax le_abvMax logHeight_eq logHeight_eq_finsum log_abvMax_le_logHeight mulHeight_eq normalized_logHeight_comp one_le_abvMax_elim)
end Place

end TruthMines.NumberFieldNonWieferich.Arith
