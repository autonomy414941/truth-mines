-- SPDX-License-Identifier: Apache-2.0
-- Backward-compatible re-export shim for `TruthMines.Core.NumberTheory.Arith`.
module

public import TruthMines.Core.NumberTheory.Arith.Place.Product
public import TruthMines.NumberFieldNonWieferich.Arith.Place.Padic
public import TruthMines.NumberFieldNonWieferich.Arith.Adelic.Defs

@[expose] public section

namespace TruthMines.NumberFieldNonWieferich.Arith

export TruthMines.Core.NumberTheory.Arith (finsum_fiber hasFiniteSupport_fiber hasSum_fiber hasSum_finsum)

namespace Emb
export TruthMines.Core.NumberTheory.Arith.Emb (base_place card_place_fiber contribution_comp_place expect_place light_comp_place light_place mean_comp_place mean_place place place_abv place_comap place_none place_some place_surjective)
end Emb

namespace Place
export TruthMines.Core.NumberTheory.Arith.Place (base_surjective comap_surjective deg_le_finrank fin_injective finprod_abv_pow_deg finprod_split finsum_split hasFiniteSupport_base hasFiniteSupport_comap inf_injective inv_finrank_le_weight product_formula rat_deg rat_weight sum_weight_base sum_weight_comap sum_weight_inf weight_le_one weighted_base weighted_comap)
end Place

end TruthMines.NumberFieldNonWieferich.Arith
