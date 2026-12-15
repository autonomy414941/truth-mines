-- SPDX-License-Identifier: Apache-2.0
-- Backward-compatible re-export shim for `TruthMines.Core.NumberTheory.Arith`.
module

public import TruthMines.Core.NumberTheory.Arith.Place.Value
public import TruthMines.NumberFieldNonWieferich.Arith.Place.Defs

@[expose] public section

namespace TruthMines.NumberFieldNonWieferich.Arith

export TruthMines.Core.NumberTheory.Arith (abv_le_one_of_isIntegral instCountablePlace instFiniteSubtypePlaceEqOptionPrimesBase instFintypePPlace instSubsingletonPPlaceRat)

namespace FinPlace
export TruthMines.Core.NumberTheory.Arith.FinPlace (abv_comap abv_eq_of_equiv abv_eq_one_iff abv_eq_step abv_eq_step_zpow_iff abv_eq_val abv_injective abv_le_iff abv_le_one abv_le_one_iff abv_le_step_zpow_iff abv_lt_step_iff abv_resPrime abv_resPrime_lt_one eq_of_equiv exists_abv_eq_step_zpow exists_equiv finite_resPrime isEquiv_iff isIntegral_iff isNontrivial mem_pow_iff one_lt_step one_lt_step_nn rat_resPrime_injective step step_pos step_pow_deg step_pow_e valToReal valToReal_exp valToReal_nonneg valToReal_one valToReal_strictMono valToReal_zero valuation_resPrime)
end FinPlace

namespace PPlace
export TruthMines.Core.NumberTheory.Arith.PPlace (abv_comap abv_injective abv_p exists_abv_eq)
end PPlace

namespace Place
export TruthMines.Core.NumberTheory.Arith.Place (abv_comap abv_injective comap_comp comap_id eventually_iff_fin eventually_le_one eventually_log eventually_not_isInf eventually_one ext finite_base finite_comap finite_isInf hasFiniteMulSupport hasFiniteSupport_log isEquiv_iff_eq isNontrivial not_isEquiv_fin_inf rat_base_injective)
end Place

end TruthMines.NumberFieldNonWieferich.Arith
