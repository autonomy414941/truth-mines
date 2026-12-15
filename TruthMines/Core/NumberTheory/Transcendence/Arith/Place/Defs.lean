-- SPDX-License-Identifier: Apache-2.0
-- Backward-compatible re-export shim for `TruthMines.Core.NumberTheory.Arith`.
module

public import TruthMines.Core.NumberTheory.Arith.Place.Defs

@[expose] public section

namespace TruthMines.Core.NumberTheory.Transcendence.Arith

export TruthMines.Core.NumberTheory.Arith (FinPlace PPlace Place)

namespace FinPlace
export TruthMines.Core.NumberTheory.Arith.FinPlace (absNorm_eq abv abv_lt_one_iff abv_pow_deg comap comap_asIdeal deg deg_pos e e_pos f f_pos intCast_mem isNonarchimedean isNonarchimedean' mathlib mem_comap_asIdeal natCast_mem place place_eq prime_mem_iff resPrime resPrime_comap resPrime_mem under_int)
end FinPlace

namespace PPlace
export TruthMines.Core.NumberTheory.Arith.PPlace (abv_place base_place comap deg_place not_isInf place)
end PPlace

namespace Place
export TruthMines.Core.NumberTheory.Arith.Place (Completion IsInf abv abv_fin abv_inf base base_comap base_fin base_inf casesOn comap comap_fin comap_inf completionEquiv completionEquivRaw completionEquiv_isometry ctorElim ctorElimType ctorIdx deg deg_fin deg_inf deg_pos denseRange_algebraMap exists_one_lt_abv extend extend_apply extend_isometry fin inf instAlgebraCompletion instCharZeroCompletion instCompleteSpaceCompletion instIsUltrametricDistCompletionFin instIsUltrametricDistCompletionPlace instNontriviallyNormedFieldCompletion instNormedFieldCompletion isInf_comap isInf_inf isNonarchimedean isUltrametricDist isometry_comp_withAbs noConfusion noConfusionType norm_algebraMap norm_extend not_isInf_fin rec recOn weight weight_pos)
end Place

namespace Place.Completion
export TruthMines.Core.NumberTheory.Arith.Place.Completion (casesOn ctorIdx mk noConfusion noConfusionType rec recOn toRaw)
end Place.Completion

namespace Place.Completion.mk
export TruthMines.Core.NumberTheory.Arith.Place.Completion.mk (inj injEq noConfusion sizeOf_spec)
end Place.Completion.mk

namespace Place.fin
export TruthMines.Core.NumberTheory.Arith.Place.fin (elim inj injEq noConfusion sizeOf_spec)
end Place.fin

namespace Place.inf
export TruthMines.Core.NumberTheory.Arith.Place.inf (elim inj injEq noConfusion sizeOf_spec)
end Place.inf

end TruthMines.Core.NumberTheory.Transcendence.Arith
