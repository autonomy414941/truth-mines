-- SPDX-License-Identifier: Apache-2.0
-- Backward-compatible re-export shim for `TruthMines.Core.NumberTheory.Arith`.
module

public import TruthMines.Core.NumberTheory.Arith.Adelic.Defs

@[expose] public section

namespace TruthMines.Core.NumberTheory.Transcendence.Arith

export TruthMines.Core.NumberTheory.Arith (Emb closureAt completedAt instCharZeroClosureAt instCharZeroCompletedAt instCompleteSpaceCompletedAt instIsAlgClosedClosureAt instIsAlgClosedCompletedAt instNontriviallyNormedFieldClosureAt instNontriviallyNormedFieldCompletedAt instNormedAlgebraClosureAtCompletedAt primes_fact)

namespace Emb
export TruthMines.Core.NumberTheory.Arith.Emb (Stage abv abv_comap arch arch_add arch_comap arch_le arch_mono arch_nonneg arch_zero base base_comap cHom cHom_apply cHom_comap card_fiber_comp casesOn comap contribution contribution_apply ctorIdx exists_comp_eq exists_limLinear expect_comp hom hom_comap isNonarchimedean light limLinear limLinear_eq limLinear_mem localMean localMean_comp localMean_mem_Icc mean mean_eq_of_hasSum mk noConfusion noConfusionType norm_cHom norm_hom rec recOn)
end Emb

namespace Emb.Stage
export TruthMines.Core.NumberTheory.Arith.Emb.Stage (approx approx_comp approx_mem_Icc casesOn ctorIdx eventually_contains fd field instIsDirectedOrder instNonempty instNumberFieldSubtypeMemIntermediateFieldRatField instPreorder lift lift_apply mk noConfusion noConfusionType rec recOn)
end Emb.Stage

namespace Emb.Stage.mk
export TruthMines.Core.NumberTheory.Arith.Emb.Stage.mk (inj injEq noConfusion sizeOf_spec)
end Emb.Stage.mk

namespace Emb.mk
export TruthMines.Core.NumberTheory.Arith.Emb.mk (inj injEq noConfusion sizeOf_spec)
end Emb.mk

namespace closureAt
export TruthMines.Core.NumberTheory.Arith.closureAt (denseRange_algebraMap isUltrametricDist)
end closureAt

namespace completedAt
export TruthMines.Core.NumberTheory.Arith.completedAt (isUltrametricDist)
end completedAt

end TruthMines.Core.NumberTheory.Transcendence.Arith
