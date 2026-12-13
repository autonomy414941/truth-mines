-- SPDX-License-Identifier: Apache-2.0
-- Backward-compatible re-export shim for `TruthMines.Core.NumberTheory.Arith`.
module

public import TruthMines.Core.NumberTheory.Arith.Place.Padic
public import TruthMines.NumberFieldNonWieferich.Arith.Place.Value

@[expose] public section

namespace TruthMines.NumberFieldNonWieferich.Arith

namespace FinPlace
export TruthMines.Core.NumberTheory.Arith.FinPlace (abv_of_span_eq_pow abv_of_span_eq_pow_ne exists_common_principal_pow)
end FinPlace

namespace PPlace
export TruthMines.Core.NumberTheory.Arith.PPlace (abv_ofHom abv_ratCast algHom_ext card_fiber comap_ofHom continuous_algHom embedding exists_extension exists_intermediate exists_padicMap exists_place extension extensionEquiv extension_apply finrank instFiniteDimensionalPadicCompletionPlace instNonempty instNormedAlgebraPadicCompletionPlace norm_algHom norm_embedding ofEmb ofEmb_embedding ofHom ofHom_embedding ofHom_eq_iff ofHom_eq_iff_exists_aut ofHom_postcomp ofHom_restrict proper)
end PPlace

end TruthMines.NumberFieldNonWieferich.Arith
