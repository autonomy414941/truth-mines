module

public import TruthMines.Core.Geometry.RadoBallCovering

/-!
# Edge-Deletion Independent Set Lemma

Re-exports `exists_indep_card_add_edges_ge` from `TruthMines.Core.RadoBallCovering`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.RadoDiskCovering

export TruthMines.Core.Geometry.RadoCovering (exists_indep_card_add_edges_ge)

end TruthMines.Results.RadoDiskCovering
