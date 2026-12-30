module

public import TruthMines.Results.WeightedBlockRigidity.Statement
import TruthMines.Results.WeightedBlockRigidity.Pairing
import TruthMines.Results.WeightedBlockRigidity.Interpolation
import TruthMines.Results.WeightedBlockRigidity.Coordinates
import TruthMines.Results.WeightedBlockRigidity.Embeddings

/-! Weighted block rigidity and the zero-or-reciprocal-index alternative. -/

public section

namespace TruthMines.Results.WeightedBlockRigidity

theorem classification : Claim.classification := by
  intro K ι _ _ _ c L hc ha
  constructor
  · intro ht
    have he : Compatible c L (row c L) := fun _ _ h => h
    have hs := stable_rows ht
    obtain ⟨w, hw⟩ := full_on hc ha he hs Finset.univ
    have hne (i : ι) := hw i (Finset.mem_univ i)
    exact ⟨w, hne, generate hc he hs w hne⟩
  · rintro ⟨w, _, hw⟩
    exact triple_of_generated hw

theorem multipliers : Claim.multipliers := by
  intro K ι _ _ _ c L hc ha ht u
  exact ⟨multiplier_block hc ha u, stable_rows ht u⟩

theorem coordinates : Claim.coordinates := by
  intro K ι β _ _ _ c L p r hc ha he hs hr
  exact ⟨injective_eval hc he hr, surjective_eval ha hs hr⟩

theorem index : Claim.index := by
  intro K ι β _ _ _ _ _ c L p k hc hp hk ht he hs
  exact or_iff_not_imp_left.mpr (uniform_index k hc hp hk ht he hs)

theorem numberField : Claim.numberField := by
  intro E F _ _ _ _ _ η c L hc hg hm he
  exact or_iff_not_imp_left.mpr (field_index η c L hc hg hm he)

end TruthMines.Results.WeightedBlockRigidity
