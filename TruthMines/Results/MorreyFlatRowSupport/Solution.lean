module

public import TruthMines.Results.MorreyFlatRowSupport.Statement
import TruthMines.Results.MorreyFlatRowSupport.FlatSupport
import TruthMines.Results.MorreyFlatRowSupport.FinishTree
import TruthMines.Results.MorreyFlatRowSupport.OnlyIfBalance
import TruthMines.Results.MorreyFlatRowSupport.TaggedLeaves

/-! Exact completion is the geometric result; the common supporting minorant
is its variational consequence. -/
public section
namespace TruthMines.Results.MorreyFlatRowSupport

theorem finiteLaminateCompletion : Claim.finiteLaminateCompletion := by
  intro P K A μ _ hP ho hK hA ha hw hs hm
  constructor
  · exact ForestNode.complete_tagged P K A μ hP ho hK hA ha hw hs hm
  · rintro ⟨ν,k,_,hmν,T⟩
    exact balance_of_completed (fun B h => (T.correcting_support B h).2) hmν T.forget

theorem flatRowPolyaffineSupport : Claim.flatRowPolyaffineSupport :=
  support_from_completion

end TruthMines.Results.MorreyFlatRowSupport
end
