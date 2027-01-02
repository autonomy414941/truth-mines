module

public import TruthMines.Combinatorics.FeedbackArcSets.Statement
import TruthMines.Combinatorics.FeedbackArcSets.Proof.Witness

/-!
# Proof of the Degree-4 Girth-4 Feedback Arc Set Witness
-/

namespace TruthMines.Combinatorics.FeedbackArcSets

public theorem exists_orgraph_degree_four_girth_four_fas_gt_quarter :
    Claim.exists_orgraph_degree_four_girth_four_fas_gt_quarter := by
  refine ⟨d9, d9_isOrgraph, d9_maxDegreeLE, d9_girth, ⟨[0, 7, 3, 8], d9_has_fourCycle, rfl⟩,
    d9_card, ?_, ⟨fiveArc, fiveArc_subset, d9_fiveArc_isFeedbackArcSet, fiveArc_card⟩⟩
  intro F hF
  have := five_le_card_of_isFeedbackArcSet F hF
  rw [d9_card]
  omega

end TruthMines.Combinatorics.FeedbackArcSets
