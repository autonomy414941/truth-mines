module

public import TruthMines.Results.ZarankiewiczExtremalBounds.Statement
import TruthMines.Results.ZarankiewiczExtremalBounds.TwoSidedBrackets
import TruthMines.Results.ZarankiewiczExtremalBounds.UnstratifiedHierarchyBarriers
import TruthMines.Results.ZarankiewiczExtremalBounds.CirculantObstructions

set_option autoImplicit false

/-!
# Proofs for Extremal Bounds on Zarankiewicz's Problem (`z(n; 2)` and `z(29; 3)`)
-/

namespace TruthMines.Results.ZarankiewiczExtremalBounds

public theorem zarankiewicz33Bracket_proved : Claim.zarankiewicz33Bracket_proved :=
  zarankiewicz_33_two_sided_bracket

public theorem zarankiewicz34Bracket_proved : Claim.zarankiewicz34Bracket_proved :=
  zarankiewicz_34_two_sided_bracket

public theorem zarankiewicz35Bracket_proved : Claim.zarankiewicz35Bracket_proved :=
  zarankiewicz_35_two_sided_bracket

public theorem zarankiewicz36Bracket_proved : Claim.zarankiewicz36Bracket_proved :=
  zarankiewicz_36_two_sided_bracket

public theorem zarankiewicz37Bracket_proved : Claim.zarankiewicz37Bracket_proved :=
  zarankiewicz_37_two_sided_bracket

public theorem zarankiewicz38Bracket_proved : Claim.zarankiewicz38Bracket_proved :=
  zarankiewicz_38_two_sided_bracket

public theorem zarankiewiczUnstratifiedHierarchyBarrier_proved : Claim.zarankiewiczUnstratifiedHierarchyBarrier_proved :=
  ⟨⟨_, _, unstratified_barrier_33⟩,
   ⟨_, _, unstratified_barrier_34⟩,
   ⟨_, _, unstratified_barrier_35⟩,
   ⟨_, _, unstratified_barrier_36⟩,
   ⟨_, _, unstratified_barrier_37⟩,
   ⟨_, _, unstratified_barrier_38⟩⟩

public theorem zarankiewicz29CirculantObstruction_proved : Claim.zarankiewicz29CirculantObstruction_proved :=
  ⟨fun _ h => circulant_29_k3_3Free_weight_le h,
   fun _ hr hf => reflectionSymmetric_circulant_29_weight_le hr hf⟩

end TruthMines.Results.ZarankiewiczExtremalBounds
