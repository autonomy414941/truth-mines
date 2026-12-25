module

public import TruthMines.Results.LinearAlternatingPseudoRotations.Statement
import TruthMines.Results.LinearAlternatingPseudoRotations.Main

/-!
# Proofs for Linear Alternating Label Counts in Ultra-Formal Pseudo-Rotations
-/

set_option autoImplicit false

namespace TruthMines.Results.LinearAlternatingPseudoRotations

public theorem linearlyManyNonAlternatingLabelsSuffice :
    Claim.linearlyManyNonAlternatingLabelsSuffice := by
  refine ⟨15, fun q => ?_⟩
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · obtain ⟨X₀, huf₀, hX₀⟩ := exists_zero_alternating 4
    have hne : (X₀ ∪ ∅).Nonempty := by
      rw [Finset.union_empty]
      exact Finset.card_pos.mp (by omega)
    obtain ⟨X, Y, huf, hnorm, hXc, hYc, -⟩ := huf₀.exists_normalized hne
    exact ⟨X, Y, huf, hnorm, by simpa using hYc, by omega⟩
  · obtain ⟨X, Y, huf, hnorm, hXc, hYc, -⟩ :=
      exists_normalized_rankTwo_ultraFormalPseudoRotation_proof (11 * q + 4) q hq le_rfl
    exact ⟨X, Y, huf, hnorm, hYc, by omega⟩

public theorem ultraFormalPseudoRotation_add_three_le :
    Claim.ultraFormalPseudoRotation_add_three_le :=
  fun huf hq => ultraFormalPseudoRotation_add_three_le_proof huf hq

public theorem ultraFormalPseudoRotation_card_le :
    Claim.ultraFormalPseudoRotation_card_le :=
  fun huf => ultraFormalPseudoRotation_card_le_proof huf

public theorem exists_normalized_rankTwo_ultraFormalPseudoRotation :
    Claim.exists_normalized_rankTwo_ultraFormalPseudoRotation :=
  fun n q hq hn => exists_normalized_rankTwo_ultraFormalPseudoRotation_proof n q hq hn

public theorem maxAlternatingCount_bounds :
    Claim.maxAlternatingCount_bounds :=
  fun hn => maxAlternatingCount_bounds_proof hn

end TruthMines.Results.LinearAlternatingPseudoRotations
