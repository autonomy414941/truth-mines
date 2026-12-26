module

public import TruthMines.Results.CyclicShiftRearrangement.Statement
import TruthMines.Results.CyclicShiftRearrangement.LowDimensions
import TruthMines.Results.CyclicShiftRearrangement.Counterexample

set_option autoImplicit false

namespace TruthMines.Results.CyclicShiftRearrangement

public theorem forall_nonneg_hasLeastRearrangement_iff :
    Claim.forall_nonneg_hasLeastRearrangement_iff := by
  intro n
  constructor
  · intro hall
    by_contra hgt
    have hn : 6 ≤ n := by omega
    obtain ⟨w, hw_nn, hw_no⟩ := exists_nonneg_counterexample_of_six_le hn
    exact hw_no (hall w hw_nn)
  · intro hn w _
    exact hasLeastRearrangement_of_le_five hn w

public theorem cyclicShiftLeastNumericalRangeRearrangement_proved :
    Claim.cyclicShiftLeastNumericalRangeRearrangement_proved := by
  refine ⟨forall_nonneg_hasLeastRearrangement_iff, ?_, fun _ hn _ hr ↦
    exists_distinct_positive_rational_counterexample hn hr⟩
  intro n hn r hr
  obtain ⟨B, hB_open, hB_ne, hB_bounds, hB_no⟩ := exists_open_counterexample_set hn hr
  exact ⟨B, hB_open, hB_ne, hB_bounds, hB_no,
    exists_distinct_rat_mem_of_isOpen_nonempty hB_open hB_ne⟩

end TruthMines.Results.CyclicShiftRearrangement
