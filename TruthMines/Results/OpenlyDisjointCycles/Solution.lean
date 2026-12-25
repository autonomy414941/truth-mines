module

public import TruthMines.Results.OpenlyDisjointCycles.Statement
import TruthMines.Results.OpenlyDisjointCycles.Main
import TruthMines.Results.OpenlyDisjointCycles.QuarticAsymptoticBound
import TruthMines.Results.OpenlyDisjointCycles.UncappedTwoSidedDigraph

/-!
# Solution for Openly Disjoint Cycles in Regular Digraphs
-/

set_option autoImplicit false

namespace TruthMines.Results.OpenlyDisjointCycles

public theorem openlyDisjointCyclesSevenNinthsBound :
    Claim.openlyDisjointCyclesSevenNinthsBound :=
  ⟨fun _ hr => seymourNumber_pos hr,
   seymourNumber_10_le,
   seymourNumber_27_le,
   seymourNumber_le,
   seymourNumber_le',
   seymourNumber_bound_7_div_9⟩

public theorem openlyDisjointCyclesQuarticAsymptoticBound :
    Claim.openlyDisjointCyclesQuarticAsymptoticBound := by
  have hencl := quarticConstant_enclosure
  exact ⟨fun _ _ hadm => seymourNumber_uncapped_le hadm,
    fun _ _ hadm => quarticConstant_lt_uncappedRatio hadm,
    ⟨hencl.1, hencl.2.1, hencl.2.2.2.2⟩,
    ⟨seymourNumber_34_le, seymourNumber_58_le, seymourNumber_99_le,
      seymourNumber_342_le, seymourNumber_1600180_le⟩,
    seymourNumber_bound_29_div_38,
    seymourNumber_bound_38091_div_50000,
    eventually_seymourNumber_div_lt_quarticConstant⟩

end TruthMines.Results.OpenlyDisjointCycles
