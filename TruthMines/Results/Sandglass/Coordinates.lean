module

public import TruthMines.Results.Sandglass.Observation
public import TruthMines.Core.InformationTheory.SubsetEntropy

/-!
# Upper and lower entropy bounds by coordinates

Re-exports the shared random-subset coordinate indicator and coordinate entropy bounds from
`TruthMines.Core.InformationTheory.SubsetEntropy`.
-/

@[expose] public section

namespace TruthMines.Sandglass

export TruthMines.Core.InformationTheory (off hit off_nonneg off_le hit_nonneg hit_le card_as_sum)

namespace Law

export TruthMines.Core.InformationTheory.Law (absent absent_nonneg absent_le mean_hit info_bool
  bit info_bit proj grow proj_univ proj_empty proj_erase info_project info_le_bits
  project_lower lower_bits)

end Law

end TruthMines.Sandglass
