module
public import TruthMines.Results.UniversalMetricMomentExtrapolation.Statement
import TruthMines.Core.Analysis.MetricMomentExtrapolation.Comparison

namespace TruthMines.Results.UniversalMetricMomentExtrapolation

universe u

open TruthMines.Core.Analysis.MetricMomentExtrapolation

public theorem universalMetricMomentComparison : Claim.universalMetricMomentComparison.{u} := by
  intro n hn A hA X inst p q hp hpq C hC
  exact TruthMines.Core.Analysis.MetricMomentExtrapolation.universalMetricMomentComparison n hn A
    (symmetricStochastic_iff_entries.mpr hA) X p q hp hpq C hC

end TruthMines.Results.UniversalMetricMomentExtrapolation
