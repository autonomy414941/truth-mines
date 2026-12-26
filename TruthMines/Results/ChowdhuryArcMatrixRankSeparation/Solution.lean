module

public import TruthMines.Results.ChowdhuryArcMatrixRankSeparation.Statement
import TruthMines.Results.ChowdhuryArcMatrixRankSeparation.Converse
import TruthMines.Results.ChowdhuryArcMatrixRankSeparation.Separation9
import TruthMines.Results.ChowdhuryArcMatrixRankSeparation.Classification
import TruthMines.Results.ChowdhuryArcMatrixRankSeparation.PlaneTable

/-!
# Solutions for Chowdhury Arc Matrices: Fixed-Field Separation and Fan's Interval Converse
-/

namespace TruthMines.Results.ChowdhuryArcMatrixRankSeparation

public theorem order9RankAndUnitCounts : Claim.order9RankAndUnitCounts :=
  fun F _ _ ↦ exact_field9_profiles F

public theorem fanIntervalNecessaryForWeightOne : Claim.fanIntervalNecessaryForWeightOne :=
  fun p m b e _ ↦ fan_interval_converse p m b e

public theorem normalRationalSubarcRankObstruction : Claim.normalRationalSubarcRankObstruction :=
  fun _ _ _ _ _ _ _ _ _ ↦ nrc_rank_deficient

public theorem field9WeightOneSeparation : Claim.field9WeightOneSeparation :=
  fun F _ _ => fixed_field_separation_of_card_9 field9_weight_one F

public theorem arc8OddFieldClassification : Claim.arc8OddFieldClassification :=
  fun F _ _ p _ _ => arc8_classification_of_field9_weight_one field9_weight_one F p

end TruthMines.Results.ChowdhuryArcMatrixRankSeparation
