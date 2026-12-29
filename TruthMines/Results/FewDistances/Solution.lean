module

public import TruthMines.Results.FewDistances.Statement
import TruthMines.Results.FewDistances.Main
import TruthMines.Results.FewDistances.FiniteRatio.Assembly
import TruthMines.Results.FewDistances.LargeRatio.Main
import TruthMines.Results.FewDistances.SharpThree.Main
import TruthMines.Results.FewDistances.ThreeDistance64.MainThreeDistance64
import TruthMines.Results.FewDistances.ThreeDistance64.SharpGrid

/-!
# Proofs for Few-Distance Sets in Real Normed Spaces
-/

set_option autoImplicit false

namespace TruthMines.Results.FewDistances

universe u u_1 u_2

/-- Uniform over all norms and all ratios between the distances. -/
public theorem few_distances_bound : Claim.few_distances_bound.{u_1} :=
  @TruthMines.FewDistances.few_distances_bound

/-- In any real three-dimensional normed space, a finite two-distance set with
`0 < short` and `2 * short < long` has at most 30 points (from `FiniteRatio.Assembly`). -/
public theorem two_distance_finset_ratio_above_two_le_thirty :
    Claim.two_distance_finset_ratio_above_two_le_thirty :=
  @TruthMines.FewDistances.FiniteRatio.SWSixFiniteFM.two_distance_finset_ratio_above_two_le_thirty

/-- The normalized upper bound for a two-distance set split into exactly six
nonempty short-distance classes. No restriction on the unit ball is imposed. -/
public theorem six_class_finset_le_twenty_six : Claim.six_class_finset_le_twenty_six.{u_2} :=
  @TruthMines.FewDistances.FiniteRatio.SWSixFiniteFM.six_class_finset_le_twenty_six

/-- Uniform 25-point upper bound for two-distance sets in any real three-dimensional
normed space at sufficiently large distance ratio `R₀ * short < long`. -/
public theorem three_dimensional_two_distances_large_ratio_25_finset :
    Claim.three_dimensional_two_distances_large_ratio_25_finset :=
  TruthMines.FewDistances.LargeRatio.SWLargeFinal.three_dimensional_two_distances_large_ratio_25_finset

/-- 26-point upper bound for two-distance sets in any real three-dimensional
normed space with `0 < short` and `2 * short < long`. -/
public theorem two_distance_finset_ratio_above_two_le_twenty_six :
    Claim.two_distance_finset_ratio_above_two_le_twenty_six :=
  @TruthMines.FewDistances.FiniteRatio.SWFive.two_distance_finset_ratio_above_two_le_twenty_six

/-- Every finite three-distance set in any three-dimensional real
normed space contains at most sixty-four points. -/
public theorem threeDistance64 : Claim.threeDistance64.{u} :=
  TruthMines.FewDistances.ThreeDistance64.threeDistance64.{u}

/-- The maximum norm on three coordinates admits sixty-four marks with
at most three positive distances. -/
public theorem grid64_witness : Claim.grid64_witness :=
  TruthMines.FewDistances.ThreeDistance64.grid64_witness

end TruthMines.Results.FewDistances
