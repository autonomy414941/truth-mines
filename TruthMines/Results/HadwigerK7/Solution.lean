module

public import TruthMines.Results.HadwigerK7.Statement
import TruthMines.Results.HadwigerK7.CliqueMinors
import TruthMines.Results.HadwigerK7.CriticalObstructions
import TruthMines.Results.HadwigerK7.NeighborhoodStructure
import TruthMines.Results.HadwigerK7.UnconditionalNeighborhoods
import TruthMines.Results.HadwigerK7.DegreeNineDeltaFourClassification

/-!
# Proofs for Contraction-Critical Kempe Obstructions and Sharp Degree-9 Neighborhood Classification (`K_7`-Minor-Free Graphs)
-/

set_option autoImplicit false

namespace TruthMines.Results.HadwigerK7

/-- Pure-kernel formal proof of `Claim.nineVertexExactMinDegreeFourClassification`. -/
public theorem nineVertexExactMinDegreeFourClassification :
    Claim.nineVertexExactMinDegreeFourClassification :=
  fun _ _ _ H _ hCard hNo4 hAlphaLe3 hMinGe4 hMinAttained =>
    nine_vertex_exact_minDegree_four_kempe_or_iso_planarTripartiteNineGraph
      H hCard hNo4 hAlphaLe3 hMinGe4 hMinAttained

/-- Pure-kernel formal proof of `Claim.fourRegularNineVertexIndepThreeKempeObstruction`. -/
public theorem fourRegularNineVertexIndepThreeKempeObstruction :
    Claim.fourRegularNineVertexIndepThreeKempeObstruction :=
  fun _ _ _ H _ hCard hReg4 hNo4 hAlphaLe3 =>
    four_regular_nine_vertex_no_four_clique_indep_three_kempe_minor
      H hCard hReg4 hNo4 hAlphaLe3

/-- Unconditional Mader-free formal proof of `Claim.degreeNineSharpNeighborhoodClassification`. -/
public theorem degreeNineSharpNeighborhoodClassification :
    Claim.degreeNineSharpNeighborhoodClassification :=
  fun _ _ _ _ _ hCrit hNo7 _ hdeg =>
    degree_nine_sharp_neighborhood_classification hCrit hNo7 hdeg

/-- Unconditional Mader-free formal proof of `Claim.degreeNineNoFourRegularNeighborhood`. -/
public theorem degreeNineNoFourRegularNeighborhood :
    Claim.degreeNineNoFourRegularNeighborhood :=
  fun _ _ _ _ _ hCrit hNo7 _ hdeg hNo4 =>
    not_four_regular_neighborhood_of_degree_nine_no_four_clique hCrit hNo7 hdeg hNo4

/-- Kernel-verified formal proof of `Claim.planarTripartiteTwoApexJoinNoK7Minor`. -/
public theorem planarTripartiteTwoApexJoinNoK7Minor :
    Claim.planarTripartiteTwoApexJoinNoK7Minor :=
  apexJoin_two_planarTripartiteNineGraph_not_hasCliqueMinor_seven

/-- Consolidated Mader-free `8`-minor-critical `K_7`-minor-free obstruction package. -/
public theorem minorCritical_eight_obstruction_summary.{u} :
    Claim.minorCritical_eight_obstruction_summary.{u} :=
  fun hCrit hNo7 =>
    ⟨fun u => eight_le_degree_of_minorCritical_eight_no_k7 hCrit hNo7 u,
     fun _ hQ => not_isNClique_of_minorCritical_no_cliqueMinor hCrit hNo7 (by decide : 6 < 8) hQ,
     fun u _ hK_sub hK => no_five_clique_in_neighborhood hCrit hNo7 u hK_sub hK,
     fun _ hdeg => exists_two_disjoint_four_cliques_of_degree_eight hCrit hNo7 hdeg,
     fun _ hdeg _ hI_sub hI_card hI_ind =>
       four_ge_common_neighbors_of_three_indep_of_degree_nine hCrit hNo7 hdeg hI_sub hI_card hI_ind,
     fun _ hdeg => degree_nine_sharp_neighborhood_classification hCrit hNo7 hdeg⟩

end TruthMines.Results.HadwigerK7
