module

public import TruthMines.Results.FullBasisFormulaDegree.Statement
import TruthMines.Results.FullBasisFormulaDegree.SuperQuadraticDepthReduction
import TruthMines.Results.FullBasisFormulaDegree.UniformDegreeError

/-!
# Solution: Full-Binary-Basis (`B₂`) Formula Probabilistic Degree and Super-Quadratic Depth-3 Reductions
-/

set_option autoImplicit false

namespace TruthMines.Results.FullBasisFormulaDegree

public theorem fullBasisFormulaFourteenFifteenthsProbabilisticDegree :
    Claim.fullBasisFormulaFourteenFifteenthsProbabilisticDegree :=
  fun R _ _ F => F.probDegree_inv1024_le_pow_14_15 R

public theorem fullBasisFormulaSublinearProbabilisticDegree :
    Claim.fullBasisFormulaSublinearProbabilisticDegree :=
  fun R _ _ F => ⟨F.probDegree_one_eighth_le R, F.probDegree_one_third_le_pow_99 R⟩

public theorem superQuadraticFullBasisFormulaDepth3AndCorrelation :
    Claim.superQuadraticFullBasisFormulaDepth3AndCorrelation :=
  fun _ hα0 hα _ hn F hF =>
    ⟨F.superquadratic_paritySumApprox hα0 hα hn hF,
     F.superquadratic_f2PolyCorrelation hα0 hα hn hF⟩

end TruthMines.Results.FullBasisFormulaDegree
