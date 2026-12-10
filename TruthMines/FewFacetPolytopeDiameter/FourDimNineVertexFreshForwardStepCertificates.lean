import TruthMines.FewFacetPolytopeDiameter.FourDimNineVertexFreshForwardStepCertificatesA
import TruthMines.FewFacetPolytopeDiameter.FourDimNineVertexFreshForwardStepCertificatesB
import TruthMines.FewFacetPolytopeDiameter.FourDimNineVertexFreshForwardStepCertificatesC

/-!
# Four-Dimensional Nine-Vertex Geodesic Refutations (`7` Canonical Path Types)

Combines the split pure-RUP kernel refutations (`decide +kernel`, zero `native_decide`) for the
`7` canonical `(d, n, k) = (4, 9, 6)` step-three fresh-vertex types advancing to `[3, 5, 6, 7]` at
step four (`P_3 = [2, 3, 5, 6]`, `P_4 = [3, 5, 6, 7]`), comprising `847` active clauses and `553`
RUP steps.
-/

set_option autoImplicit false

namespace TruthMines.FewFacetPolytopeDiameter

def fourDimNineVertexFreshForwardStepCertificates : List (List (List ℕ) × List ClauseRule × List (Clause × List ℕ)) :=
  [
  (fourDimNineVertexFreshForwardStepAlphaPath, fourDimNineVertexFreshForwardStepAlphaRules, fourDimNineVertexFreshForwardStepAlphaSteps),
  (fourDimNineVertexFreshForwardStepBetaPath, fourDimNineVertexFreshForwardStepBetaRules, fourDimNineVertexFreshForwardStepBetaSteps),
  (fourDimNineVertexFreshForwardStepGammaPath, fourDimNineVertexFreshForwardStepGammaRules, fourDimNineVertexFreshForwardStepGammaSteps),
  (fourDimNineVertexFreshForwardStepDeltaPath, fourDimNineVertexFreshForwardStepDeltaRules, fourDimNineVertexFreshForwardStepDeltaSteps),
  (fourDimNineVertexFreshForwardStepEpsilonPath, fourDimNineVertexFreshForwardStepEpsilonRules, fourDimNineVertexFreshForwardStepEpsilonSteps),
  (fourDimNineVertexFreshForwardStepZetaPath, fourDimNineVertexFreshForwardStepZetaRules, fourDimNineVertexFreshForwardStepZetaSteps),
  (fourDimNineVertexFreshForwardStepEtaPath, fourDimNineVertexFreshForwardStepEtaRules, fourDimNineVertexFreshForwardStepEtaSteps)
]

theorem fourDimNineVertexFreshForwardStepCertificates_valid : verifyPathBatch 3 9 6 fourDimNineVertexFreshForwardStepCertificates = true := by
  simp [verifyPathBatch, fourDimNineVertexFreshForwardStepCertificates, fourDimNineVertexFreshForwardStepAlpha_valid, fourDimNineVertexFreshForwardStepBeta_valid, fourDimNineVertexFreshForwardStepGamma_valid, fourDimNineVertexFreshForwardStepDelta_valid, fourDimNineVertexFreshForwardStepEpsilon_valid, fourDimNineVertexFreshForwardStepZeta_valid, fourDimNineVertexFreshForwardStepEta_valid]

end TruthMines.FewFacetPolytopeDiameter
