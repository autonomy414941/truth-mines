module

public import TruthMines.Results.JacobianConjecture.Statement
import TruthMines.Results.JacobianConjecture.JosephCentralTheorem
import TruthMines.Results.JacobianConjecture.Proposition43LaurentReduction
import TruthMines.Results.JacobianConjecture.CaseOneExclusion

/-!
# Proofs for the Planar Jacobian Conjecture at Degree Pair `(72, 108)`
-/

set_option autoImplicit false

namespace TruthMines.Results.JacobianConjecture

open TruthMines.JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian

public theorem laurentJosephAndCentralTheoremUnconditional :
    Claim.laurentJosephAndCentralTheoremUnconditional :=
  ⟨fun _ _ _ _ _ hgcd hsum _ _ _ hvP hc hPQ =>
      laurent_central_theorem hgcd hsum hvP hc hPQ,
   fun _ _ _ => joseph_lemma_fails_for_negative_weight⟩

public theorem esquinaThreeDirectionUnconditional :
    Claim.esquinaThreeDirectionUnconditional :=
  fun _ _ _ _ _ _ hc hPQ _ _ _ hm hb0 hb3 h1 h2 hendP =>
    esquina3_direction_unconditional hc hPQ hm hb0 hb3 h1 h2 hendP

public theorem prop43PolynomialLaurentReductionAndPreInversionAbExclusion :
    Claim.prop43PolynomialLaurentReductionAndPreInversionAbExclusion := by
  intro K _ _
  refine ⟨fun c P₁ Q₁ => ⟨invPowAut_involutive c P₁, laurentBracket_invPowAut c P₁ Q₁⟩,
    fun P₁ Q₁ ρ σ a b k enP enQ hgcd hsum hab hk hpair hendP hendQ => ?_,
    not_exists_preInversionAb_laurentKeller_pair,
    not_exists_preShearAb_laurentKeller_pair⟩
  obtain ⟨hk1, henP, henQ, hρσ, _, _⟩ :=
    prop43_laurent_face_endpoint_determination hgcd hsum hab hk hpair hendP hendQ
  exact ⟨hk1, henP, henQ, hρσ⟩

public theorem planarJacobianDegree72And108TwoCornerCaseOneExclusion :
    Claim.planarJacobianDegree72And108TwoCornerCaseOneExclusion :=
  fun _ _ _ => not_exists_caseOne_twoCorner_jacobian_counterexample

end TruthMines.Results.JacobianConjecture
