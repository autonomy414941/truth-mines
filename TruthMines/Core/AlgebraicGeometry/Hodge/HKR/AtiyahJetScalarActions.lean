module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.AtiyahPrincipalParts
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.SignedBarResolution

/-! # Commuting scalar actions for coefficients on the first diagonal neighborhood
We use the second endpoint to tensor and the ambient quotient for its remaining action.
-/
@[expose] public noncomputable section
open CategoryTheory
open scoped TensorProduct
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah
open DiagonalDegreeOne SignedBar
universe u
variable {k : Type u} [CommRing k] (A : CommAlgCat.{u} k)

/-- The second projection of the first infinitesimal diagonal neighborhood. -/
def rightJetEntry : A →+* principalParts k A :=
  (Ideal.Quotient.mk _).comp
    (Algebra.TensorProduct.includeRight : A →ₐ[k] Envelope k A).toRingHom

local instance rightJetAlgebra : Algebra A (principalParts k A) :=
  (rightJetEntry A).toAlgebra

-- Suppress the unrelated default module action inherited from the left endpoint.
local instance rightJetModule : Module A (principalParts k A) :=
  @Algebra.toModule A (principalParts k A) _ _ (rightJetAlgebra A)

local instance rightJetDistrib : DistribMulAction A (principalParts k A) :=
  (rightJetModule A).toDistribMulAction

local instance rightJetSMul : SMul A (principalParts k A) := (rightJetAlgebra A).toSMul

attribute [local instance] rightJetAlgebra rightJetModule rightJetDistrib rightJetSMul

local instance envelopeJetAlg : Algebra (envelopeAlg A) (principalParts k A) :=
  (show envelopeAlg A →+* principalParts k A from
    (Ideal.Quotient.mk ((KaehlerDifferential.ideal k A)^2) : Envelope k A →+* _)).toAlgebra

local instance envelopeJetComm : SMulCommClass A (envelopeAlg A) (principalParts k A) where
  smul_comm a s p := by
    simp only [Algebra.smul_def]
    exact mul_left_comm _ _ _

local instance groundJetComm : SMulCommClass A k (principalParts k A) where
  smul_comm a s p := by
    simp only [Algebra.smul_def]
    exact mul_left_comm _ _ _

local instance groundEnvelopeJetTower : IsScalarTower k (envelopeAlg A) (principalParts k A) := by
  apply IsScalarTower.of_algebraMap_eq
  intro s
  exact ((Ideal.Quotient.mkₐ k ((KaehlerDifferential.ideal k A)^2)).commutes s).symm

local instance groundRightJetTower : IsScalarTower k A (principalParts k A) := by
  apply IsScalarTower.of_algebraMap_eq
  intro s
  exact (((Ideal.Quotient.mkₐ k ((KaehlerDifferential.ideal k A)^2)).comp
    (Algebra.TensorProduct.includeRight : A →ₐ[k] Envelope k A)).commutes s).symm

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah
