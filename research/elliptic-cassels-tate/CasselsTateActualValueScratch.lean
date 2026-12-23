import CasselsTateActualShaResiduesScratch
import CasselsTateSameStagePairingScratch

set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section

namespace CasselsTateActualValueScratch

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Transcendence
open TruthMines.Core.NumberTheory.EllipticArithmetic TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology
open WeierstrassCurve Affine CategoryTheory Rep groupCohomology
open CasselsWeierstrassRestrictedTwistScratch CasselsWeierstrassCompletionTwistScratch
open CasselsGeometricLocalResidualScratch CasselsTateActualShaResiduesScratch
open CasselsTateCoherentArchLiftScratch CasselsTateNativeResidualFamilyScratch
open CasselsGlobalPointFiniteStageScratch CasselsGlobalBrauerReciprocityScratch
open CasselsTateSameStagePairingScratch CasselsRationalCircleTorsionScratch
open scoped Classical WeierstrassCurve.Affine
attribute [local instance] qbAlg stageDecidableEq

variable {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
variable (W : WeierstrassCurve K) [W.IsElliptic]
variable (j : K ≤ L) [(GKrel K L).Normal]

def IsLineValue (v : rationalModIntegers) :
    letI := incAlg j
    letI := galoisRel j
    (a b : PointCocycle W.toAffine (MonoidHom.id Gal(L/K))) → Prop :=
  letI := incAlg j
  letI := galoisRel j
  fun a b => ∃ (f : cocycles₂ (twistUnitRep W.toAffine (MonoidHom.id Gal(L/K)) a))
      (t : Gal(L/K) → Gal(L/K) → Lˣ) (r : NativeScalarFamily j (coherentArchLift j)),
    IsCorrectedLine W.toAffine a b f t ∧
    IsResidualFamily j (coherentArchLift j) W.toAffine a f r ∧
    lineSum j (coherentArchLift j) r = v

def Represents (x : pointSha K W) :
    letI := incAlg j
    letI := galoisRel j
    PointCocycle W.toAffine (MonoidHom.id Gal(L/K)) → Prop :=
  letI := incAlg j
  letI := galoisRel j
  fun a => ∃ z : cocycles₁ (pointRep W),
    H1π (pointRep W) z =
      (discreteH1Comparison (pointRep W) (locallyConstant_pointOrbit W) x.val).val ∧
    ∀ g : GK K, pointInclusion W j (a.toFun (restrictRel j g)) = z g

/-- The classical cochain formula, on actual Sha classes. Existence
and choice independence are separate statements. -/
def IsCasselsTateValue (x y : pointSha K W) (v : rationalModIntegers) : Prop :=
  ∃ T : IntermediateField ℚ ℂ, ∃ hT : NumberField T, ∃ j : K ≤ T, ∃ hn : (GKrel K T).Normal,
    letI := hT
    letI := hn
    letI := incAlg j
    letI := galoisRel j
    ∃ a b : PointCocycle W.toAffine (MonoidHom.id Gal(T/K)),
      Represents W j x a ∧ Represents W j y b ∧
      (∀ w : Place T, hasLocalTwistedPoint W.toAffine a w ∧ hasLocalTwistedPoint W.toAffine b w) ∧
      IsLineValue W j v a b

theorem exists_casselsTate_value (x y : pointSha K W) :
    ∃ v, IsCasselsTateValue W x y v := by
  obtain ⟨z,z',hz,hz',T,hT,j,hn,a,b,ha,hb,hl,f,t,r,hf,hr,_⟩ :=
    exists_actual_Sha_finite_line_evaluation K W x y
  letI := hT
  letI := hn
  letI := incAlg j
  letI := galoisRel j
  exact ⟨lineSum j (coherentArchLift j) r, T,hT,j,hn,a,b,⟨z,hz,ha⟩,⟨z',hz',hb⟩,hl,
    f,t,r,hf,hr,rfl⟩

#print axioms exists_casselsTate_value

end CasselsTateActualValueScratch
