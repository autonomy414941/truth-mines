import CasselsActualShaLineWitnessScratch
import CasselsTateCoherentArchLiftScratch
import CasselsTateNativeResidualFamilyScratch

set_option autoImplicit false
noncomputable section

namespace CasselsTateActualShaResiduesScratch

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.CFT TruthMines.Core.NumberTheory.Transcendence
open TruthMines.Core.NumberTheory.EllipticArithmetic TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology
open WeierstrassCurve Affine CategoryTheory Rep groupCohomology
open CasselsWeierstrassRestrictedTwistScratch CasselsWeierstrassCompletionTwistScratch
open CasselsGeometricLocalResidualScratch CasselsTwistedLineCochainScratch
open CasselsActualShaLineWitnessScratch CasselsCorrectedLineCocycleScratch
open CasselsGlobalBrauerReciprocityScratch CasselsTateNativeResidualFamilyScratch
open CasselsTateCoherentArchLiftScratch CasselsGlobalPointFiniteStageScratch
open CasselsNativeShaFiniteRepresentationScratch
open scoped Classical WeierstrassCurve.Affine

attribute [local instance] qbAlg stageDecidableEq

section Stage

variable {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
variable (W : WeierstrassCurve.Affine K) [W.IsElliptic]
variable (j : K ≤ L) [(GKrel K L).Normal] (lift : ArchLift j)

def HasFiniteLineEvaluation :
    letI := incAlg j
    letI := galoisRel j
    (a b : PointCocycle W (MonoidHom.id Gal(L/K))) → Prop :=
  letI := incAlg j
  letI := galoisRel j
  fun a b => ∃ (f : cocycles₂ (twistUnitRep W (MonoidHom.id Gal(L/K)) a))
      (t : Gal(L/K) → Gal(L/K) → Lˣ) (r : NativeScalarFamily j lift),
    (∀ g h, f (g,h) = Additive.ofMul (lineCochain W (MonoidHom.id Gal(L/K)) a b g h /
      Units.map (algebraMap L (W.baseChange L).FunctionField).toMonoidHom (t g h))) ∧
    IsResidualFamily j lift W a f r ∧ (Function.support (nativeValues j lift r)).Finite

/-- Actual corrected line data, on a stage realizing both local
trivializations, has genuine local Brauer classes and a finite sum. -/
theorem HasCorrectedLine.finiteLineEvaluation :
    letI := incAlg j
    letI := galoisRel j
    ∀ (a b : PointCocycle W (MonoidHom.id Gal(L/K))),
      (∀ w : Place L, hasLocalTwistedPoint W a w ∧ hasLocalTwistedPoint W b w) →
      HasCorrectedLine W a b → HasFiniteLineEvaluation W j lift a b := by
  letI := incAlg j
  letI := galoisRel j
  intro a b hLocal hLine
  let B := twistUnitRep W (MonoidHom.id Gal(L/K)) a
  obtain ⟨t,ht⟩ := hLine
  let f : cocycles₂ B := lineH2Cocycle W a b t ht
  have hf (g h : Gal(L/K)) : f (g,h) =
      Additive.ofMul (lineCochain W (MonoidHom.id Gal(L/K)) a b g h /
        Units.map (algebraMap L (W.baseChange L).FunctionField).toMonoidHom (t g h)) := rfl
  obtain ⟨r,hr⟩ := (exists_unique_residual_family W a b f
      (fun w => (hLocal w).1) (fun w => (hLocal w).2) t hf (nativeUpperPlace j lift)).exists
  exact ⟨f,t,r,hf,hr,actual_residual_normalization_finite_support j lift W r a f hr⟩

end Stage

variable (K : IntermediateField ℚ ℂ) [NumberField K]
variable (W : WeierstrassCurve K) [W.IsElliptic]

/-- Every pair of actual all-place Sha classes admits a genuine
finite-support line evaluation on a common finite stage. The
statement retains the representing point cocycles, rather than
identifying evaluations before proving choice independence. -/
theorem exists_actual_Sha_finite_line_evaluation (x y : pointSha K W) :
    ∃ z z' : cocycles₁ (pointRep W),
      H1π (pointRep W) z =
        (discreteH1Comparison (pointRep W) (locallyConstant_pointOrbit W) x.val).val ∧
      H1π (pointRep W) z' =
        (discreteH1Comparison (pointRep W) (locallyConstant_pointOrbit W) y.val).val ∧
      ∃ T : IntermediateField ℚ ℂ, ∃ hT : NumberField T, ∃ j : K ≤ T, ∃ hn : (GKrel K T).Normal,
        letI := hT
        letI := hn
        letI := incAlg j
        letI := galoisRel j
        ∃ a b : PointCocycle W.toAffine (MonoidHom.id Gal(T/K)),
          (∀ g : GK K, pointInclusion W j (a.toFun (restrictRel j g)) = z g) ∧
          (∀ g : GK K, pointInclusion W j (b.toFun (restrictRel j g)) = z' g) ∧
          (∀ w : Place T, hasLocalTwistedPoint W.toAffine a w ∧ hasLocalTwistedPoint W.toAffine b w) ∧
          HasFiniteLineEvaluation W.toAffine j (coherentArchLift j) a b := by
  obtain ⟨z,z',hz,hz',T,hT,j,hn,a,b,ha,hb,hLocal,hLine⟩ :=
    exists_actual_Sha_corrected_line K W x y
  letI := hT
  letI := hn
  letI := incAlg j
  letI := galoisRel j
  exact ⟨z,z',hz,hz',T,hT,j,hn,a,b,ha,hb,hLocal,
    HasCorrectedLine.finiteLineEvaluation W.toAffine j (coherentArchLift j) a b hLocal hLine⟩

#print axioms exists_actual_Sha_finite_line_evaluation

end CasselsTateActualShaResiduesScratch
