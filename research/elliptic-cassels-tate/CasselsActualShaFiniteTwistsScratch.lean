import CasselsNativeShaFiniteRepresentationScratch
import CasselsFiniteTwistLocalTrivialityScratch
import CasselsScalarObstructionFiniteTwistsScratch

set_option autoImplicit false
noncomputable section

namespace CasselsActualShaFiniteTwistsScratch

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.EllipticArithmetic TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology
open TruthMines.Core.NumberTheory.Transcendence
open CasselsGlobalPointFiniteStageScratch CasselsWeierstrassRestrictedTwistScratch
open CasselsNativeShaFiniteRepresentationScratch CasselsFiniteTwistLocalTrivialityScratch
open CasselsWeierstrassCompletionTwistScratch
open WeierstrassCurve Affine CategoryTheory Rep groupCohomology
open scoped WeierstrassCurve.Affine

attribute [local instance] qbAlg stageDecidableEq

variable (K : IntermediateField ℚ ℂ) [NumberField K]
variable (W : WeierstrassCurve K) [W.IsElliptic]

/-- The unchanged native absolute Sha class has an actual finite
point cocycle whose associated twist has a point over each upper
completion. The original comparison is retained on the nose. -/
theorem exists_locally_trivial_finite_Sha_twist (x : pointSha K W) :
    ∃ z : cocycles₁ (pointRep W),
      H1π (pointRep W) z =
        (discreteH1Comparison (pointRep W) (locallyConstant_pointOrbit W) x.val).val ∧
      ∃ C : IntermediateField ℚ ℂ, ∃ hC : NumberField C, ∃ h : K ≤ C, ∃ hN : (GKrel K C).Normal,
        letI := hC
        letI := hN
        letI := incAlg h
        letI := galoisRel h
        ∃ a : PointCocycle W.toAffine (MonoidHom.id Gal(C/K)),
          (∀ g : GK K, pointInclusion W h (a.toFun (restrictRel h g)) = z g) ∧
          ∀ w : Place C, hasLocalTwistedPoint W.toAffine a w := by
  obtain ⟨z,hz,hLocal,C,hC,h,hN,a,ha⟩ := exists_native_Sha_finite_point_stage K W x
  letI := hC
  letI := hN
  letI := incAlg h
  letI := galoisRel h
  refine ⟨z,hz,C,hC,h,hN,a,ha,fun w => ?_⟩
  let v := w.comap (algebraMap K C)
  exact finite_twistPoint_of_absolute_coboundary W h z a ha v w rfl (hLocal v)

private theorem nativePointCocycle_law (z : cocycles₁ (pointRep W)) :
    ∀ g h, (show GeometricPoints W from z (g*h)) =
      (show GeometricPoints W from z g) + pointGaloisMap W g (z h) := by
  intro g h
  have hh := ((mem_cocycles₁_iff z).1 z.prop g h)
  have hv : z (g*h) = z g + (pointRep W).ρ g (z h) :=
    hh.trans (add_comm ((pointRep W).ρ g (z h)) (z g))
  refine hv.trans ?_
  exact congrArg (fun d : DecidableEq qbar =>
    @Affine.Point.add qbar _ (W.toAffine.baseChange qbar) d (z g) (pointGaloisMap W g (z h)))
    (Subsingleton.elim _ _)

/-- Both unchanged absolute Sha inputs admit finite locally trivial
models over the same number field, for use in the homogeneous-space
formula. This does not replace Sha by a subgroup at a fixed level. -/
theorem exists_common_locally_trivial_finite_Sha_twists (x y : pointSha K W) :
    ∃ z z' : cocycles₁ (pointRep W),
      H1π (pointRep W) z =
        (discreteH1Comparison (pointRep W) (locallyConstant_pointOrbit W) x.val).val ∧
      H1π (pointRep W) z' =
        (discreteH1Comparison (pointRep W) (locallyConstant_pointOrbit W) y.val).val ∧
      ∃ C : IntermediateField ℚ ℂ, ∃ hC : NumberField C, ∃ h : K ≤ C, ∃ hN : (GKrel K C).Normal,
        letI := hC
        letI := hN
        letI := incAlg h
        letI := galoisRel h
        ∃ a b : PointCocycle W.toAffine (MonoidHom.id Gal(C/K)),
          (∀ g : GK K, pointInclusion W h (a.toFun (restrictRel h g)) = z g) ∧
          (∀ g : GK K, pointInclusion W h (b.toFun (restrictRel h g)) = z' g) ∧
          ∀ w : Place C, hasLocalTwistedPoint W.toAffine a w ∧ hasLocalTwistedPoint W.toAffine b w := by
  obtain ⟨z,hLC,hz,hLocal⟩ := exists_native_Sha_point_cocycle K W x
  obtain ⟨z',hLC',hz',hLocal'⟩ := exists_native_Sha_point_cocycle K W y
  let c (g : GK K) : GeometricPoints W := z g
  let c' (g : GK K) : GeometricPoints W := z' g
  obtain ⟨C,hC,h,hN,a,b,ha,hb⟩ :=
    exists_common_finite_global_point_cocycles W c c' hLC hLC'
      (nativePointCocycle_law K W z) (nativePointCocycle_law K W z')
  letI := hC
  letI := hN
  letI := incAlg h
  letI := galoisRel h
  refine ⟨z,z',hz,hz',C,hC,h,hN,a,b,ha,hb,fun w => ?_⟩
  let v := w.comap (algebraMap K C)
  exact ⟨finite_twistPoint_of_absolute_coboundary W h z a ha v w rfl (hLocal v),
    finite_twistPoint_of_absolute_coboundary W h z' b hb v w rfl (hLocal' v)⟩

#print axioms exists_locally_trivial_finite_Sha_twist
#print axioms exists_common_locally_trivial_finite_Sha_twists

end CasselsActualShaFiniteTwistsScratch
