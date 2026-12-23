import CasselsGlobalPointFiniteStageScratch
import TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer.Finite
import TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology

set_option autoImplicit false
noncomputable section

namespace CasselsNativeShaFiniteRepresentationScratch

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.EllipticArithmetic TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology
open TruthMines.Core.NumberTheory.Transcendence
open CasselsGlobalPointFiniteStageScratch CasselsWeierstrassRestrictedTwistScratch
open WeierstrassCurve Affine CategoryTheory Rep groupCohomology
open scoped WeierstrassCurve.Affine

variable (K : IntermediateField ℚ ℂ) [NumberField K]
variable (W : WeierstrassCurve K) [W.IsElliptic]

attribute [local instance] qbAlg

local instance : (W.toAffine.baseChange qbar).IsElliptic :=
  inferInstanceAs (W.toAffine.map (algebraMap K qbar)).IsElliptic

/-- Any native representative of an actual all-place Sha class
is an absolute point coboundary at each of its completions. -/
theorem native_Sha_point_local_coboundary (x : pointSha K W)
    (z : cocycles₁ (pointRep W))
    (hzClass : H1π (pointRep W) z =
      (discreteH1Comparison (pointRep W) (locallyConstant_pointOrbit W) x.val).val)
    (v : Place K) :
    ∃ P : (absPointRep K v.Completion W),
      ∀ s : Field.absoluteGaloisGroup v.Completion,
        (placePointCoeff K v W).hom (z (gkPlaceRestriction K v s)) =
          (absPointRep K v.Completion W).ρ s P - P := by
  let A := pointRep W
  let e := discreteH1Comparison A (locallyConstant_pointOrbit W)
  let B := absPointRep K v.Completion W
  let q := gkPlaceRestriction K v
  let f := placePointCoeff K v W
  let l := discreteH1Comparison B (absPointRep_locallyConstant K v.Completion W)
  have he := discreteH1Comparison_map q f (locallyConstant_pointOrbit W)
    (absPointRep_locallyConstant K v.Completion W) x.val
  change l (placePointH1Map K v W x.val) = mapContinuous q.toMonoidHom q.continuous_toFun f (e x.val) at he
  rw [x.prop v,map_zero] at he
  have hc := congrArg Subtype.val he.symm
  change groupCohomology.map q.toMonoidHom f 1 (e x.val).val = 0 at hc
  rw [← hzClass,H1π_comp_map_apply] at hc
  let z' := mapCocycles₁ q.toMonoidHom f z
  obtain ⟨P,hP⟩ := (H1π_eq_zero_iff z').1 hc
  refine ⟨P,fun s => ?_⟩
  have hv := congrFun hP s
  change B.ρ s P - P = (z' : Field.absoluteGaloisGroup v.Completion → B) s at hv
  rw [coe_mapCocycles₁] at hv
  exact hv.symm

/-- A single native locally constant representative of an actual
all-place Sha class and an actual local point primitive at each
place, using compatibility with the native restriction maps. -/
theorem exists_native_Sha_point_cocycle (x : pointSha K W) :
    ∃ z : cocycles₁ (pointRep W), IsLocallyConstant (fun g : GK K => z g) ∧
      H1π (pointRep W) z =
        (discreteH1Comparison (pointRep W) (locallyConstant_pointOrbit W) x.val).val ∧
      ∀ v : Place K, ∃ P : (absPointRep K v.Completion W),
        ∀ s : Field.absoluteGaloisGroup v.Completion,
          (placePointCoeff K v W).hom (z (gkPlaceRestriction K v s)) =
            (absPointRep K v.Completion W).ρ s P - P := by
  let A := pointRep W
  let e := discreteH1Comparison A (locallyConstant_pointOrbit W)
  obtain ⟨z,hz,hzClass⟩ := (mem_continuousClasses_iff A (e x.val).val).1 (e x.val).prop
  exact ⟨z,hz,hzClass,native_Sha_point_local_coboundary K W x z hzClass⟩

/-- The representative of an actual Sha class can consequently be
put over one genuine finite Galois extension. The displayed local
primitives are still in the absolute completion model here. -/
theorem exists_native_Sha_finite_point_stage (x : pointSha K W) :
    ∃ z : cocycles₁ (pointRep W),
      H1π (pointRep W) z =
        (discreteH1Comparison (pointRep W) (locallyConstant_pointOrbit W) x.val).val ∧
      (∀ v : Place K, ∃ P : (absPointRep K v.Completion W),
        ∀ s : Field.absoluteGaloisGroup v.Completion,
          (placePointCoeff K v W).hom (z (gkPlaceRestriction K v s)) =
            (absPointRep K v.Completion W).ρ s P - P) ∧
      ∃ C : IntermediateField ℚ ℂ, ∃ hC : NumberField C, ∃ h : K ≤ C, ∃ hN : (GKrel K C).Normal,
        letI := hC
        letI := hN
        letI := incAlg h
        letI := galoisRel h
        ∃ a : PointCocycle W.toAffine (MonoidHom.id Gal(C/K)),
          ∀ g : GK K, pointInclusion W h (a.toFun (restrictRel h g)) = z g := by
  obtain ⟨z,hLC,hz,hLocal⟩ := exists_native_Sha_point_cocycle K W x
  let a (g : GK K) : GeometricPoints W := z g
  refine ⟨z,hz,hLocal,exists_finite_global_point_cocycle W a hLC ?_⟩
  intro g h
  have hh := ((mem_cocycles₁_iff z).1 z.prop g h)
  have hv : z (g*h) = z g + (pointRep W).ρ g (z h) :=
    hh.trans (add_comm ((pointRep W).ρ g (z h)) (z g))
  refine hv.trans ?_
  exact congrArg (fun d : DecidableEq qbar =>
    @Affine.Point.add qbar _ (W.toAffine.baseChange qbar) d (a g) (pointGaloisMap W g (a h)))
    (Subsingleton.elim _ _)

#print axioms exists_native_Sha_point_cocycle
#print axioms exists_native_Sha_finite_point_stage

end CasselsNativeShaFiniteRepresentationScratch
