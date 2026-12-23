import CasselsWeierstrassProjectiveOrderScratch
import CasselsWeierstrassTwistScratch
import CasselsWeierstrassPointResidueScratch

set_option autoImplicit false
noncomputable section

namespace CasselsWeierstrassDivisorActionsScratch

open WeierstrassCurve Affine IsDedekindDomain
open CasselsDegreeZeroOmitPointScratch CasselsWeierstrassClosedPointEquivScratch
open CasselsWeierstrassAffineDivisorExactScratch CasselsWeierstrassAffineDedekindScratch
open CasselsWeierstrassProjectiveDivisorExactScratch CasselsWeierstrassProjectiveOrderScratch
open CasselsWeierstrassTranslatedOrderScratch CasselsWeierstrassInfinityValuationScratch
open CasselsWeierstrassFunctionFieldMapScratch CasselsWeierstrassTranslationScratch
open CasselsWeierstrassTranslationNaturalityScratch CasselsWeierstrassTwistScratch
open CasselsWeierstrassPointResidueScratch
open scoped Classical WithZero

variable {B : Type} [AddCommGroup B]
local notation "Div" => B →₀ ℤ

def divisorPointSum : Div →+ B :=
  (Finsupp.linearCombination ℤ (fun x : B => x)).toAddMonoidHom

@[simp]
theorem divisorPointSum_single (P : B) (n : ℤ) :
    divisorPointSum (Finsupp.single P n) = n • P := by
  exact Finsupp.linearCombination_single ℤ (v := fun x : B => x) n P

/-- An affine permutation of points changes the sum by the degree
times its translation part. This is why degree zero is essential. -/
theorem divisorPointSum_push (a : B) (u : B →+ B) (D : Div) :
    divisorPointSum (Finsupp.mapDomain (fun P => a+u P) D) =
      degree B D • a + u (divisorPointSum D) := by
  let s : ℤ →+ B :=
    { toFun := fun n => n • a
      map_zero' := zero_zsmul a
      map_add' := fun m n => add_zsmul a m n }
  have h : divisorPointSum.comp (Finsupp.mapDomain.addMonoidHom (fun P => a+u P)) =
      s.comp (degree B) + u.comp divisorPointSum := by
    apply Finsupp.addHom_ext
    intro P n
    change divisorPointSum (Finsupp.mapDomain (fun P => a+u P) (Finsupp.single P n)) =
      degree B (Finsupp.single P n) • a + u (divisorPointSum (Finsupp.single P n))
    rw [Finsupp.mapDomain_single,divisorPointSum_single,degree_single,
      divisorPointSum_single,zsmul_add,map_zsmul]
  exact DFunLike.congr_fun h D

/-- Push a degree-zero finite divisor forward along a point
permutation. In applications the permutation is the actual twisted
Galois action on the geometric points. -/
def pushDegreeZero (e : B ≃ B) :
    AddMonoidHom.ker (degree B) →+ AddMonoidHom.ker (degree B) :=
  (((Finsupp.domCongr e).toAddMonoidHom).comp (degree B).ker.subtype).codRestrict _
    (fun D => by change degree B ((Finsupp.domCongr e) D.val) = 0
                 rw [Finsupp.domCongr_apply,Finsupp.equivMapDomain_eq_mapDomain,degree_mapDomain]
                 exact D.prop)

theorem pushDegreeZero_apply (e : B ≃ B) (D : AddMonoidHom.ker (degree B)) (P : B) :
    (pushDegreeZero e D).val P = D.val (e.symm P) := by
  change (Finsupp.domCongr e D.val) P = _
  simp [Finsupp.domCongr]

section PointSum
variable {F : Type} [Field F] [IsAlgClosed F] (V : WeierstrassCurve.Affine F) [V.IsElliptic]
local notation "A" => V.CoordinateRing
local notation "E" => V.Point
local notation "D₀" => AddMonoidHom.ker (degree E)
local instance : IsDedekindDomain A := coordinateRing_isDedekindDomain V

def onePointDifference (P : E) (n : ℤ) : D₀ :=
  ⟨Finsupp.single P n - Finsupp.single 0 n,by
    change degree E _ = 0
    rw [map_sub,degree_single,degree_single,sub_self]⟩

private theorem pointDiff_restriction (P : {P : E // P ≠ 0}) (n : ℤ) :
    projectiveToAffine V (onePointDifference V P.val n) =
      Finsupp.single (affinePointPrimeEquiv V P) n := by
  ext q
  let e := affinePointPrimeEquiv V
  let Q := e.symm q
  have hq : q = e Q := (e.apply_symm_apply q).symm
  rw [hq]
  change (Finsupp.domCongr e ((restrictAway (0 : E)) (onePointDifference V P.val n))) (e Q) =
    Finsupp.single (e P) n (e Q)
  rw [Finsupp.domCongr_apply,Finsupp.equivMapDomain_apply,Equiv.symm_apply_apply,
    restrictAway_apply]
  change (Finsupp.single P.val n - Finsupp.single (0 : E) n) Q.val =
    Finsupp.single (e P) n (e Q)
  rw [Finsupp.sub_apply,Finsupp.single_eq_of_ne Q.prop,sub_zero]
  by_cases h : Q = P
  · rw [h,Finsupp.single_eq_same,Finsupp.single_eq_same]
  · rw [Finsupp.single_eq_of_ne (fun hp => h (Subtype.ext hp)),
      Finsupp.single_eq_of_ne (fun hp => h (e.injective hp))]

theorem projectiveSum_eq_divisorPointSum (D : D₀) :
    projectiveSum V D = divisorPointSum D.val := by
  let e := projectiveToAffine V
  have he : (projectiveSum V).comp e.symm.toAddMonoidHom =
      (divisorPointSum.comp (degree E).ker.subtype).comp e.symm.toAddMonoidHom := by
    apply Finsupp.addHom_ext
    intro p n
    let P := (affinePointPrimeEquiv V).symm p
    have hP := pointDiff_restriction V P n
    change e (onePointDifference V P.val n) = _ at hP
    rw [(affinePointPrimeEquiv V).apply_symm_apply p] at hP
    have hS : e.symm (Finsupp.single p n) = onePointDifference V P.val n :=
      e.symm_apply_eq.mpr hP.symm
    change projectiveSum V (e.symm (Finsupp.single p n)) =
      divisorPointSum (e.symm (Finsupp.single p n)).val
    calc
      _ = sumPoint V (Finsupp.single p n) := by
        change sumPoint V (e (e.symm (Finsupp.single p n))) = _
        rw [e.apply_symm_apply]
      _ = n • P.val := sumPoint_single V p n
      _ = divisorPointSum (e.symm (Finsupp.single p n)).val := by
        rw [hS]
        change n • P.val = divisorPointSum (Finsupp.single P.val n - Finsupp.single 0 n)
        rw [map_sub,divisorPointSum_single,divisorPointSum_single,zsmul_zero,sub_zero]
  have h := DFunLike.congr_fun he (e D)
  change projectiveSum V (e.symm (e D)) = divisorPointSum (e.symm (e D)).val at h
  rwa [e.symm_apply_apply] at h

end PointSum

variable {K F : Type} [Field K] [Field F] [IsAlgClosed F] [Algebra K F]
variable (W : WeierstrassCurve.Affine K) [W.IsElliptic]
local notation "V" => W.baseChange F
local notation "L" => Affine.FunctionField V
local notation "E" => Affine.Point V
local notation "D₀" => AddMonoidHom.ker (degree E)
local notation "G" => Gal(F/K)

local instance : (W.baseChange F).IsElliptic :=
  inferInstanceAs (W.map (algebraMap K F)).IsElliptic

def twistPointPerm (a : PointCocycle (F := F) W) (g : G) : E ≃ E :=
  letI := twistPointAction W a
  MulAction.toPerm g

@[simp]
theorem twistPointPerm_apply (a : PointCocycle (F := F) W) (g : G) (P : E) :
    twistPointPerm W a g P = a.toFun g + pointCoeff W g P := rfl

theorem projectiveSum_twist (a : PointCocycle (F := F) W) (g : G) (D : D₀) :
    projectiveSum V (pushDegreeZero (twistPointPerm W a g) D) =
      pointCoeff W g (projectiveSum V D) := by
  rw [projectiveSum_eq_divisorPointSum,projectiveSum_eq_divisorPointSum]
  change divisorPointSum (Finsupp.domCongr (twistPointPerm W a g) D.val) = _
  rw [Finsupp.domCongr_apply,Finsupp.equivMapDomain_eq_mapDomain]
  change divisorPointSum (Finsupp.mapDomain (fun P => a.toFun g+pointCoeff W g P) D.val) = _
  rw [divisorPointSum_push,D.prop,zero_zsmul,zero_add]

private theorem valuation_coefficient_point (g : G) (P : E) (f : L) :
    valuationAtPoint V (pointCoeff W g P) (functionFieldMap W g.toAlgHom f) =
      valuationAtPoint V P f := by
  change infinityValuation V (translationHom V (pointCoeff W g P) (functionFieldMap W g.toAlgHom f)) =
    infinityValuation V (translationHom V P f)
  rw [← functionFieldMap_translation_apply,infinity_functionFieldMap]

private theorem valuation_affine_point (g : G) (A P : E) (f : L) :
    valuationAtPoint V (A + pointCoeff W g P)
      (translationHom V (-A) (functionFieldMap W g.toAlgHom f)) =
      valuationAtPoint V P f := by
  rw [pointValuation_translation,add_comm A (pointCoeff W g P),add_assoc,add_neg_cancel,
    add_zero,valuation_coefficient_point]

/-- The order formula for the semilinear affine action. It also
applies to local decomposition and absolute restriction actions. -/
theorem projectivePrincipal_affine (g : G) (A : E) (e : E ≃ E)
    (he : ∀ P, e P = A + pointCoeff W g P) (f : Lˣ) :
    projectivePrincipal V (Additive.ofMul
      (Units.map ((translationHom V (-A)).toRingHom.comp (functionFieldMap W g.toAlgHom)) f)) =
      pushDegreeZero e (projectivePrincipal V (Additive.ofMul f)) := by
  apply Subtype.ext
  ext P
  rw [projectivePrincipal_apply_eq_neg_log,pushDegreeZero_apply,projectivePrincipal_apply_eq_neg_log]
  have hV := valuation_affine_point W g A (e.symm P) (f : L)
  rw [← he,e.apply_symm_apply] at hV
  exact congrArg (fun x : ℤᵐ⁰ => -WithZero.log x) hV

/-- Genuine principal divisors intertwine the function action and the
twisted pushforward of geometric points. This includes the origin. -/
theorem projectivePrincipal_twist (a : PointCocycle (F := F) W) (g : G) (f : Lˣ) :
    projectivePrincipal V (Additive.ofMul (Units.map (twistFunctionHom W a g) f)) =
      pushDegreeZero (twistPointPerm W a g) (projectivePrincipal V (Additive.ofMul f)) :=
  projectivePrincipal_affine W g (a.toFun g) (twistPointPerm W a g) (twistPointPerm_apply W a g) f

#print axioms projectiveSum_eq_divisorPointSum
#print axioms projectiveSum_twist
#print axioms projectivePrincipal_twist

end CasselsWeierstrassDivisorActionsScratch
