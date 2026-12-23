import CasselsTwistedLineCochainScratch
import CasselsWeierstrassGeometricLineDivisorScratch
import CasselsWeierstrassDivisorActionsScratch
import CasselsScalarObstructionLiftScratch
import CasselsNativeUnitPrimitiveScratch
import Mathlib.Algebra.Group.Action.Units

set_option autoImplicit false
noncomputable section

namespace CasselsGeometricLineScalarCocycleScratch

open WeierstrassCurve Affine MulAction
open CasselsWeierstrassRestrictedTwistScratch CasselsWeierstrassAnyTranslationNaturalityScratch
open CasselsWeierstrassAnyTranslationScratch CasselsWeierstrassFunctionFieldMapScratch
open CasselsFiniteWeierstrassLineDivisorScratch
open CasselsTwistedLineCochainScratch CasselsWeierstrassGeometricLineDivisorScratch
open CasselsWeierstrassDivisorActionsScratch CasselsDegreeZeroOmitPointScratch
open CasselsWeierstrassProjectiveDivisorExactScratch
open CasselsScalarObstructionLiftScratch CasselsNativeUnitPrimitiveScratch
open CasselsWeierstrassTwistScratch (pointCoeff)
open scoped Classical

variable {K F : Type} [Field K] [Field F] [Algebra K F]
variable (W : WeierstrassCurve.Affine K) [W.IsElliptic]
local notation "V" => W.baseChange F
local notation "G" => Gal(F/K)
local notation "L" => Affine.FunctionField V
local notation "E" => Affine.Point V
local notation "D₀" => AddMonoidHom.ker (degree E)

local instance : (W.baseChange F).IsElliptic :=
  inferInstanceAs (W.map (algebraMap K F)).IsElliptic

abbrev C := PointCocycle W (MonoidHom.id G)

@[instance_reducible]
def rationalUnitAction (a : C (F := F) W) : MulDistribMulAction G Lˣ :=
  letI := twistAction W (MonoidHom.id G) a
  Units.mulDistribMulActionRight

variable [IsAlgClosed F]

private def oldCocycle (a : C (F := F) W) : CasselsWeierstrassTwistScratch.PointCocycle (F := F) W :=
  ⟨a.toFun,a.mul'⟩

private abbrev perm (a : C (F := F) W) (g : G) :=
  twistPointPerm W (oldCocycle W a) g

private theorem perm_apply (a : C (F := F) W) (g : G) (P : E) :
    perm W a g P = a.toFun g + pointCoeff W g P :=
  twistPointPerm_apply W (oldCocycle W a) g P

/-- Push forward degree-zero divisors via the actual point action of
the twist, as a genuine additive representation. -/
def twistedDivAction (a : C (F := F) W) : G →* AddMonoid.End D₀ where
  toFun g := pushDegreeZero (perm W a g)
  map_one' := AddMonoidHom.ext fun D => by
    apply Subtype.ext
    ext P
    rw [pushDegreeZero_apply]
    letI := CasselsWeierstrassTwistScratch.twistPointAction W (oldCocycle W a)
    change D.val ((1 : G)⁻¹ • P) = D.val P
    rw [inv_one,one_smul]
  map_mul' g h := AddMonoidHom.ext fun D => by
    apply Subtype.ext
    ext P
    change (pushDegreeZero (perm W a (g*h)) D).val P =
      (pushDegreeZero (perm W a g) (pushDegreeZero (perm W a h) D)).val P
    rw [pushDegreeZero_apply,pushDegreeZero_apply,pushDegreeZero_apply]
    letI := CasselsWeierstrassTwistScratch.twistPointAction W (oldCocycle W a)
    change D.val ((g*h)⁻¹ • P) = D.val (h⁻¹ • (g⁻¹ • P))
    rw [mul_inv_rev,mul_smul]

private theorem twistedDivAction_pointDiv (a : C (F := F) W) (g : G) (P : E) :
    twistedDivAction W a g (pointDiv V P) =
      pointDiv V (a.toFun g + pointCoeff W g P) - pointDiv V (a.toFun g) := by
  apply Subtype.ext
  change (Finsupp.domCongr (perm W a g))
    ((Finsupp.single P 1 - Finsupp.single 0 1) : E →₀ ℤ) =
    ((Finsupp.single (a.toFun g + pointCoeff W g P) 1 - Finsupp.single 0 1) -
      (Finsupp.single (a.toFun g) 1 - Finsupp.single 0 1))
  simp only [map_sub,Finsupp.domCongr_apply,Finsupp.equivMapDomain_eq_mapDomain,
    Finsupp.mapDomain_single,perm_apply,map_zero,add_zero]
  change _ = (Finsupp.single _ 1 - Finsupp.single 0 1) -
    (Finsupp.single _ 1 - Finsupp.single 0 1)
  abel

/-- The principal divisor of the explicit line-ratio lift is exactly
the first inhomogeneous coboundary of the chosen point divisors. -/
theorem lineCochain_principal (a b : C (F := F) W) (g h : G) :
    projectivePrincipal V (Additive.ofMul (lineCochain W (MonoidHom.id G) a b g h)) =
      d₁ (twistedDivAction W a) (fun g => pointDiv V (-b.toFun g)) g h := by
  let c := pointCoeff W g (b.toFun h)
  have he : (a.toFun g-c) + -b.toFun g = a.toFun g + -(b.toFun g+c) :=
    endpoint_sum W (MonoidHom.id G) a b g h
  have hb : b.toFun (g*h) = b.toFun g+c := b.mul' g h
  change projectivePrincipal V (Additive.ofMul
    (lineUnit V (a.toFun g-c) (-b.toFun g) / lineUnit V (a.toFun g) (-(b.toFun g+c)))) = _
  rw [fourPoint_projectivePrincipal V _ _ _ _ he]
  rw [d₁,twistedDivAction_pointDiv,map_neg,hb]
  change _ = (pointDiv V (a.toFun g + -c) - pointDiv V (a.toFun g)) -
    pointDiv V (-(b.toFun g+c)) + pointDiv V (-b.toFun g)
  rw [show a.toFun g + -c = a.toFun g-c by abel]
  abel

private theorem projected_action (a : C (F := F) W) (g : G) (f : Lˣ) :
    letI := rationalUnitAction W a
    projectivePrincipal V (Additive.ofMul (g • f)) =
      twistedDivAction W a g (projectivePrincipal V (Additive.ofMul f)) := by
  letI := rationalUnitAction W a
  have hMaps : twistMap W (MonoidHom.id G) a g =
      CasselsWeierstrassTwistScratch.twistFunctionHom W (oldCocycle W a) g := by
    unfold twistMap CasselsWeierstrassTwistScratch.twistFunctionHom
    change (translationHom V (-a.toFun g)).toRingHom.comp (functionFieldMap W g.toAlgHom) = _
    rw [translationHom_eq_closed]
    rfl
  have hUnits : g • f =
      Units.map (CasselsWeierstrassTwistScratch.twistFunctionHom W (oldCocycle W a) g).toMonoidHom f :=
    Units.ext (DFunLike.congr_fun hMaps f.val)
  rw [hUnits]
  exact projectivePrincipal_twist W (oldCocycle W a) g f

/-- The geometric boundary of the actual line cochain is a scalar
unit, since its genuine projective divisor is zero. -/
theorem lineCochain_boundary_is_scalar (a b : C (F := F) W) (g h k : G) :
    letI := rationalUnitAction W a
    ∃ c : Fˣ, Units.map (algebraMap F L).toMonoidHom c =
      differential2 (MulDistribMulAction.toMulAut G Lˣ) (lineCochain W (MonoidHom.id G) a b) g h k := by
  letI := rationalUnitAction W a
  let f := lineCochain W (MonoidHom.id G) a b
  apply (projectivePrincipal_zero_iff_constants V _).1
  change projectivePrincipal V (Additive.ofMul
    ((g • f h k) * (f (g*h) k)⁻¹ * f g (h*k) * (f g h)⁻¹)) = 0
  simp only [ofMul_mul,ofMul_inv,map_add,map_neg,projected_action,lineCochain_principal,f]
  simpa only [d₂,sub_eq_add_neg] using d₂_d₁ (twistedDivAction W a) (fun g => pointDiv V (-b.toFun g)) g h k

#print axioms lineCochain_principal
#print axioms lineCochain_boundary_is_scalar

end CasselsGeometricLineScalarCocycleScratch
