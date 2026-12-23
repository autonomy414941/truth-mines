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
open CasselsWeierstrassTwistScratch (pointCoeff pointCoeff_one pointCoeff_mul)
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

variable {Γ : Type} [Group Γ]
variable (σ : Γ →* Gal(F/K))

@[instance_reducible]
def restrictedRationalUnitAction (a : PointCocycle (F := F) W σ) : MulDistribMulAction Γ Lˣ :=
  letI := twistAction W σ a
  Units.mulDistribMulActionRight

@[instance_reducible]
def rationalUnitAction (a : C (F := F) W) : MulDistribMulAction G Lˣ :=
  restrictedRationalUnitAction W (MonoidHom.id G) a

variable [IsAlgClosed F]

@[instance_reducible]
def restrictedPointAction (a : PointCocycle (F := F) W σ) : MulAction Γ E where
  smul g P := a.toFun g + pointCoeff W (σ g) P
  one_smul P := by
    change a.toFun 1 + pointCoeff W (σ 1) P = P
    rw [a.one,σ.map_one,pointCoeff_one,zero_add]
  mul_smul g h P := by
    change a.toFun (g*h) + pointCoeff W (σ (g*h)) P =
      a.toFun g + pointCoeff W (σ g) (a.toFun h + pointCoeff W (σ h) P)
    rw [a.mul',σ.map_mul,pointCoeff_mul,map_add,add_assoc]

private def perm (a : PointCocycle (F := F) W σ) (g : Γ) : E ≃ E :=
  letI := restrictedPointAction W σ a
  MulAction.toPerm g

private theorem perm_apply (a : PointCocycle (F := F) W σ) (g : Γ) (P : E) :
    perm W σ a g P = a.toFun g + pointCoeff W (σ g) P := rfl

/-- Push forward degree-zero divisors via the actual point action of
the twist, as a genuine additive representation. -/
def twistedDivAction (a : PointCocycle (F := F) W σ) : Γ →* AddMonoid.End D₀ where
  toFun g := pushDegreeZero (perm W σ a g)
  map_one' := AddMonoidHom.ext fun D => by
    apply Subtype.ext
    ext P
    rw [pushDegreeZero_apply]
    letI := restrictedPointAction W σ a
    change D.val ((1 : Γ)⁻¹ • P) = D.val P
    rw [inv_one,one_smul]
  map_mul' g h := AddMonoidHom.ext fun D => by
    apply Subtype.ext
    ext P
    change (pushDegreeZero (perm W σ a (g*h)) D).val P =
      (pushDegreeZero (perm W σ a g) (pushDegreeZero (perm W σ a h) D)).val P
    rw [pushDegreeZero_apply,pushDegreeZero_apply,pushDegreeZero_apply]
    letI := restrictedPointAction W σ a
    change D.val ((g*h)⁻¹ • P) = D.val (h⁻¹ • (g⁻¹ • P))
    rw [mul_inv_rev,mul_smul]

theorem twistedDivAction_pointDiv (a : PointCocycle (F := F) W σ) (g : Γ) (P : E) :
    twistedDivAction W σ a g (pointDiv V P) =
      pointDiv V (a.toFun g + pointCoeff W (σ g) P) - pointDiv V (a.toFun g) := by
  apply Subtype.ext
  change (Finsupp.domCongr (perm W σ a g))
    ((Finsupp.single P 1 - Finsupp.single 0 1) : E →₀ ℤ) =
    ((Finsupp.single (a.toFun g + pointCoeff W (σ g) P) 1 - Finsupp.single 0 1) -
      (Finsupp.single (a.toFun g) 1 - Finsupp.single 0 1))
  simp only [map_sub,Finsupp.domCongr_apply,Finsupp.equivMapDomain_eq_mapDomain,
    Finsupp.mapDomain_single,perm_apply,map_zero,add_zero]
  abel

/-- The principal divisor of the explicit line-ratio lift is exactly
the first inhomogeneous coboundary of the chosen point divisors. -/
theorem lineCochain_principal (a b : PointCocycle (F := F) W σ) (g h : Γ) :
    projectivePrincipal V (Additive.ofMul (lineCochain W σ a b g h)) =
      d₁ (twistedDivAction W σ a) (fun g => pointDiv V (-b.toFun g)) g h := by
  let c := pointCoeff W (σ g) (b.toFun h)
  have he : (a.toFun g-c) + -b.toFun g = a.toFun g + -(b.toFun g+c) :=
    endpoint_sum W σ a b g h
  have hb : b.toFun (g*h) = b.toFun g+c := b.mul' g h
  change projectivePrincipal V (Additive.ofMul
    (lineUnit V (a.toFun g-c) (-b.toFun g) / lineUnit V (a.toFun g) (-(b.toFun g+c)))) = _
  rw [fourPoint_projectivePrincipal V _ _ _ _ he]
  rw [d₁,twistedDivAction_pointDiv,map_neg,hb]
  change _ = (pointDiv V (a.toFun g + -c) - pointDiv V (a.toFun g)) -
    pointDiv V (-(b.toFun g+c)) + pointDiv V (-b.toFun g)
  rw [show a.toFun g + -c = a.toFun g-c by abel]
  abel

theorem projected_action (a : PointCocycle (F := F) W σ) (g : Γ) (f : Lˣ) :
    letI := restrictedRationalUnitAction W σ a
    projectivePrincipal V (Additive.ofMul (g • f)) =
      twistedDivAction W σ a g (projectivePrincipal V (Additive.ofMul f)) := by
  letI := restrictedRationalUnitAction W σ a
  have hMaps : twistMap W σ a g =
      (CasselsWeierstrassTranslationScratch.translationHom V (-a.toFun g)).toRingHom.comp
        (functionFieldMap W (σ g).toAlgHom) := by
    unfold twistMap
    rw [translationHom_eq_closed]
  have hUnits : g • f =
      Units.map (((CasselsWeierstrassTranslationScratch.translationHom V (-a.toFun g)).toRingHom.comp
        (functionFieldMap W (σ g).toAlgHom)).toMonoidHom) f :=
    Units.ext (DFunLike.congr_fun hMaps f.val)
  rw [hUnits]
  exact projectivePrincipal_affine W (σ g) (a.toFun g) (perm W σ a g) (perm_apply W σ a g) f

/-- The geometric boundary of the actual line cochain is a scalar
unit, since its genuine projective divisor is zero. -/
theorem lineCochain_boundary_is_scalar_restricted (a b : PointCocycle (F := F) W σ) (g h k : Γ) :
    letI := restrictedRationalUnitAction W σ a
    ∃ c : Fˣ, Units.map (algebraMap F L).toMonoidHom c =
      differential2 (MulDistribMulAction.toMulAut Γ Lˣ) (lineCochain W σ a b) g h k := by
  letI := restrictedRationalUnitAction W σ a
  let f := lineCochain W σ a b
  apply (projectivePrincipal_zero_iff_constants V _).1
  change projectivePrincipal V (Additive.ofMul
    ((g • f h k) * (f (g*h) k)⁻¹ * f g (h*k) * (f g h)⁻¹)) = 0
  simp only [ofMul_mul,ofMul_inv,map_add,map_neg,projected_action,lineCochain_principal,f]
  simpa only [d₂,sub_eq_add_neg] using d₂_d₁ (twistedDivAction W σ a) (fun g => pointDiv V (-b.toFun g)) g h k

theorem lineCochain_boundary_is_scalar (a b : C (F := F) W) (g h k : G) :
    letI := rationalUnitAction W a
    ∃ c : Fˣ, Units.map (algebraMap F L).toMonoidHom c =
      differential2 (MulDistribMulAction.toMulAut G Lˣ) (lineCochain W (MonoidHom.id G) a b) g h k :=
  lineCochain_boundary_is_scalar_restricted W (MonoidHom.id G) a b g h k

#print axioms lineCochain_principal
#print axioms lineCochain_boundary_is_scalar

end CasselsGeometricLineScalarCocycleScratch
