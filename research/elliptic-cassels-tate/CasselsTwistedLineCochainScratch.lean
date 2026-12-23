import CasselsWeierstrassRestrictedTwistScratch
import CasselsWeierstrassLineNaturalityScratch

set_option autoImplicit false
noncomputable section

namespace CasselsTwistedLineCochainScratch

open WeierstrassCurve Affine
open CasselsWeierstrassRestrictedTwistScratch CasselsWeierstrassFunctionFieldMapScratch
open CasselsFiniteWeierstrassLineDivisorScratch CasselsWeierstrassLineNaturalityScratch
open CasselsWeierstrassTwistScratch (pointCoeff)
open scoped Classical

variable {K F : Type} [Field K] [Field F] [Algebra K F]
variable (W : WeierstrassCurve.Affine K) [W.IsElliptic]
variable {G : Type} [Group G] (σ : G →* Gal(F/K))
local notation "V" => W.baseChange F

local instance : (W.baseChange F).IsElliptic :=
  inferInstanceAs (W.map (algebraMap K F)).IsElliptic

/-- A deterministic rational line-ratio cochain for the
homogeneous-space formula. The second point input is negated in the
divisor lift, as required by the canonical polarization. -/
def lineCochain (a b : PointCocycle W σ) (g h : G) : (Affine.FunctionField V)ˣ :=
  let c := pointCoeff W (σ g) (b.toFun h)
  lineUnit V (a.toFun g - c) (-b.toFun g) /
    lineUnit V (a.toFun g) (-(b.toFun g + c))

/-- The two line pairs used in the cochain have the same elliptic
sum, also on diagonal and inverse-pair cases. -/
theorem endpoint_sum (a b : PointCocycle W σ) (g h : G) :
    (a.toFun g - pointCoeff W (σ g) (b.toFun h)) + -b.toFun g =
      a.toFun g + -(b.toFun g + pointCoeff W (σ g) (b.toFun h)) := by
  abel

/-- Restricting the Galois stage and changing the coefficient field
commutes with this actual function-field cochain. -/
theorem lineCochain_push {T : Type} [Field T] [Algebra K T]
    {H : Type} [Group H] (τ : H →* Gal(T/K)) (j : H →* G) (ν : F →ₐ[K] T)
    (hν : ∀ h, ν.comp (σ (j h)).toAlgHom = (τ h).toAlgHom.comp ν)
    (a b : PointCocycle W σ) (g h : H) :
    Units.map (functionFieldMap W ν).toMonoidHom (lineCochain W σ a b (j g) (j h)) =
      lineCochain W τ (a.push W σ τ j ν hν) (b.push W σ τ j ν hν) g h := by
  let e := Point.map (W' := W) ν
  let c := pointCoeff W (σ (j g)) (b.toFun (j h))
  let a' := a.push W σ τ j ν hν
  let b' := b.push W σ τ j ν hν
  have hc : e c = pointCoeff W (τ g) (b'.toFun h) := by
    change Point.map ν (Point.map (σ (j g)).toAlgHom (b.toFun (j h))) =
      Point.map (τ g).toAlgHom (Point.map ν (b.toFun (j h)))
    rw [Point.map_map,Point.map_map,hν]
  change Units.map (functionFieldMap W ν).toMonoidHom
    (lineUnit V (a.toFun (j g) - c) (-b.toFun (j g)) /
      lineUnit V (a.toFun (j g)) (-(b.toFun (j g) + c))) = _
  rw [map_div,lineUnit_natural,lineUnit_natural,map_sub,map_neg,map_neg,map_add]
  change lineUnit (W.baseChange T) (a'.toFun g - e c) (-b'.toFun g) /
    lineUnit (W.baseChange T) (a'.toFun g) (-(b'.toFun g + e c)) = _
  rw [hc]
  rfl

#print axioms lineCochain_push

end CasselsTwistedLineCochainScratch
