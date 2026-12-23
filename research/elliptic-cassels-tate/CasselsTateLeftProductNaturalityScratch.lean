import CasselsTateProductScalarRetractionScratch
import CasselsWeierstrassProductBaseChangeScratch
import CasselsNativeLineScalarNaturalityScratch

set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section

namespace CasselsTateLeftProductNaturalityScratch

open WeierstrassCurve Affine CategoryTheory Rep groupCohomology
open CasselsWeierstrassRestrictedTwistScratch CasselsWeierstrassProductFieldScratch
open CasselsWeierstrassProductTwistScratch CasselsWeierstrassProductTwistAdditionScratch
open CasselsWeierstrassProductBaseChangeScratch CasselsTateLeftGlobalClassScratch
open CasselsTateLeftGeometricScalarScratch CasselsTateRightAdditivityScratch
open CasselsLocalScalarFiniteDescentScratch CasselsNativeLineScalarNaturalityScratch
open CasselsGeometricLocalResidualScratch CasselsWeierstrassFunctionFieldMapScratch
open scoped Classical

variable {K F T G H : Type} [Field K] [Field F] [Field T]
variable [CharZero F] [CharZero T] [Algebra K F] [Algebra K T] [Group G] [Group H]
variable (W : WeierstrassCurve.Affine K) [W.IsElliptic]
variable (σ : G →* Gal(F/K)) (τ : H →* Gal(T/K)) (q : H →* G) (ν : F →ₐ[K] T)
variable (hν : ∀ g, ν.comp (σ (q g)).toAlgHom = (τ g).toAlgHom.comp ν)
variable (a c : PointCocycle W σ)

local notation "V" => W.baseChange F
local notation "V'" => W.baseChange T
local notation "L" => Affine.FunctionField (W.baseChange F)
local notation "L'" => Affine.FunctionField (W.baseChange T)
local notation "M" => Affine.FunctionField (WeierstrassCurve.baseChange (W.baseChange F) (Affine.FunctionField (W.baseChange F)))
local notation "a'" => (a.push W σ τ q ν hν)
local notation "c'" => (c.push W σ τ q ν hν)
local notation "b" => (addPointCocycle W σ a c)
local notation "b'" => (addPointCocycle W τ a' c')

attribute [local instance] baseProductAlg baseProductTower productBaseK productBaseTowerF productBaseTowerL
attribute [local instance] funSMulF funSMulK firstBaseSMul secondBaseSMul prodSMulK
local instance : (W.baseChange F).IsElliptic := inferInstanceAs (W.map (algebraMap K F)).IsElliptic
local instance : (W.baseChange T).IsElliptic := inferInstanceAs (W.map (algebraMap K T)).IsElliptic

def productCoverCoeff :
    res q (productUnitRep W σ a c) ⟶ productUnitRep W τ a' c' :=
  Rep.ofHom ⟨(Units.map (productBaseChange W ν).toMonoidHom).toAdditive.toIntLinearMap,
    fun g => by
      apply LinearMap.ext
      intro z
      exact congrArg Additive.ofMul (Units.ext
        (productTwist_baseChange W ν σ τ q hν a c g (show Additive Mˣ from z).toMul.val))⟩

theorem pointAdd_push : PointCocycle.push W σ τ q ν hν b = b' := by
  have e (g : H) : Point.map (W' := W) ν (a.toFun (q g)+c.toFun (q g)) =
      Point.map (W' := W) ν (a.toFun (q g)) + Point.map (W' := W) ν (c.toFun (q g)) :=
    map_add (Point.map (W' := W) ν) _ _
  cases a
  cases c
  change PointCocycle.mk _ _ = PointCocycle.mk _ _
  congr 1
  exact funext e

def twistCocycleTransport {r t : PointCocycle W τ} (e : r = t) :
    twistUnitRep W τ r ⟶ twistUnitRep W τ t := by
  subst t
  exact 𝟙 _

theorem twistCocycleTransport_apply {r t : PointCocycle W τ} (e : r = t)
    (z : Additive L'ˣ) :
    (show Additive L'ˣ from (twistCocycleTransport W τ e).hom z) = z := by
  subst t
  rfl

def sumCoverCoeff : res q (twistUnitRep W σ b) ⟶ twistUnitRep W τ b' :=
  rationalCoverCoeff W σ τ q ν hν b ≫ twistCocycleTransport W τ (pointAdd_push W σ τ q ν hν a c)

theorem sumCoverCoeff_apply (z : Additive Lˣ) :
    (show Additive L'ˣ from (sumCoverCoeff W σ τ q ν hν a c).hom z) =
      Additive.ofMul (Units.map (functionFieldMap W ν).toMonoidHom z.toMul) :=
  twistCocycleTransport_apply W τ (pointAdd_push W σ τ q ν hν a c)
    ((rationalCoverCoeff W σ τ q ν hν b).hom z)

theorem first_square :
    ScalarSquare q (firstProductCoeff W σ a c) (firstProductCoeff W τ a' c')
      (rationalCoverCoeff W σ τ q ν hν a) (productCoverCoeff W σ τ q ν hν a c) := by
  unfold ScalarSquare
  rw [← groupCohomology.map_comp,← groupCohomology.map_comp]
  apply groupCohomology.map_congr rfl
  apply LinearMap.ext
  intro z
  exact congrArg Additive.ofMul (Units.ext (productBase_first W ν (show Additive Lˣ from z).toMul.val))

theorem second_square :
    ScalarSquare q (secondProductCoeff W σ a c) (secondProductCoeff W τ a' c')
      (rationalCoverCoeff W σ τ q ν hν c) (productCoverCoeff W σ τ q ν hν a c) := by
  unfold ScalarSquare
  rw [← groupCohomology.map_comp,← groupCohomology.map_comp]
  apply groupCohomology.map_congr rfl
  apply LinearMap.ext
  intro z
  exact congrArg Additive.ofMul (Units.ext (productBase_second W ν (show Additive Lˣ from z).toMul.val))

theorem add_square :
    ScalarSquare q (addProductCoeff W σ a c) (addProductCoeff W τ a' c')
      (sumCoverCoeff W σ τ q ν hν a c) (productCoverCoeff W σ τ q ν hν a c) := by
  unfold ScalarSquare
  rw [← groupCohomology.map_comp,← groupCohomology.map_comp]
  apply groupCohomology.map_congr rfl
  apply LinearMap.ext
  intro z
  let z' : Additive Lˣ := z
  have h := sumCoverCoeff_apply W σ τ q ν hν a c z'
  let y : Additive L'ˣ := Additive.ofMul (Units.map (functionFieldMap W ν).toMonoidHom z'.toMul)
  have e :
      (productCoverCoeff W σ τ q ν hν a c).hom ((addProductCoeff W σ a c).hom z') =
        (addProductCoeff W τ a' c').hom y :=
    congrArg Additive.ofMul (Units.ext (productBase_add W ν z'.toMul.val))
  have h' := congrArg (fun y : Additive L'ˣ => (addProductCoeff W τ a' c').hom y) h
  exact e.trans h'.symm

theorem scalar_square :
    ScalarSquare q (productScalarCoeff W σ a c) (productScalarCoeff W τ a' c')
      (scalarOnCover σ τ q ν hν) (productCoverCoeff W σ τ q ν hν a c) := by
  unfold ScalarSquare
  rw [← groupCohomology.map_comp,← groupCohomology.map_comp]
  apply groupCohomology.map_congr rfl
  apply LinearMap.ext
  intro z
  apply congrArg Additive.ofMul
  apply Units.ext
  let x := (show Additive Fˣ from z).toMul.val
  change productBaseChange W ν (secondFactor V (algebraMap F L x)) =
    secondFactor V' (algebraMap T L' (ν x))
  rw [productBase_second,functionFieldMap_coefficient]

#print axioms add_square
#print axioms scalar_square

end CasselsTateLeftProductNaturalityScratch
