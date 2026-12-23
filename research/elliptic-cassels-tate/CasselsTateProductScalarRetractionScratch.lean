import CasselsTateLeftGlobalClassScratch

set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section

namespace CasselsTateProductScalarRetractionScratch

open WeierstrassCurve Affine CategoryTheory Rep groupCohomology
open CasselsWeierstrassRestrictedTwistScratch CasselsWeierstrassProductFieldScratch
open CasselsWeierstrassProductTwistScratch CasselsWeierstrassProductTwistAdditionScratch
open CasselsTateLeftGlobalClassScratch CasselsLocalScalarFiniteDescentScratch
open CasselsGeometricLocalResidualScratch CasselsWeierstrassTwistScratch
open scoped Classical

variable {K F G : Type} [Field K] [Field F] [CharZero F] [Algebra K F] [Group G]
variable (W : WeierstrassCurve.Affine K) [W.IsElliptic] (σ : G →* Gal(F/K))
local notation "V" => W.baseChange F
local notation "L" => Affine.FunctionField (W.baseChange F)
local notation "M" => Affine.FunctionField (WeierstrassCurve.baseChange (W.baseChange F) (Affine.FunctionField (W.baseChange F)))
local notation "E" => Affine.Point (W.baseChange F)

attribute [local instance] baseProductAlg baseProductTower productBaseK productBaseTowerF productBaseTowerL
attribute [local instance] funSMulF funSMulK firstBaseSMul secondBaseSMul prodSMulK
local instance : (W.baseChange F).IsElliptic :=
  inferInstanceAs (W.map (algebraMap K F)).IsElliptic
local instance : IsScalarTower K K L :=
  IsScalarTower.of_algebraMap_eq (fun _ => by rw [Algebra.algebraMap_self]; rfl)
local instance : CharZero L := (RingHom.charZero_iff (algebraMap F L).injective).mp inferInstance

private def liftFirstPoint (P : E) : (W.baseChange L).Point :=
  Point.map (W' := W) (IsScalarTower.toAlgHom K F L) P

private def firstAngular (P : E) : Mˣ →* Lˣ := by
  exact angularAt (F := L) W (liftFirstPoint W P)

private def secondAngular (Q : E) : Lˣ →* Fˣ := angularAt (F := F) W Q

private def productAngular (P Q : E) : Mˣ →* Fˣ :=
  (secondAngular W Q).comp (firstAngular W P)

variable (a c : PointCocycle W σ)

private abbrev FixedAt (a : PointCocycle W σ) (P : E) : Prop :=
  ∀ g, a.toFun g + pointCoeff W (σ g) P = P

/-- Iterating the two genuine angular coefficients retracts
constant units equivariantly when both actual twists have a local point. -/
def productAngularCoeff (P Q : E) (hP : FixedAt W σ a P) (hQ : FixedAt W σ c Q) :
    productUnitRep W σ a c ⟶ scalarUnitRep σ :=
  Rep.ofHom ⟨(productAngular (F := F) W P Q).toAdditive.toIntLinearMap, fun g => by
    apply LinearMap.ext
    intro z
    apply congrArg Additive.ofMul
    let τ : G →* Gal(L/K) := twistAutHom W σ c
    let A := productCocycle W σ a c
    let i := IsScalarTower.toAlgHom K F L
    let P₀ : (W.baseChange L).Point := liftFirstPoint W P
    let f := (show Additive Mˣ from z).toMul
    let d : Mˣ →* Lˣ := firstAngular W P
    let e : Lˣ →* Fˣ := secondAngular W Q
    have hC : (letI : DecidableEq L := Classical.decEq L; A.toFun g + pointCoeff W (τ g) P₀) = P₀ :=
      fixedTwistPoint_push W σ τ (MonoidHom.id G) i
        (productConstant_equivariant W σ c) a P hP g
    change e (d (Units.map (productTwistMap W σ a c g).toMonoidHom f)) =
      Units.map (σ g).toAlgHom (e (d f))
    have hd := angularAt_equivariant W τ A g P₀ hC f
    rw [show d (Units.map (productTwistMap W σ a c g).toMonoidHom f) =
      Units.map (twistMap W σ c g).toMonoidHom (d f) from hd]
    exact angularAt_equivariant W σ c g Q (hQ g) (d f)⟩

private theorem productAngular_constant (P Q : E) (x : Fˣ) :
    productAngular (F := F) W P Q (Units.map (algebraMap F M).toMonoidHom x) = x := by
  let P₀ : (W.baseChange L).Point := liftFirstPoint W P
  let d : Mˣ →* Lˣ := firstAngular W P
  let e : Lˣ →* Fˣ := secondAngular W Q
  let y := Units.map (algebraMap F L).toMonoidHom x
  let u := Units.map (algebraMap L M).toMonoidHom y
  change e (d u) = x
  have h₀ : d u = y := angularAt_constant (F := L) W P₀ y
  exact (congrArg (fun z : Lˣ => e z) h₀).trans (angularAt_constant (F := F) W Q x)

/-- This is exactly the injectivity needed to compare the scalar
preimages of the three localized classes in the left-additivity proof. -/
theorem productScalarH2_injective (P Q : E) (hP : FixedAt W σ a P) (hQ : FixedAt W σ c Q) :
    Function.Injective (groupCohomology.map (MonoidHom.id G) (productScalarCoeff W σ a c) 2) := by
  let i : scalarUnitRep σ ⟶ productUnitRep W σ a c := productScalarCoeff W σ a c
  let r := productAngularCoeff W σ a c P Q hP hQ
  have h : i ≫ r = 𝟙 (scalarUnitRep σ) := by
    apply Rep.hom_ext
    apply DFunLike.ext
    intro z
    exact congrArg Additive.ofMul
      (productAngular_constant (F := F) W P Q (show Additive Fˣ from z).toMul)
  have hm : (groupCohomology.functor ℤ G 2).map i ≫ (groupCohomology.functor ℤ G 2).map r = 𝟙 _ := by
    rw [← Functor.map_comp,h]
    exact (groupCohomology.functor ℤ G 2).map_id _
  have leftInv : Function.LeftInverse ((groupCohomology.functor ℤ G 2).map r)
      ((groupCohomology.functor ℤ G 2).map i) := fun z =>
    congrArg (fun f : H2 (scalarUnitRep σ) ⟶ H2 (scalarUnitRep σ) => f z) hm
  exact leftInv.injective

#print axioms liftFirstPoint
#print axioms firstAngular
#print axioms productAngular
#print axioms productAngularCoeff
#print axioms productScalarH2_injective

end CasselsTateProductScalarRetractionScratch
