import CasselsWeierstrassProductTwistAdditionScratch
import CasselsWeierstrassAnyTranslationNaturalityScratch

set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section

namespace CasselsWeierstrassProductBaseChangeScratch

open WeierstrassCurve Affine
open CasselsWeierstrassGenericPointScratch CasselsWeierstrassProductFieldScratch
open CasselsWeierstrassProductAdditionScratch CasselsWeierstrassProductTwistScratch
open CasselsWeierstrassProductTwistAdditionScratch CasselsWeierstrassFunctionFieldMapScratch
open CasselsWeierstrassRestrictedTwistScratch CasselsWeierstrassAnyTranslationNaturalityScratch
open CasselsWeierstrassAnyTranslationScratch
open scoped Classical WeierstrassCurve.Affine

variable {K F T : Type} [Field K] [Field F] [Field T] [Algebra K F] [Algebra K T]
variable (W : WeierstrassCurve.Affine K) [W.IsElliptic] (ν : F →ₐ[K] T)
local notation "V" => W.baseChange F
local notation "V'" => W.baseChange T
local notation "L" => Affine.FunctionField (W.baseChange F)
local notation "L'" => Affine.FunctionField (W.baseChange T)
local notation "M" => Affine.FunctionField (WeierstrassCurve.baseChange (W.baseChange F) (Affine.FunctionField (W.baseChange F)))
local notation "M'" => Affine.FunctionField (WeierstrassCurve.baseChange (W.baseChange T) (Affine.FunctionField (W.baseChange T)))

attribute [local instance] baseProductAlg baseProductTower productBaseK productBaseTowerF productBaseTowerL
attribute [local instance] funSMulF funSMulK firstBaseSMul secondBaseSMul prodSMulK
local instance : (W.baseChange F).IsElliptic :=
  inferInstanceAs (W.map (algebraMap K F)).IsElliptic
local instance : (W.baseChange T).IsElliptic :=
  inferInstanceAs (W.map (algebraMap K T)).IsElliptic
local instance : IsScalarTower K K L :=
  IsScalarTower.of_algebraMap_eq (fun _ => by rw [Algebra.algebraMap_self]; rfl)
local instance : IsScalarTower K K L' :=
  IsScalarTower.of_algebraMap_eq (fun _ => by rw [Algebra.algebraMap_self]; rfl)

def rationalBaseChange : L →ₐ[K] L' :=
  ⟨functionFieldMap W ν,fun x => by
    change functionFieldMap W ν (algebraMap F L (algebraMap K F x)) =
      algebraMap T L' (algebraMap K T x)
    rw [functionFieldMap_coefficient,ν.commutes]⟩

def productBaseChange : M →+* M' :=
  functionFieldMap W (rationalBaseChange W ν)

private theorem constantBase_square :
    (rationalBaseChange W ν).comp (IsScalarTower.toAlgHom K F L) =
      (IsScalarTower.toAlgHom K T L').comp ν :=
  AlgHom.ext (fun x => functionFieldMap_coefficient W ν x)

theorem productBase_first (u : L) :
    productBaseChange W ν (firstFactor V u) = firstFactor V' (functionFieldMap W ν u) := by
  let i := IsScalarTower.toAlgHom K F L
  let i' := IsScalarTower.toAlgHom K T L'
  change functionFieldMap W (rationalBaseChange W ν) (functionFieldMap W i u) =
    functionFieldMap W i' (functionFieldMap W ν u)
  have e := constantBase_square W ν
  exact DFunLike.congr_fun
    ((functionFieldMap_comp W i (rationalBaseChange W ν)).symm.trans
      ((congrArg (functionFieldMap W) e).trans (functionFieldMap_comp W ν i'))) u

theorem productBase_second (u : L) :
    productBaseChange W ν (secondFactor V u) = secondFactor V' (functionFieldMap W ν u) :=
  functionFieldMap_coefficient W (rationalBaseChange W ν) u

private theorem some_coords {X : Type} [Field X] {Z : WeierstrassCurve.Affine X}
    {x y x' y' : X} (hx : x = x') (hy : y = y')
    (p : Z.Nonsingular x y) (q : Z.Nonsingular x' y') :
    Point.some x y p = Point.some x' y' q := by
  cases hx
  cases hy
  rfl

theorem rationalBase_generic :
    Point.map (W' := W) (rationalBaseChange W ν) (genericPoint V) =
      (genericPoint V' : (W.baseChange L').Point) := by
  change Point.some (functionFieldMap W ν (genericX V))
    (functionFieldMap W ν (genericY V)) _ = Point.some (genericX V') (genericY V') _
  exact some_coords (functionFieldMap_X W ν) (functionFieldMap_Y W ν) _ _

theorem productBase_add (u : L) :
    productBaseChange W ν (productAddPullback V u) =
      productAddPullback V' (functionFieldMap W ν u) := by
  let P : (W.baseChange L).Point := genericPoint V
  let P' : (W.baseChange L').Point := genericPoint V'
  let z := firstFactor V u
  have h := DFunLike.congr_fun
    (functionFieldMap_translation W (rationalBaseChange W ν) P) z
  have hP : Point.map (W' := W) (rationalBaseChange W ν) P = P' :=
    rationalBase_generic W ν
  change productBaseChange W ν (translationHom (W.baseChange L) P z) =
    translationHom (W.baseChange L') (Point.map (W' := W) (rationalBaseChange W ν) P)
      (productBaseChange W ν z) at h
  rw [hP,show productBaseChange W ν z = firstFactor V' (functionFieldMap W ν u)
    from productBase_first W ν u] at h
  exact h

section Twist

variable {G H : Type} [Group G] [Group H]
variable (σ : G →* Gal(F/K)) (τ : H →* Gal(T/K)) (q : H →* G)
variable (hν : ∀ g, ν.comp (σ (q g)).toAlgHom = (τ g).toAlgHom.comp ν)

private theorem rationalBase_equivariant (c : PointCocycle W σ) (g : H) :
    (rationalBaseChange W ν).comp (twistAutHom W σ c (q g)).toAlgHom =
      (twistAutHom W τ (c.push W σ τ q ν hν) g).toAlgHom.comp (rationalBaseChange W ν) :=
  AlgHom.ext (twistMap_push W σ τ q ν hν c g)

theorem productCocycle_baseChange (a c : PointCocycle W σ) :
    (productCocycle W σ a c).push W (twistAutHom W σ c)
      (twistAutHom W τ (c.push W σ τ q ν hν)) q (rationalBaseChange W ν)
      (rationalBase_equivariant W ν σ τ q hν c) =
    productCocycle W τ (a.push W σ τ q ν hν) (c.push W σ τ q ν hν) := by
  have h (g : H) :
      Point.map (W' := W) (rationalBaseChange W ν)
        (Point.map (W' := W) (IsScalarTower.toAlgHom K F L) (a.toFun (q g))) =
      Point.map (W' := W) (IsScalarTower.toAlgHom K T L')
        (Point.map (W' := W) ν (a.toFun (q g))) := by
    rw [Point.map_map,Point.map_map,constantBase_square]
  cases a
  cases c
  change PointCocycle.mk _ _ = PointCocycle.mk _ _
  congr 1
  exact funext h

theorem productTwist_baseChange (a c : PointCocycle W σ) (g : H) (x : M) :
    productBaseChange W ν (productTwistMap W σ a c (q g) x) =
      productTwistMap W τ (a.push W σ τ q ν hν) (c.push W σ τ q ν hν) g
        (productBaseChange W ν x) := by
  let σ₀ := twistAutHom W σ c
  let τ₀ := twistAutHom W τ (c.push W σ τ q ν hν)
  let ν₀ := rationalBaseChange W ν
  let A := productCocycle W σ a c
  have E := twistMap_push W σ₀ τ₀ q ν₀ (rationalBase_equivariant W ν σ τ q hν c) A g x
  rw [productCocycle_baseChange W ν σ τ q hν a c] at E
  exact E

end Twist

#print axioms productBase_add
#print axioms productTwist_baseChange

end CasselsWeierstrassProductBaseChangeScratch
