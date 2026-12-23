import CasselsWeierstrassProductAdditionScratch
import CasselsTateRightAdditivityScratch

set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section

namespace CasselsWeierstrassProductTwistScratch

open WeierstrassCurve Affine
open CasselsWeierstrassGenericPointScratch CasselsWeierstrassProductFieldScratch
open CasselsWeierstrassProductInvolutionScratch CasselsWeierstrassProductAdditionScratch
open CasselsWeierstrassAnyTranslationScratch CasselsWeierstrassRestrictedTwistScratch
open CasselsWeierstrassFunctionFieldMapScratch CasselsTateRightAdditivityScratch
open CasselsWeierstrassTwistScratch (pointCoeff)
open scoped Classical WeierstrassCurve.Affine

section Auto

variable {K F G : Type} [Field K] [Field F] [Algebra K F] [Group G]
variable (W : WeierstrassCurve.Affine K) [W.IsElliptic] (σ : G →* Gal(F/K))
local notation "V" => W.baseChange F
local notation "L" => Affine.FunctionField (W.baseChange F)

instance functionFieldBaseAlg : Algebra K L :=
  ((algebraMap F L).comp (algebraMap K F)).toAlgebra

local instance (priority := 2000) funSMulF : SMul F L :=
  (inferInstance : Algebra F L).toSMul

local instance (priority := 2000) funSMulK : SMul K L :=
  (functionFieldBaseAlg W).toSMul

instance functionFieldBaseTower : IsScalarTower K F L :=
  IsScalarTower.of_algebraMap_eq (R := K) (S := F) (A := L) (fun _ => rfl)

local instance : (W.baseChange F).IsElliptic :=
  inferInstanceAs (W.map (algebraMap K F)).IsElliptic

private theorem twist_fixes_base (a : PointCocycle W σ) (g : G) (x : K) :
    twistMap W σ a g (algebraMap K L x) = algebraMap K L x := by
  change twistMap W σ a g (algebraMap F L (algebraMap K F x)) =
    algebraMap F L (algebraMap K F x)
  rw [twistMap_constant,(σ g).commutes]

def twistAlgHom (a : PointCocycle W σ) (g : G) : L →ₐ[K] L :=
  ⟨twistMap W σ a g, twist_fixes_base W σ a g⟩

def twistAut (a : PointCocycle W σ) (g : G) : Gal(L/K) :=
  letI := twistAction W σ a
  AlgEquiv.ofBijective (twistAlgHom W σ a g) (MulAction.bijective g)

theorem twistAut_val (a : PointCocycle W σ) (g : G) (x : L) :
    twistAut W σ a g x = twistMap W σ a g x := rfl

/-- The genuine affine-translation action on the function field,
regarded as an action by field automorphisms over the original base. -/
def twistAutHom (a : PointCocycle W σ) : G →* Gal(L/K) where
  toFun := twistAut W σ a
  map_one' := by
    letI := twistAction W σ a
    exact AlgEquiv.ext (one_smul G)
  map_mul' g h := by
    letI := twistAction W σ a
    exact AlgEquiv.ext (mul_smul g h)

end Auto

section Product

variable {K F G : Type} [Field K] [Field F] [Algebra K F] [Group G]
variable (W : WeierstrassCurve.Affine K) [W.IsElliptic] (σ : G →* Gal(F/K))
local notation "V" => W.baseChange F
local notation "L" => Affine.FunctionField (W.baseChange F)
local notation "M" => Affine.FunctionField (WeierstrassCurve.baseChange (W.baseChange F) (Affine.FunctionField (W.baseChange F)))

local instance : (W.baseChange F).IsElliptic :=
  inferInstanceAs (W.map (algebraMap K F)).IsElliptic

attribute [local instance] baseProductAlg baseProductTower
attribute [local instance] firstBaseSMul secondBaseSMul
attribute [local instance] funSMulF funSMulK

local instance productBaseK : Algebra K M := ((algebraMap F M).comp (algebraMap K F)).toAlgebra
local instance (priority := 2000) prodSMulK : SMul K M := (productBaseK W).toSMul
local instance productBaseTowerF : IsScalarTower K F M :=
  IsScalarTower.of_algebraMap_eq (R := K) (S := F) (A := M) (fun _ => rfl)
local instance productBaseTowerL : IsScalarTower K L M :=
  IsScalarTower.of_algebraMap_eq (R := K) (S := L) (A := M) (fun _ => rfl)

theorem productConstant_equivariant (c : PointCocycle W σ) (g : G) :
    (IsScalarTower.toAlgHom K F L).comp (σ g).toAlgHom =
      (twistAutHom W σ c g).toAlgHom.comp (IsScalarTower.toAlgHom K F L) := by
  apply AlgHom.ext
  intro x
  change algebraMap F L (σ g x) = twistMap W σ c g (algebraMap F L x)
  exact (twistMap_constant W σ c g x).symm

/-- The product twist on the actual iterated function field. The
coefficient field carries the second twist; translation in the
first variable is the first twist after that coefficient extension. -/
def productCocycle (a c : PointCocycle W σ) :
    PointCocycle W (twistAutHom W σ c) :=
  a.push W σ (twistAutHom W σ c) (MonoidHom.id G) (IsScalarTower.toAlgHom K F L)
    (productConstant_equivariant W σ c)

def productTwistMap (a c : PointCocycle W σ) (g : G) : M →+* M :=
  twistMap W (twistAutHom W σ c) (productCocycle W σ a c) g

theorem productTwist_first (a c : PointCocycle W σ) (g : G) (x : L) :
    productTwistMap W σ a c g (firstFactor V x) = firstFactor V (twistMap W σ a g x) :=
  (twistMap_push W σ (twistAutHom W σ c) (MonoidHom.id G)
    (IsScalarTower.toAlgHom K F L) (productConstant_equivariant W σ c) a g x).symm

theorem productTwist_second (a c : PointCocycle W σ) (g : G) (x : L) :
    productTwistMap W σ a c g (secondFactor V x) = secondFactor V (twistMap W σ c g x) :=
  twistMap_constant W (twistAutHom W σ c) (productCocycle W σ a c) g x

theorem productTwist_swap (a c : PointCocycle W σ) (g : G) (x : M) :
    productSwapHom V (productTwistMap W σ a c g x) =
      productTwistMap W σ c a g (productSwapHom V x) := by
  let s := productSwapHom V
  have e : s.toRingHom.comp (productTwistMap W σ a c g) =
      (productTwistMap W σ c a g).comp s.toRingHom := by
    apply fieldMap_ext (F := L) V
    · intro y
      change s (productTwistMap W σ a c g (secondFactor V y)) =
        productTwistMap W σ c a g (s (secondFactor V y))
      rw [productTwist_second,productSwap_second,productSwap_second,productTwist_first]
    · rw [← firstFactor_X V]
      change s (productTwistMap W σ a c g (firstFactor V (genericX V))) =
        productTwistMap W σ c a g (s (firstFactor V (genericX V)))
      rw [productTwist_first,productSwap_first,productSwap_first,productTwist_second]
    · rw [← firstFactor_Y V]
      change s (productTwistMap W σ a c g (firstFactor V (genericY V))) =
        productTwistMap W σ c a g (s (firstFactor V (genericY V)))
      rw [productTwist_first,productSwap_first,productSwap_first,productTwist_second]
  exact DFunLike.congr_fun e x

end Product

#print axioms twistAutHom
#print axioms productTwist_first
#print axioms productTwist_second
#print axioms productTwist_swap

end CasselsWeierstrassProductTwistScratch
