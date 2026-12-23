import CasselsWeierstrassProductTwistScratch
import CasselsLocalScalarFiniteDescentScratch

set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section

namespace CasselsWeierstrassProductTwistAdditionScratch

open WeierstrassCurve Affine CategoryTheory Rep groupCohomology
open CasselsWeierstrassGenericPointScratch CasselsWeierstrassProductFieldScratch
open CasselsWeierstrassProductInvolutionScratch CasselsWeierstrassProductAdditionScratch
open CasselsWeierstrassAnyTranslationScratch CasselsWeierstrassRestrictedTwistScratch
open CasselsWeierstrassFunctionFieldMapScratch CasselsTateRightAdditivityScratch
open CasselsWeierstrassProductTwistScratch CasselsGeometricLocalResidualScratch
open CasselsLocalScalarFiniteDescentScratch
open CasselsWeierstrassTwistScratch (pointCoeff)
open scoped Classical WeierstrassCurve.Affine

private theorem some_coords {X : Type} [Field X] {V : WeierstrassCurve.Affine X}
    {x y x' y' : X} (hx : x = x') (hy : y = y')
    (p : V.Nonsingular x y) (q : V.Nonsingular x' y') :
    Point.some x y p = Point.some x' y' q := by
  cases hx
  cases hy
  rfl

section Generic

variable {K F G : Type} [Field K] [Field F] [Algebra K F] [Group G]
variable (W : WeierstrassCurve.Affine K) [W.IsElliptic] (σ : G →* Gal(F/K))
local notation "V" => W.baseChange F
local notation "L" => Affine.FunctionField (W.baseChange F)

local instance : (W.baseChange F).IsElliptic :=
  inferInstanceAs (W.map (algebraMap K F)).IsElliptic
local instance (priority := 2000) : SMul F L := (inferInstance : Algebra F L).toSMul
local instance (priority := 2000) : SMul K L := (functionFieldBaseAlg W).toSMul

local instance : (W.baseChange L).IsElliptic :=
  inferInstanceAs (W.map (algebraMap K L)).IsElliptic
local instance : IsScalarTower K K L :=
  IsScalarTower.of_algebraMap_eq (fun _ => by rw [Algebra.algebraMap_self]; rfl)

private def untwistedCoeff (g : G) : L →ₐ[K] L :=
  ⟨functionFieldMap W (σ g).toAlgHom, fun x => by
    change functionFieldMap W (σ g).toAlgHom (algebraMap F L (algebraMap K F x)) =
      algebraMap F L (algebraMap K F x)
    rw [functionFieldMap_coefficient]
    exact congrArg (algebraMap F L) ((σ g).commutes x)⟩

private theorem untwistedCoeff_generic (g : G) :
    Point.map (W' := W) (untwistedCoeff W σ g) (genericPoint V) = genericPoint V := by
  change Point.some (functionFieldMap W (σ g).toAlgHom (genericX V))
      (functionFieldMap W (σ g).toAlgHom (genericY V)) _ =
    Point.some (genericX V) (genericY V) _
  exact some_coords (functionFieldMap_X W (σ g).toAlgHom)
    (functionFieldMap_Y W (σ g).toAlgHom) _ _

/-- The actual semilinear action carries the tautological point to
its translate by the negative cocycle value. -/
theorem twistAut_generic (a : PointCocycle W σ) (g : G) :
    Point.map (W' := W) (twistAut W σ a g).toAlgHom (genericPoint V) =
      Sub.sub (α := (W.baseChange L).Point) (genericPoint V)
        (Point.map (W' := W) (IsScalarTower.toAlgHom K F L) (a.toFun g)) := by
  let t := (translationHom V (-a.toFun g)).restrictScalars K
  have e : (twistAut W σ a g).toAlgHom = t.comp (untwistedCoeff W σ g) := by
    apply AlgHom.ext
    intro x
    rfl
  let P : (W.baseChange L).Point := genericPoint V
  have hmap : Point.map (W' := W) (t.comp (untwistedCoeff W σ g)) P =
      Point.map (W' := W) t (Point.map (W' := W) (untwistedCoeff W σ g) P) :=
    (Point.map_map (W' := W) (untwistedCoeff W σ g) t P).symm
  have hP : Point.map (W' := W) (untwistedCoeff W σ g) P = P := untwistedCoeff_generic W σ g
  change Point.map (W' := W) (twistAut W σ a g).toAlgHom P =
    Sub.sub P (Point.map (W' := W) (IsScalarTower.toAlgHom K F L) (a.toFun g))
  rw [e,hmap,hP]
  have hn : Point.map (W' := W) (IsScalarTower.toAlgHom K F L) (-a.toFun g) =
      -(Point.map (W' := W) (IsScalarTower.toAlgHom K F L) (a.toFun g)) := map_neg _ _
  let Q : (W.baseChange L).Point :=
    Point.map (W' := W) (IsScalarTower.toAlgHom K F L) (a.toFun g)
  have ht : Point.map (W' := W) t P =
      Add.add (α := (W.baseChange L).Point) P
        (Point.map (W' := W) (IsScalarTower.toAlgHom K F L) (-a.toFun g)) := by
    have hConst (R : Affine.Point V) : Point.baseChange (W' := V) F L R =
        Point.map (W' := W) (IsScalarTower.toAlgHom K F L) R := by
      cases R <;> rfl
    exact (translationHom_on_generic V (-a.toFun g)).trans
      (congrArg (fun R : (W.baseChange L).Point => P+R) (hConst (-a.toFun g)))
  exact ht.trans ((congrArg (fun Z : (W.baseChange L).Point => P+Z) hn).trans
    (sub_eq_add_neg P Q).symm)

end Generic

section OverProduct

variable {K F G : Type} [Field K] [Field F] [Algebra K F] [Group G]
variable (W : WeierstrassCurve.Affine K) [W.IsElliptic] (σ : G →* Gal(F/K))
local notation "V" => W.baseChange F
local notation "L" => Affine.FunctionField (W.baseChange F)
local notation "M" => Affine.FunctionField (WeierstrassCurve.baseChange (W.baseChange F) (Affine.FunctionField (W.baseChange F)))

local instance : (W.baseChange F).IsElliptic :=
  inferInstanceAs (W.map (algebraMap K F)).IsElliptic
attribute [local instance] baseProductAlg baseProductTower productBaseK productBaseTowerF productBaseTowerL
attribute [local instance] funSMulF funSMulK firstBaseSMul secondBaseSMul prodSMulK

local instance : IsScalarTower K K L :=
  IsScalarTower.of_algebraMap_eq (fun _ => by rw [Algebra.algebraMap_self]; rfl)
local instance : IsScalarTower K K M :=
  IsScalarTower.of_algebraMap_eq (fun _ => by rw [Algebra.algebraMap_self]; rfl)

def productAddAlgHom : L →ₐ[K] M := (productAddPullback V).restrictScalars K
def firstAlgHom : L →ₐ[K] M := (firstFactor V).restrictScalars K
def secondAlgHom : L →ₐ[K] M := (secondFactor V).restrictScalars K

private theorem productAdd_formula :
    Point.map (W' := W) (productAddAlgHom (F := F) W) (genericPoint V) =
      Point.map (W' := W) (firstAlgHom (F := F) W) (genericPoint V) +
        Point.map (W' := W) (secondAlgHom (F := F) W) (genericPoint V) :=
  productAdd_on_generic V

private theorem productBase_const (i : L →ₐ[F] M) (P : (W.baseChange F).Point) :
    Point.map (W' := W) (i.restrictScalars K)
      (Point.map (W' := W) (IsScalarTower.toAlgHom K F L) P) =
      Point.map (W' := W) (IsScalarTower.toAlgHom K F M) P := by
  rw [Point.map_map]
  apply congrArg (fun k : F →ₐ[K] M => Point.map (W' := W) k P)
  exact AlgHom.ext (fun x => i.commutes x)

private def prodAut (a c : PointCocycle W σ) (g : G) : M →ₐ[K] M :=
  twistAlgHom W (twistAutHom W σ c) (productCocycle W σ a c) g

private theorem prodAut_first (a c : PointCocycle W σ) (g : G) :
    (prodAut W σ a c g).comp (firstAlgHom (F := F) W) =
      (firstAlgHom (F := F) W).comp (twistAut W σ a g).toAlgHom :=
  AlgHom.ext (productTwist_first W σ a c g)

private theorem prodAut_second (a c : PointCocycle W σ) (g : G) :
    (prodAut W σ a c g).comp (secondAlgHom (F := F) W) =
      (secondAlgHom (F := F) W).comp (twistAut W σ c g).toAlgHom :=
  AlgHom.ext (productTwist_second W σ a c g)

/-- Addition of tautological points intertwines the product action with
the action of the summed point cocycle. -/
theorem productTwist_add (a c : PointCocycle W σ) (g : G) (x : L) :
    productTwistMap (K := K) (F := F) (G := G) W σ a c g (productAddPullback (F := F) V x) =
      productAddPullback V (twistMap W σ (addPointCocycle W σ a c) g x) := by
  let j := productAddAlgHom (F := F) W
  let π₀ := firstAlgHom (F := F) W
  let π₁ := secondAlgHom (F := F) W
  let j₀ := (prodAut W σ a c g).comp j
  let j₁ := j.comp (twistAut W σ (addPointCocycle W σ a c) g).toAlgHom
  let P : (W.baseChange L).Point := genericPoint V
  let A : (W.baseChange L).Point →+ (W.baseChange M).Point := Point.map (W' := W) j
  let B₀ : (W.baseChange L).Point →+ (W.baseChange M).Point := Point.map (W' := W) π₀
  let B₁ : (W.baseChange L).Point →+ (W.baseChange M).Point := Point.map (W' := W) π₁
  let U : (W.baseChange M).Point →+ (W.baseChange M).Point := Point.map (W' := W) (prodAut W σ a c g)
  let J₀ : (W.baseChange L).Point →+ (W.baseChange L).Point := Point.map (W' := W) (twistAut W σ a g).toAlgHom
  let J₁ : (W.baseChange L).Point →+ (W.baseChange L).Point := Point.map (W' := W) (twistAut W σ c g).toAlgHom
  let J : (W.baseChange L).Point →+ (W.baseChange L).Point :=
    Point.map (W' := W) (twistAut W σ (addPointCocycle W σ a c) g).toAlgHom
  let incL := Point.map (W' := W) (IsScalarTower.toAlgHom K F L)
  let incM := Point.map (W' := W) (IsScalarTower.toAlgHom K F M)
  have hf : A P = B₀ P+B₁ P := productAdd_formula (F := F) W
  have h₀ : J₀ P = P - incL (a.toFun g) := twistAut_generic W σ a g
  have h₁ : J₁ P = P - incL (c.toFun g) := twistAut_generic W σ c g
  have hj : J P = P - incL (a.toFun g + c.toFun g) :=
    twistAut_generic W σ (addPointCocycle W σ a c) g
  have e₀ : U (B₀ P) = B₀ (J₀ P) := by
    change Point.map (W' := W) (prodAut W σ a c g) (Point.map (W' := W) π₀ P) =
      Point.map (W' := W) π₀ (Point.map (W' := W) (twistAut W σ a g).toAlgHom P)
    rw [Point.map_map,Point.map_map,prodAut_first]
  have e₁ : U (B₁ P) = B₁ (J₁ P) := by
    change Point.map (W' := W) (prodAut W σ a c g) (Point.map (W' := W) π₁ P) =
      Point.map (W' := W) π₁ (Point.map (W' := W) (twistAut W σ c g).toAlgHom P)
    rw [Point.map_map,Point.map_map,prodAut_second]
  have H₀ : U (A P) = A (J P) := by
    rw [hf,map_add,e₀,e₁,h₀,h₁,hj,map_sub,map_sub,map_sub,hf]
    have hb₀ : B₀ (incL (a.toFun g)) = incM (a.toFun g) :=
      productBase_const W (firstFactor V) (a.toFun g)
    have hb₁ : B₁ (incL (c.toFun g)) = incM (c.toFun g) :=
      productBase_const W (secondFactor V) (c.toFun g)
    have ha : A (incL (a.toFun g+c.toFun g)) = incM (a.toFun g) + incM (c.toFun g) :=
      (productBase_const W (productAddPullback V) _).trans (map_add incM _ _)
    rw [hb₀,hb₁,ha]
    abel
  have H : Point.map (W' := W) j₀ P = Point.map (W' := W) j₁ P :=
    (Point.map_map (W' := W) j (prodAut W σ a c g) P).symm.trans
      (H₀.trans (Point.map_map (W' := W) (twistAut W σ (addPointCocycle W σ a c) g).toAlgHom j P))
  change Point.some (j₀ (genericX V)) (j₀ (genericY V)) _ =
    Point.some (j₁ (genericX V)) (j₁ (genericY V)) _ at H
  have hxy := Point.some.inj H
  have he : j₀.toRingHom = j₁.toRingHom := by
    apply fieldMap_ext (F := F) W
    · intro z
      change productTwistMap W σ a c g (productAddPullback V (algebraMap F L z)) =
        productAddPullback V (twistMap W σ (addPointCocycle W σ a c) g (algebraMap F L z))
      rw [(productAddPullback V).commutes,twistMap_constant,(productAddPullback V).commutes]
      change productTwistMap W σ a c g (secondFactor V (algebraMap F L z)) = _
      rw [productTwist_second,twistMap_constant]
      rfl
    · exact hxy.1
    · exact hxy.2
  exact DFunLike.congr_fun he x

end OverProduct

#print axioms twistAut_generic
#print axioms productTwist_add

end CasselsWeierstrassProductTwistAdditionScratch
