import CasselsWeierstrassProductTwistAdditionScratch
import CasselsWeierstrassReverseChordScratch
import CasselsTateGeneralGaugeCoverScratch
import CasselsSemilinearAlgebraicClosureCoverScratch

set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section

namespace CasselsTateLeftGeometricScalarScratch

open WeierstrassCurve Affine CategoryTheory Rep groupCohomology
open CasselsWeierstrassGenericPointScratch CasselsWeierstrassProductFieldScratch
open CasselsWeierstrassProductInvolutionScratch CasselsWeierstrassProductAdditionScratch
open CasselsWeierstrassAnyTranslationScratch CasselsWeierstrassRestrictedTwistScratch
open CasselsWeierstrassFunctionFieldMapScratch CasselsTateRightAdditivityScratch
open CasselsWeierstrassProductTwistScratch CasselsWeierstrassProductTwistAdditionScratch
open CasselsWeierstrassSymmetricProductCorrectionScratch CasselsWeierstrassReverseChordScratch
open CasselsTateGaugeTranslationScratch CasselsTateGeneralGaugeCoverScratch
open CasselsSemilinearAlgebraicClosureCoverScratch CasselsTwistedLineCochainScratch
open CasselsGeometricLineScalarCocycleScratch CasselsFiniteWeierstrassLineDivisorScratch
open CasselsWeierstrassTwistScratch (pointCoeff)
open scoped Classical WeierstrassCurve.Affine

variable {K F G : Type} [Field K] [Field F] [CharZero F] [Algebra K F] [Group G]
variable (W : WeierstrassCurve.Affine K) [W.IsElliptic] (σ : G →* Gal(F/K))
local notation "V" => W.baseChange F
local notation "L" => Affine.FunctionField (W.baseChange F)
local notation "M" => Affine.FunctionField (WeierstrassCurve.baseChange (W.baseChange F) (Affine.FunctionField (W.baseChange F)))

attribute [local instance] baseProductAlg baseProductTower productBaseK productBaseTowerF productBaseTowerL
attribute [local instance] funSMulF funSMulK firstBaseSMul secondBaseSMul prodSMulK
local instance : (W.baseChange F).IsElliptic :=
  inferInstanceAs (W.map (algebraMap K F)).IsElliptic

local instance : CharZero L := (RingHom.charZero_iff (algebraMap F L).injective).mp inferInstance
local instance : (W.baseChange L).IsElliptic :=
  inferInstanceAs (W.map (algebraMap K L)).IsElliptic
local instance : IsScalarTower K K L :=
  IsScalarTower.of_algebraMap_eq (fun _ => by rw [Algebra.algebraMap_self]; rfl)

private def constantLift : F →ₐ[K] L := IsScalarTower.toAlgHom K F L
private abbrev tautological : (W.baseChange L).Point := genericPoint V

private theorem sub_eq_of_decEq {S : Type} [Field S] (E' : WeierstrassCurve.Affine S)
    [E'.IsElliptic] (d₀ d₁ : DecidableEq S) (R P : E'.Point) :
    (letI := d₀; R-P) = (letI := d₁; R-P) := by
  cases Subsingleton.elim d₀ d₁
  rfl

private theorem productCocycle_reverse_translation
    (a c : PointCocycle W σ) :
    translatedCocycle W (twistAutHom W σ c) (productCocycle W σ (addPointCocycle W σ a c) c)
      (-(tautological (F := F) W)) = productCocycle W σ a c := by
  let j : F →ₐ[K] L := constantLift (F := F) W
  let P : (W.baseChange L).Point := tautological (F := F) W
  let τ := twistAutHom W σ c
  have h (g : G) : pointCoeff W (τ g) P = P - Point.map (W' := W) j (c.toFun g) :=
    twistAut_generic W σ c g
  have e (g : G) :
      (translatedCocycle W τ (productCocycle W σ (addPointCocycle W σ a c) c) (-P)).toFun g =
        (productCocycle W σ a c).toFun g := by
    have hg := h g
    letI : DecidableEq L := Classical.decEq L
    have hg' : pointCoeff W (τ g) P = P - Point.map (W' := W) j (c.toFun g) :=
      hg.trans (sub_eq_of_decEq (W.baseChange L) (fun x y => FractionRing.instDecidableEq x y)
        (Classical.decEq L) P (Point.map (W' := W) j (c.toFun g)))
    simp only [translatedCocycle,productCocycle,PointCocycle.push,MonoidHom.id_apply,addPointCocycle]
    change (Point.map (W' := W) j (a.toFun g + c.toFun g)) + -P -
      pointCoeff W (τ g) (-P) = Point.map (W' := W) j (a.toFun g)
    rw [map_add,map_neg,hg']
    abel
  cases a
  cases c
  change PointCocycle.mk _ _ = PointCocycle.mk _ _
  congr 1
  exact funext e

def firstUnits : Lˣ →* Mˣ := Units.map (firstFactor V).toMonoidHom
def secondUnits : Lˣ →* Mˣ := Units.map (secondFactor V).toMonoidHom
def addUnits : Lˣ →* Mˣ := Units.map (productAddPullback V).toMonoidHom

def leftSquare (b : PointCocycle W σ) (g : G) : Mˣ :=
  squareCorrectionUnit V (-b.toFun g)

private theorem leftSquare_reverse (c b : PointCocycle W σ) (g : G) :
    (chord W (twistAutHom W σ c) (productCocycle W σ b c) (-(tautological (F := F) W)) g)⁻¹ =
      leftSquare W σ b g := by
  unfold leftSquare chord
  change (lineUnit (W.baseChange L) (-tautological (F := F) W)
    (-(Point.map (W' := W) (constantLift (F := F) W) (b.toFun g))))⁻¹ = _
  rw [← map_neg]
  have hConst (R : Affine.Point V) :
    Point.map (W' := W) (constantLift (F := F) W) R = Point.map (W' := V) (Algebra.ofId F L) R := by
    cases R <;> rfl
  rw [hConst]
  exact inv_reverse_gauge_chord V (-b.toFun g)

private theorem productLine_first (a b c : PointCocycle W σ) (g h : G) :
    lineCochain W (twistAutHom W σ c) (productCocycle W σ a c) (productCocycle W σ b c) g h =
      firstUnits (F := F) W (lineCochain W σ a b g h) :=
  (lineCochain_push W σ (twistAutHom W σ c) (MonoidHom.id G)
    (constantLift (F := F) W) (productConstant_equivariant W σ c) a b g h).symm

private theorem gaugeUnit_on_first (v : Lˣ) :
    gaugeUnit (K := K) (F := L) W (-(tautological (F := F) W)) (firstUnits (F := F) W v) = addUnits (F := F) W v := by
  apply Units.ext
  change translationHom (W.baseChange L) (-(-tautological (F := F) W)) (firstFactor V v.val) =
    productAddPullback V v.val
  rw [neg_neg]
  rfl

def productLineDefect (a b c : PointCocycle W σ) (g h : G) : Mˣ :=
  letI : MulDistribMulAction G Mˣ := restrictedRationalUnitAction W (twistAutHom W σ c) (productCocycle W σ a c)
  addUnits (F := F) W (lineCochain W σ (addPointCocycle W σ a c) b g h) /
    (firstUnits (F := F) W (lineCochain W σ a b g h) * secondUnits (F := F) W (lineCochain W σ c b g h)) /
    unitBoundary (leftSquare W σ b) g h

private theorem boundary_inv {D U : Type} [Group D] [CommGroup U] [MulDistribMulAction D U]
    (v : D → U) (g h : D) :
    unitBoundary (fun j => (v j)⁻¹) g h = (unitBoundary v g h)⁻¹ := by
  have h₀ : g • (v h)⁻¹ = (g • v h)⁻¹ :=
    (MulDistribMulAction.toMulAut D U g).map_inv (v h)
  change (g • (v h)⁻¹) / (v (g*h))⁻¹ * (v g)⁻¹ = ((g • v h) / v (g*h) * v g)⁻¹
  rw [h₀]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ac_rfl

/-- The theorem-of-the-square defect is in the second factor when
divisors are compared in the first variable. This is reverse gauge
translation at the second generic point. -/
theorem leftDefect_in_second (a b c : PointCocycle W σ) (g h : G) :
    ∃ v : Lˣ, secondUnits (F := F) W v = productLineDefect W σ a b c g h := by
  let τ := twistAutHom W σ c
  let A := productCocycle W σ (addPointCocycle W σ a c) c
  let A₀ := productCocycle W σ a c
  let B := productCocycle W σ b c
  let Q := -(tautological (F := F) W)
  let T := AlgebraicClosure L
  letI : Field T := inferInstanceAs (Field (AlgebraicClosure L))
  letI : Algebra L T := inferInstanceAs (Algebra L (AlgebraicClosure L))
  letI kAlg : Algebra K T := ((algebraMap L T).comp (algebraMap K L)).toAlgebra
  letI : SMul L T := (inferInstance : Algebra L T).toSMul
  letI : SMul K T := kAlg.toSMul
  letI : IsScalarTower K L T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : IsAlgClosed T := inferInstanceAs (IsAlgClosed (AlgebraicClosure L))
  letI : CharZero T := (RingHom.charZero_iff (algebraMap L T).injective).mp inferInstance
  letI : Normal L T := inferInstance
  let v : L →ₐ[K] T := IsScalarTower.toAlgHom K L T
  have e : translatedCocycle W τ A Q = A₀ := productCocycle_reverse_translation W σ a c
  letI : MulDistribMulAction G Mˣ := restrictedRationalUnitAction W τ A₀
  have HH := gauge_units_on_cover W τ (liftAut (T := T) τ) v (liftProjection (T := T) τ)
    (liftProjection_surjective (T := T) τ) (liftAut_commutes (T := T) τ) A B Q
  dsimp only at HH
  rw [e] at HH
  obtain ⟨r,hr⟩ := HH g h
  let U : G → Mˣ := chord W τ B Q
  have hU : (fun i => (U i)⁻¹) = leftSquare W σ b :=
    funext (leftSquare_reverse W σ c b)
  have hr₀ : secondUnits (F := F) W r =
      firstUnits (F := F) W (lineCochain W σ a b g h) /
        addUnits (F := F) W (lineCochain W σ (addPointCocycle W σ a c) b g h) /
        unitBoundary (B := G) (U := Mˣ) U g h := by
    rw [productLine_first,productLine_first,gaugeUnit_on_first] at hr
    exact hr
  refine ⟨r⁻¹ / lineCochain W σ c b g h,?_⟩
  rw [map_div,map_inv,hr₀]
  change _ = addUnits (F := F) W (lineCochain W σ (addPointCocycle W σ a c) b g h) /
    (firstUnits (F := F) W (lineCochain W σ a b g h) * secondUnits (F := F) W (lineCochain W σ c b g h)) /
    unitBoundary (leftSquare W σ b) g h
  rw [← hU,boundary_inv]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ac_rfl

private theorem addPoint_comm (a c : PointCocycle W σ) :
    addPointCocycle W σ a c = addPointCocycle W σ c a := by
  have h : (fun g => a.toFun g + c.toFun g) = fun g => c.toFun g + a.toFun g :=
    funext fun g => add_comm _ _
  cases a
  cases c
  change PointCocycle.mk _ _ = PointCocycle.mk _ _
  congr 1

private def swapUnits : Mˣ →* Mˣ := Units.map (productSwapHom V).toMonoidHom

private theorem swap_first (x : Lˣ) : swapUnits (F := F) W (firstUnits (F := F) W x) = secondUnits (F := F) W x :=
  Units.ext (productSwap_first V x.val)

private theorem swap_second (x : Lˣ) : swapUnits (F := F) W (secondUnits (F := F) W x) = firstUnits (F := F) W x :=
  Units.ext (productSwap_second V x.val)

private theorem swap_add (x : Lˣ) : swapUnits (F := F) W (addUnits (F := F) W x) = addUnits (F := F) W x :=
  Units.ext (DFunLike.congr_fun (productSwap_addPullback V) x.val)

private theorem swap_swap (x : Mˣ) : swapUnits (F := F) W (swapUnits (F := F) W x) = x :=
  Units.ext (productSwap_involutive V x.val)

theorem swap_leftDefect (a b c : PointCocycle W σ) (g h : G) :
    swapUnits (F := F) W (productLineDefect W σ a b c g h) = productLineDefect W σ c b a g h := by
  let u := leftSquare W σ b
  let S := swapUnits (F := F) W
  letI : MulDistribMulAction G Mˣ := restrictedRationalUnitAction W (twistAutHom W σ c) (productCocycle W σ a c)
  let B₀ := unitBoundary u g h
  letI : MulDistribMulAction G Mˣ := restrictedRationalUnitAction W (twistAutHom W σ a) (productCocycle W σ c a)
  let B₁ := unitBoundary u g h
  have hSq (g : G) : S (u g) = u g := squareCorrectionUnit_swap V (-b.toFun g)
  have hA : S (Units.map (productTwistMap W σ a c g).toMonoidHom (u h)) =
      Units.map (productTwistMap W σ c a g).toMonoidHom (u h) := by
    have E := productTwist_swap W σ a c g (u h).val
    exact Units.ext (E.trans (congrArg (productTwistMap W σ c a g) (congrArg Units.val (hSq h))))
  have hb : S B₀ = B₁ := by
    change S (Units.map (productTwistMap W σ a c g).toMonoidHom (u h) / u (g*h) * u g) =
      Units.map (productTwistMap W σ c a g).toMonoidHom (u h) / u (g*h) * u g
    rw [map_mul,map_div,hA,hSq,hSq]
  change S (addUnits (F := F) W (lineCochain W σ (addPointCocycle W σ a c) b g h) /
      (firstUnits (F := F) W (lineCochain W σ a b g h) * secondUnits (F := F) W (lineCochain W σ c b g h)) / B₀) =
    addUnits (F := F) W (lineCochain W σ (addPointCocycle W σ c a) b g h) /
      (firstUnits (F := F) W (lineCochain W σ c b g h) * secondUnits (F := F) W (lineCochain W σ a b g h)) / B₁
  rw [map_div,map_div,map_mul,hb,swap_add,swap_first,swap_second,addPoint_comm W σ a c,
    mul_comm (secondUnits (F := F) W (lineCochain W σ a b g h))]

/-- The actual product line defect is a global scalar, not just a
family of functions independently constant in one variable. -/
theorem leftDefect_global_scalar (a b c : PointCocycle W σ) (g h : G) :
    ∃ r : Fˣ, Units.map (algebraMap F M).toMonoidHom r = productLineDefect W σ a b c g h := by
  obtain ⟨v,hv⟩ := leftDefect_in_second W σ a b c g h
  obtain ⟨u,hu⟩ := leftDefect_in_second W σ c b a g h
  have h₀ : firstUnits (F := F) W u = productLineDefect W σ a b c g h :=
    (swap_second W u).symm.trans ((congrArg (swapUnits (F := F) W) (hu.trans (swap_leftDefect W σ a b c g h).symm)).trans
      (swap_swap W _))
  obtain ⟨r,_,hr⟩ := product_factor_intersection V u v (h₀.trans hv.symm)
  refine ⟨r,?_⟩
  have hmap : secondUnits (F := F) W (Units.map (algebraMap F L).toMonoidHom r) =
      Units.map (algebraMap F M).toMonoidHom r := rfl
  exact hmap.symm.trans ((congrArg (secondUnits (F := F) W) hr).trans hv)

#print axioms leftDefect_global_scalar

#print axioms leftDefect_in_second

end CasselsTateLeftGeometricScalarScratch
