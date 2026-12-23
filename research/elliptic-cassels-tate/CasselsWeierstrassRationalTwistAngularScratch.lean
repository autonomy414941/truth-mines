import CasselsWeierstrassRationalAngularScratch
import CasselsWeierstrassTwistScratch
import CasselsWeierstrassFieldActionScratch

set_option autoImplicit false
noncomputable section

namespace CasselsWeierstrassRationalTwistAngularScratch

open WeierstrassCurve Affine
open CasselsWeierstrassFunctionFieldMapScratch CasselsWeierstrassAnyTranslationScratch
open CasselsWeierstrassRationalAngularScratch
open CasselsWeierstrassAnyTranslationNaturalityScratch
open CasselsWeierstrassTwistScratch (pointCoeff PointCocycle)
open scoped Classical

variable {K F : Type} [Field K] [Field F] [Algebra K F]
variable (W : WeierstrassCurve.Affine K) [W.IsElliptic]
local notation "V" => W.baseChange F
local notation "L" => Affine.FunctionField V
local notation "E" => Affine.Point V
local notation "G" => Gal(F/K)

local instance : (W.baseChange F).IsElliptic :=
  inferInstanceAs (W.map (algebraMap K F)).IsElliptic

private theorem coefficientPointOne (P : E) : pointCoeff W (1 : G) P = P :=
  Point.map_id P

private theorem coefficientPointMul (g h : G) (P : E) :
    pointCoeff W (g*h) P = pointCoeff W g (pointCoeff W h P) :=
  (Point.map_map h.toAlgHom g.toAlgHom P).symm

theorem cocycleOne (a : PointCocycle (F := F) W) : a.toFun 1 = 0 := by
  have h := a.mul' 1 1
  rw [one_mul,coefficientPointOne] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

@[instance_reducible]
def twistPointAction (a : PointCocycle (F := F) W) : MulAction G E where
  smul g P := a.toFun g + pointCoeff W g P
  one_smul P := by
    change a.toFun 1 + pointCoeff W (1:G) P = P
    rw [cocycleOne,coefficientPointOne,zero_add]
  mul_smul g h P := by
    change a.toFun (g*h) + pointCoeff W (g*h) P =
      a.toFun g + pointCoeff W g (a.toFun h + pointCoeff W h P)
    rw [a.mul',coefficientPointMul,map_add,add_assoc]

def twistFunctionHom (a : PointCocycle (F := F) W) (g : G) : L →+* L :=
  (translationHom V (-a.toFun g)).toRingHom.comp (functionFieldMap W g.toAlgHom)

theorem functionFieldMap_translation_apply (g : G) (P : E) (f : L) :
    functionFieldMap W g.toAlgHom (translationHom V P f) =
      translationHom V (pointCoeff W g P) (functionFieldMap W g.toAlgHom f) :=
  DFunLike.congr_fun (functionFieldMap_translation W g.toAlgHom P) f

theorem functionFieldMap_mul_apply (g h : G) (f : L) :
    functionFieldMap W (g*h).toAlgHom f =
      functionFieldMap W g.toAlgHom (functionFieldMap W h.toAlgHom f) :=
  DFunLike.congr_fun (functionFieldMap_comp W h.toAlgHom g.toAlgHom) f

/-- The pullback by the inverse permutation of the actual twisted
elliptic torsor, hence contravariant with the required minus sign. -/
@[instance_reducible]
def twistFunctionAction (a : PointCocycle (F := F) W) : MulSemiringAction G L where
  smul g f := twistFunctionHom W a g f
  one_smul f := by
    change translationHom V (-a.toFun 1) (functionFieldMap W (AlgHom.id K F) f) = f
    rw [cocycleOne,neg_zero,translationHom_zero,functionFieldMap_id]
    rfl
  mul_smul g h f := by
    change translationHom V (-a.toFun (g*h)) (functionFieldMap W (g*h).toAlgHom f) =
      translationHom V (-a.toFun g) (functionFieldMap W g.toAlgHom
        (translationHom V (-a.toFun h) (functionFieldMap W h.toAlgHom f)))
    rw [functionFieldMap_translation_apply, map_neg,a.mul',neg_add,
      translationHom_add,functionFieldMap_mul_apply]
    rfl
  smul_zero g := (twistFunctionHom W a g).map_zero
  smul_one g := (twistFunctionHom W a g).map_one
  smul_add g f u := (twistFunctionHom W a g).map_add f u
  smul_mul g f u := (twistFunctionHom W a g).map_mul f u

/-- The twisted action on rational functions extends the ordinary
action on scalars. -/
theorem twistFunctionAction_constant (a : PointCocycle (F := F) W) (g : G) (z : F) :
    (twistFunctionAction W a).smul g (algebraMap F L z) = algebraMap F L (g z) := by
  change translationHom V (-a.toFun g) (functionFieldMap W g.toAlgHom (algebraMap F L z)) = _
  rw [functionFieldMap_coefficient,AlgHom.commutes]
  rfl

/-- An actual rational point of the twist conjugates its action on
functions to the ordinary scalar Galois action. -/
theorem translation_conjugates_twist (a : PointCocycle (F := F) W) (g : G) (Q : E)
    (hQ : (twistPointAction W a).smul g Q = Q) (f : L) :
    translationHom V Q ((twistFunctionAction W a).smul g f) =
      functionFieldMap W g.toAlgHom (translationHom V Q f) := by
  change a.toFun g + pointCoeff W g Q = Q at hQ
  have he : Q + -a.toFun g = pointCoeff W g Q := by
    calc
      _ = (a.toFun g + pointCoeff W g Q) + -a.toFun g :=
        congrArg (fun P : E => P + -a.toFun g) hQ.symm
      _ = _ := by abel
  change translationHom V Q (translationHom V (-a.toFun g) (functionFieldMap W g.toAlgHom f)) = _
  rw [functionFieldMap_translation_apply,← he,translationHom_add]
  rfl

theorem point_fixed_of_coboundary (a : PointCocycle (F := F) W) (P : E)
    (h : ∀ g, a.toFun g = pointCoeff W g P - P) :
    ∀ g, (twistPointAction W a).smul g (-P) = -P := by
  intro g
  change a.toFun g + pointCoeff W g (-P) = -P
  rw [h,map_neg]
  abel

variable [CharZero F]

def twistAngular (Q : E) : Lˣ →* Fˣ :=
  (coefficient W).comp (Units.map (translationHom V Q).toRingHom)

set_option maxHeartbeats 500000 in
/-- A rational point on the actual finite-field twist yields an
equivariant angular retraction on rational functions. For a
coboundary, use the negative of the lifting point. -/
theorem twistAngular_equivariant (a : PointCocycle (F := F) W) (g : G)
    (Q : E) (hQ : (twistPointAction W a).smul g Q = Q) (f : Lˣ) :
    twistAngular W Q (Units.map (twistFunctionHom W a g).toMonoidHom f) =
      Units.map g.toAlgHom (twistAngular W Q f) := by
  simp only [twistAngular,MonoidHom.comp_apply]
  let t : L →+* L := (translationHom V Q).toRingHom
  let c : L →+* L := functionFieldMap W g.toAlgHom
  have hU : Units.map t.toMonoidHom (Units.map (twistFunctionHom W a g).toMonoidHom f) =
      Units.map c.toMonoidHom (Units.map t.toMonoidHom f) :=
    Units.ext (translation_conjugates_twist W a g Q hQ (f : L))
  exact (congrArg (coefficient W) hU).trans
    (coefficient_natural (F := F) (T := F) W g.toAlgHom (Units.map t.toMonoidHom f))

theorem twistAngular_constant (Q : E) (c : Fˣ) :
    twistAngular W Q (Units.map (algebraMap F L) c) = c := by
  simp only [twistAngular,MonoidHom.comp_apply]
  let t : L →+* L := (translationHom V Q).toRingHom
  let i : F →+* L := algebraMap F L
  have hc : Units.map t.toMonoidHom (Units.map i.toMonoidHom c) = Units.map i.toMonoidHom c :=
    Units.ext (AlgHom.commutes (translationHom V Q) (c : F))
  exact (congrArg (coefficient W) hc).trans (coefficient_constant W c)

#print axioms twistAngular_equivariant
#print axioms twistAngular_constant

end CasselsWeierstrassRationalTwistAngularScratch
