import CasselsWeierstrassRationalAngularScratch
import CasselsWeierstrassTwistScratch

set_option autoImplicit false
noncomputable section

namespace CasselsWeierstrassRestrictedTwistScratch

open WeierstrassCurve Affine
open CasselsWeierstrassFunctionFieldMapScratch CasselsWeierstrassAnyTranslationScratch
open CasselsWeierstrassAnyTranslationNaturalityScratch CasselsWeierstrassRationalAngularScratch
open CasselsWeierstrassTwistScratch (pointCoeff)
open scoped Classical

variable {K F : Type} [Field K] [Field F] [Algebra K F]
variable (W : WeierstrassCurve.Affine K) [W.IsElliptic]
variable {G : Type} [Group G] (σ : G →* Gal(F/K))

local notation "V" => W.baseChange F
local notation "E" => Affine.Point V
local notation "L" => Affine.FunctionField V

local instance : (W.baseChange F).IsElliptic :=
  inferInstanceAs (W.map (algebraMap K F)).IsElliptic

/-- An actual elliptic point cocycle on a group acting by a given
homomorphism of scalar automorphisms. This permits restriction to
decomposition groups without changing the base curve. -/
structure PointCocycle where
  toFun : G → E
  mul' (g h : G) : toFun (g*h) = toFun g + pointCoeff W (σ g) (toFun h)

theorem PointCocycle.one (a : PointCocycle W σ) : a.toFun 1 = 0 := by
  have h := a.mul' 1 1
  rw [one_mul,map_one] at h
  have he : pointCoeff W (1 : Gal(F/K)) (a.toFun 1) = a.toFun 1 := Point.map_id _
  rw [he] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

def twistMap (a : PointCocycle W σ) (g : G) : L →+* L :=
  (translationHom V (-a.toFun g)).toRingHom.comp (functionFieldMap W (σ g).toAlgHom)

@[instance_reducible]
def twistAction (a : PointCocycle W σ) : MulSemiringAction G L where
  smul g f := twistMap W σ a g f
  one_smul f := by
    change translationHom V (-a.toFun 1) (functionFieldMap W (σ 1).toAlgHom f) = f
    rw [a.one,neg_zero,translationHom_zero,map_one]
    change functionFieldMap W (AlgHom.id K F) f = f
    rw [functionFieldMap_id]
    rfl
  mul_smul g h f := by
    let C := fun k : G => functionFieldMap W (σ k).toAlgHom
    have hComp : C (g*h) f = C g (C h f) := by
      change functionFieldMap W (σ (g*h)).toAlgHom f = _
      rw [map_mul]
      exact DFunLike.congr_fun (functionFieldMap_comp W (σ h).toAlgHom (σ g).toAlgHom) f
    have ht (P : E) (x : L) : C g (translationHom V P x) =
        translationHom V (pointCoeff W (σ g) P) (C g x) :=
      DFunLike.congr_fun (functionFieldMap_translation W (σ g).toAlgHom P) x
    change translationHom V (-a.toFun (g*h)) (C (g*h) f) =
      translationHom V (-a.toFun g) (C g (translationHom V (-a.toFun h) (C h f)))
    rw [ht,map_neg,a.mul',neg_add,translationHom_add,hComp]
    rfl
  smul_one g := (twistMap W σ a g).map_one
  smul_zero g := (twistMap W σ a g).map_zero
  smul_mul g := (twistMap W σ a g).map_mul
  smul_add g := (twistMap W σ a g).map_add

theorem twistMap_constant (a : PointCocycle W σ) (g : G) (c : F) :
    twistMap W σ a g (algebraMap F L c) = algebraMap F L (σ g c) := by
  change translationHom V (-a.toFun g) (functionFieldMap W (σ g).toAlgHom (algebraMap F L c)) = _
  rw [functionFieldMap_coefficient]
  exact (translationHom V (-a.toFun g)).commutes _

/-- Restriction along a homomorphism and scalar extension preserve the
same cocycle, with actual coefficient semilinearity. -/
def PointCocycle.push {T : Type} [Field T] [Algebra K T]
    {H : Type} [Group H] (τ : H →* Gal(T/K)) (j : H →* G) (ν : F →ₐ[K] T)
    (hν : ∀ h, ν.comp (σ (j h)).toAlgHom = (τ h).toAlgHom.comp ν)
    (a : PointCocycle W σ) : PointCocycle W τ where
  toFun h := Point.map (W' := W) ν (a.toFun (j h))
  mul' g h := by
    change Point.map (W' := W) ν (a.toFun (j (g*h))) =
      Point.map (W' := W) ν (a.toFun (j g)) +
        Point.map (W' := W) (τ g).toAlgHom (Point.map (W' := W) ν (a.toFun (j h)))
    rw [map_mul,a.mul',map_add]
    congr 1
    change Point.map (W' := W) ν (Point.map (W' := W) (σ (j g)).toAlgHom (a.toFun (j h))) = _
    rw [Point.map_map,Point.map_map,hν]

/-- The actual map between function fields intertwines the twisted
actions after changing scalar field and group. -/
theorem twistMap_push {T : Type} [Field T] [Algebra K T]
    {H : Type} [Group H] (τ : H →* Gal(T/K)) (j : H →* G) (ν : F →ₐ[K] T)
    (hν : ∀ h, ν.comp (σ (j h)).toAlgHom = (τ h).toAlgHom.comp ν)
    (a : PointCocycle W σ) (h : H) (f : L) :
    functionFieldMap W ν (twistMap W σ a (j h) f) =
      twistMap W τ (a.push W σ τ j ν hν) h (functionFieldMap W ν f) := by
  let Cv := functionFieldMap W ν
  let S := functionFieldMap W (σ (j h)).toAlgHom
  let Tm := functionFieldMap W (τ h).toAlgHom
  have hcoeff : Cv (S f) = Tm (Cv f) :=
    DFunLike.congr_fun
      ((functionFieldMap_comp W (σ (j h)).toAlgHom ν).symm.trans
        ((congrArg (functionFieldMap W) (hν h)).trans
          (functionFieldMap_comp W ν (τ h).toAlgHom))) f
  have hT : Cv (translationHom V (-a.toFun (j h)) (S f)) =
      translationHom (W.baseChange T) (Point.map (W' := W) ν (-a.toFun (j h))) (Cv (S f)) :=
    DFunLike.congr_fun (functionFieldMap_translation W ν (-a.toFun (j h))) (S f)
  refine hT.trans ?_
  change _ = translationHom (W.baseChange T) (-(Point.map (W' := W) ν (a.toFun (j h)))) (Tm (Cv f))
  rw [map_neg,hcoeff]

variable [CharZero F]

def angularAt (Q : E) : Lˣ →* Fˣ :=
  (coefficient W).comp (Units.map (translationHom V Q).toRingHom)

theorem angularAt_constant (Q : E) (c : Fˣ) :
    angularAt W Q (Units.map (algebraMap F L) c) = c := by
  have hc : Units.map (translationHom V Q).toRingHom.toMonoidHom
      (Units.map (algebraMap F L) c) = Units.map (algebraMap F L) c :=
    Units.ext (AlgHom.commutes (translationHom V Q) c.val)
  exact (congrArg (coefficient W) hc).trans (coefficient_constant W c)

set_option maxHeartbeats 300000 in
theorem angularAt_equivariant (a : PointCocycle W σ) (g : G) (Q : E)
    (hQ : a.toFun g + pointCoeff W (σ g) Q = Q) (f : Lˣ) :
    angularAt W Q (Units.map (twistMap W σ a g).toMonoidHom f) =
      Units.map (σ g).toAlgHom (angularAt W Q f) := by
  let C := functionFieldMap W (σ g).toAlgHom
  let t := (translationHom V Q).toRingHom
  have hpt : Q + -a.toFun g = pointCoeff W (σ g) Q := by
    calc
      _ = (a.toFun g + pointCoeff W (σ g) Q) + -a.toFun g :=
        congrArg (fun P : E => P + -a.toFun g) hQ.symm
      _ = _ := by abel
  have hs : t (twistMap W σ a g f.val) = C (t f.val) := by
    have hT := DFunLike.congr_fun (functionFieldMap_translation W (σ g).toAlgHom Q) f.val
    change ((translationHom V Q).comp (translationHom V (-a.toFun g))) (C f.val) = C (t f.val)
    rw [← translationHom_add]
    exact (congrArg (fun P => translationHom V P (C f.val)) hpt).trans hT.symm
  have hu : Units.map t.toMonoidHom (Units.map (twistMap W σ a g).toMonoidHom f) =
      Units.map C.toMonoidHom (Units.map t.toMonoidHom f) := Units.ext hs
  exact (congrArg (coefficient W) hu).trans
    (coefficient_natural W (σ g).toAlgHom (Units.map t.toMonoidHom f))

#print axioms twistMap_push
#print axioms angularAt_equivariant

end CasselsWeierstrassRestrictedTwistScratch
