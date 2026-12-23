import CasselsGeometricLocalResidualScratch

set_option autoImplicit false
noncomputable section

namespace CasselsTateGaugeTranslationScratch

open WeierstrassCurve Affine CategoryTheory Rep groupCohomology
open CasselsWeierstrassRestrictedTwistScratch CasselsWeierstrassFunctionFieldMapScratch
open CasselsWeierstrassAnyTranslationScratch CasselsWeierstrassAnyTranslationNaturalityScratch
open CasselsWeierstrassTwistScratch (pointCoeff)
open CasselsGeometricLineScalarCocycleScratch CasselsGeometricLocalResidualScratch
open CasselsTwistedLineCochainScratch CasselsFiniteWeierstrassLineDivisorScratch
open CasselsWeierstrassGeometricLineDivisorScratch CasselsWeierstrassProjectiveDivisorExactScratch
open CasselsWeierstrassDivisorActionsScratch CasselsDegreeZeroOmitPointScratch
open CasselsScalarObstructionLiftScratch
open scoped Classical WeierstrassCurve.Affine

variable {K F : Type} [Field K] [Field F] [Algebra K F]
variable (W : WeierstrassCurve.Affine K) [W.IsElliptic]
variable {Γ : Type} [Group Γ] (σ : Γ →* Gal(F/K))

local notation "V" => W.baseChange F
local notation "L" => Affine.FunctionField (W.baseChange F)
local notation "E" => Affine.Point (W.baseChange F)
local notation "D₀" => AddMonoidHom.ker (degree E)

local instance : (W.baseChange F).IsElliptic :=
  inferInstanceAs (W.map (algebraMap K F)).IsElliptic

private theorem pointCoeff_mul_finite (g h : Gal(F/K)) (P : E) :
    pointCoeff W (g*h) P = pointCoeff W g (pointCoeff W h P) :=
  (Point.map_map h.toAlgHom g.toAlgHom P).symm

/-- Changing an actual point cocycle by the 0-cochain Q.
Translation by Q goes from the old twist to the new one. -/
def translatedCocycle (a : PointCocycle W σ) (Q : E) : PointCocycle W σ where
  toFun g := a.toFun g + Q - pointCoeff W (σ g) Q
  mul' g h := by
    rw [a.mul',σ.map_mul,pointCoeff_mul_finite,map_sub,map_add]
    abel

theorem translated_fixed_point (a : PointCocycle W σ) (Q P : E)
    (hP : ∀ g, a.toFun g + pointCoeff W (σ g) P = P) (g : Γ) :
    (translatedCocycle W σ a Q).toFun g + pointCoeff W (σ g) (P+Q) = P+Q := by
  change a.toFun g + Q - pointCoeff W (σ g) Q + pointCoeff W (σ g) (P+Q) = P+Q
  calc
    _ = (a.toFun g + pointCoeff W (σ g) P) + Q := by rw [map_add]; abel
    _ = _ := congrArg (fun R => R+Q) (hP g)

theorem translated_twistMap (a : PointCocycle W σ) (Q : E) (g : Γ) (f : L) :
    translationHom V (-Q) (twistMap W σ a g f) =
      twistMap W σ (translatedCocycle W σ a Q) g (translationHom V (-Q) f) := by
  let C := functionFieldMap W (σ g).toAlgHom
  let a' := translatedCocycle W σ a Q
  have h : C (translationHom V (-Q) f) =
      translationHom V (-(pointCoeff W (σ g) Q)) (C f) := by
    have he := DFunLike.congr_fun (functionFieldMap_translation W (σ g).toAlgHom (-Q)) f
    change C (translationHom V (-Q) f) = translationHom V (pointCoeff W (σ g) (-Q)) (C f) at he
    rw [map_neg] at he
    exact he
  change translationHom V (-Q) (translationHom V (-a.toFun g) (C f)) =
    translationHom V (-a'.toFun g) (C (translationHom V (-Q) f))
  rw [h]
  change (translationHom V (-Q)).comp (translationHom V (-a.toFun g)) (C f) =
    (translationHom V (-a'.toFun g)).comp (translationHom V (-(pointCoeff W (σ g) Q))) (C f)
  rw [← translationHom_add,← translationHom_add]
  have he : -Q + -a.toFun g =
      -a'.toFun g + -(pointCoeff W (σ g) Q) := by
    change -Q + -a.toFun g =
      -(a.toFun g + Q - pointCoeff W (σ g) Q) + -(pointCoeff W (σ g) Q)
    abel
  rw [he]

/-- Actual translation induces the change-of-representative map on
the rational-unit coefficient representation. -/
def translatedTwistCoefficient (a : PointCocycle W σ) (Q : E) :
    twistUnitRep W σ a ⟶ twistUnitRep W σ (translatedCocycle W σ a Q) :=
  Rep.ofHom ⟨(Units.map (translationHom V (-Q)).toRingHom.toMonoidHom).toAdditive.toIntLinearMap,
    fun g => by
      apply LinearMap.ext
      intro u
      exact congrArg Additive.ofMul (Units.ext
        (translated_twistMap W σ a Q g (show Additive Lˣ from u).toMul.val))⟩

theorem translation_constant_square (a : PointCocycle W σ) (Q : E) :
    scalarCoefficient W σ a ≫ translatedTwistCoefficient W σ a Q =
      scalarCoefficient W σ (translatedCocycle W σ a Q) := by
  apply Rep.hom_ext
  apply DFunLike.ext
  intro z
  exact congrArg Additive.ofMul (Units.ext
    ((translationHom V (-Q)).commutes (show Additive Fˣ from z).toMul.val))

theorem translated_angularAt [CharZero F] (P Q : E) (u : Lˣ) :
    angularAt W (P+Q) (Units.map (translationHom V (-Q)).toRingHom.toMonoidHom u) =
      angularAt W P u := by
  apply congrArg (CasselsWeierstrassRationalAngularScratch.coefficient W)
  apply Units.ext
  change ((translationHom V (P+Q)).comp (translationHom V (-Q))) u.val =
    translationHom V P u.val
  rw [← translationHom_add,add_assoc,add_neg_cancel,add_zero]

#print axioms translatedTwistCoefficient
#print axioms translation_constant_square
#print axioms translated_angularAt

end CasselsTateGaugeTranslationScratch
