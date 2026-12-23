import CasselsWeierstrassIntegralGenericFieldScratch
import CasselsWeierstrassVerticalSecantScratch
import CasselsWeierstrassAnyTranslationScratch

set_option autoImplicit false
noncomputable section

namespace CasselsWeierstrassVerticalGenericSecantScratch

open WeierstrassCurve Affine Polynomial
open CasselsWeierstrassIntegralGenericFieldScratch CasselsWeierstrassVerticalDvrScratch
open CasselsWeierstrassGoodReductionRingScratch CasselsWeierstrassVerticalSecantScratch
open CasselsWeierstrassGenericPointScratch CasselsWeierstrassAnyTranslationScratch
open CasselsWeierstrassVerticalReductionScratch
open scoped Polynomial.Bivariate Classical

variable {R K k : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R] [Field K] [Field k]
variable [Algebra R K] [IsFractionRing R K]
variable (W : WeierstrassCurve.Affine R) (φ : R →+* k)

local notation "A" => W.CoordinateRing
local notation "T" => verticalRing W φ
local notation "Wg" => W.map (algebraMap R K)
local notation "Lg" => Affine.FunctionField Wg

/-- The actual vertical local ring embeds in the true generic
Weierstrass function field, using the fraction-field identification. -/
def verticalGenericImage : T →+* Lg :=
  (integralToGenericFunction (K := K) W).comp (algebraMap T W.FunctionField)

theorem verticalGenericImage_injective :
    Function.Injective (verticalGenericImage (K := K) W φ) :=
  (integralToGenericFunction (K := K) W).injective.comp
    (IsFractionRing.injective T W.FunctionField)

@[simp]
theorem verticalGenericImage_of_coordinate (a : A) :
    verticalGenericImage (K := K) W φ (algebraMap A T a) =
      algebraMap (Affine.CoordinateRing Wg) Lg (CoordinateRing.map W (algebraMap R K) a) := by
  change integralToGenericFunction (K := K) W (algebraMap T W.FunctionField (algebraMap A T a)) = _
  rw [← IsScalarTower.algebraMap_apply A T W.FunctionField]
  exact integralToGenericFunction_of_coordinate W a

@[simp]
theorem verticalGenericImage_vX :
    verticalGenericImage (K := K) W φ (vX W φ) = genericX Wg := by
  rw [vX,verticalGenericImage_of_coordinate,CoordinateRing.map_mk,Polynomial.map_C]
  change algebraMap (Affine.CoordinateRing Wg) Lg
    (CoordinateRing.mk Wg (C ((X : R[X]).map (algebraMap R K)))) = _
  rw [Polynomial.map_X]
  rfl

@[simp]
theorem verticalGenericImage_vY :
    verticalGenericImage (K := K) W φ (vY W φ) = genericY Wg := by
  rw [vY,verticalGenericImage_of_coordinate,CoordinateRing.map_mk,Polynomial.map_X]
  rfl

@[simp]
theorem verticalGenericImage_coeff (a : R) :
    verticalGenericImage (K := K) W φ (verticalCoeff W φ a) =
      algebraMap K Lg (algebraMap R K a) := by
  change verticalGenericImage (K := K) W φ (algebraMap A T (algebraMap R A a)) = _
  rw [verticalGenericImage_of_coordinate]
  change algebraMap (Affine.CoordinateRing Wg) Lg
    (specializeCoordinate W (algebraMap R K) (algebraMap R A a)) = _
  rw [specializeCoordinate_scalar,← IsScalarTower.algebraMap_apply]

theorem verticalGenericImage_slope (a b : R) :
    verticalGenericImage (K := K) W φ (verticalSlope W φ a b) =
      (genericY Wg - algebraMap K Lg (algebraMap R K b)) /
        (genericX Wg - algebraMap K Lg (algebraMap R K a)) := by
  let f := verticalGenericImage (K := K) W φ
  let u := (secantDenom_isUnit W φ a).unit
  change f ((vY W φ - verticalCoeff W φ b) * (↑(u⁻¹) : T)) = _
  have hu : (u : T) = secantDenom W φ a := (secantDenom_isUnit W φ a).unit_spec
  have hi : f (↑(u⁻¹) : T) = (f (↑u : T))⁻¹ :=
    Units.val_inv_eq_inv_val (Units.map f.toMonoidHom u)
  rw [map_mul,map_sub,hi,hu,secantDenom_translateX,map_sub,
    verticalGenericImage_vY,verticalGenericImage_coeff,verticalGenericImage_vX,
    verticalGenericImage_coeff,div_eq_mul_inv]

private theorem verticalGenericImage_curve :
    (W.map (verticalCoeff W φ)).map (verticalGenericImage (K := K) W φ) =
      (Wg).baseChange Lg := by
  ext <;> apply verticalGenericImage_coeff

include φ in
private theorem genericX_ne_integralScalar (a : R) :
    genericX Wg ≠ algebraMap K Lg (algebraMap R K a) := by
  intro he
  have hδ : verticalGenericImage (K := K) W φ (secantDenom W φ a) = 0 := by
    rw [secantDenom_translateX,map_sub,verticalGenericImage_vX,verticalGenericImage_coeff,he,sub_self]
  have hz := (verticalGenericImage_injective (K := K) W φ)
    (hδ.trans (map_zero _).symm)
  exact (secantDenom_isUnit W φ a).ne_zero hz

private theorem genericCoords_translate {F : Type} [Field F] (V : WeierstrassCurve.Affine F)
    [V.IsElliptic] (a b : F) (h : V.Nonsingular a b)
    (hx : genericX V ≠ algebraMap F V.FunctionField a) :
    let L := V.FunctionField
    let xgen := genericX V
    let ygen := genericY V
    let a₀ := algebraMap F L a
    let b₀ := algebraMap F L b
    let ℓ := (ygen - b₀) / (xgen - a₀)
    let t := translationHom V (Affine.Point.some a b h)
    (V.baseChange L).addX xgen a₀ ℓ = t xgen ∧ (V.baseChange L).addY xgen a₀ ygen ℓ = t ygen := by
  let L := V.FunctionField
  letI : (V.baseChange L).IsElliptic :=
    inferInstanceAs (V.map (algebraMap F L)).IsElliptic
  let P := Affine.Point.some a b h
  let a' := algebraMap F L a
  let b' := algebraMap F L b
  have hg : (V.baseChange L).Nonsingular (genericX V) (genericY V) :=
    (Affine.equation_iff_nonsingular).1 (generic_equation V)
  have hp : (V.baseChange L).Nonsingular a' b' :=
    (V.baseChange_nonsingular (Algebra.ofId F L).injective a b).2 h
  have t := translationHom_on_generic V P
  change Affine.Point.some (translationHom V P (genericX V))
      (translationHom V P (genericY V)) _ =
    Affine.Point.some _ _ hg + Affine.Point.some _ _ hp at t
  have he := Affine.Point.some.inj (t.trans (Affine.Point.add_of_X_ne (h₁ := hg) (h₂ := hp) hx))
  dsimp only
  rw [← Affine.slope_of_X_ne (W := V.baseChange L) (y₁ := genericY V) (y₂ := b') hx]
  exact ⟨he.1.symm,he.2.symm⟩

/-- The vertical secant formula lifts the generic translated
x-coordinate for the actual function-field automorphism. -/
theorem verticalGenericImage_translateX [(Wg).IsElliptic]
    (a b : R) (h : (Wg).Nonsingular (algebraMap R K a) (algebraMap R K b)) :
    verticalGenericImage (K := K) W φ (verticalTranslateX W φ a b) =
      translationHom Wg (Affine.Point.some _ _ h) (genericX Wg) := by
  rw [verticalTranslateX,← map_addX,verticalGenericImage_curve,verticalGenericImage_vX,
    verticalGenericImage_coeff,verticalGenericImage_slope]
  exact (genericCoords_translate Wg _ _ h (genericX_ne_integralScalar W φ a)).1

/-- The same statement in the y-coordinate; no division by the
residue characteristic occurs in either coordinate. -/
theorem verticalGenericImage_translateY [(Wg).IsElliptic]
    (a b : R) (h : (Wg).Nonsingular (algebraMap R K a) (algebraMap R K b)) :
    verticalGenericImage (K := K) W φ (verticalTranslateY W φ a b) =
      translationHom Wg (Affine.Point.some _ _ h) (genericY Wg) := by
  rw [verticalTranslateY,← map_addY,verticalGenericImage_curve,verticalGenericImage_vX,
    verticalGenericImage_coeff,verticalGenericImage_vY,verticalGenericImage_slope]
  exact (genericCoords_translate Wg _ _ h (genericX_ne_integralScalar W φ a)).2

private theorem residueX_ne_integralScalar (a : R) :
    genericX (W.map φ) ≠ algebraMap k (Affine.FunctionField (W.map φ)) (φ a) := by
  intro he
  have hn := ((secantDenom_isUnit W φ a).map (verticalReduction W φ)).ne_zero
  apply hn
  rw [secantDenom_translateX,map_sub,verticalReduction_vX,verticalReduction_coeff]
  change genericX (W.map φ) - algebraMap k (Affine.FunctionField (W.map φ)) (φ a) = 0
  exact sub_eq_zero.mpr he

/-- Reduction of the lifted x-coordinate is actual translation on the
residue function field. -/
theorem verticalReduction_translateX_isTranslation [(W.map φ).IsElliptic]
    (a b : R) (h : (W.map φ).Nonsingular (φ a) (φ b)) :
    verticalReduction W φ (verticalTranslateX W φ a b) =
      translationHom (W.map φ) (Affine.Point.some _ _ h) (genericX (W.map φ)) := by
  rw [verticalReduction_translateX]
  exact (genericCoords_translate (W.map φ) _ _ h (residueX_ne_integralScalar W φ a)).1

theorem verticalReduction_translateY_isTranslation [(W.map φ).IsElliptic]
    (a b : R) (h : (W.map φ).Nonsingular (φ a) (φ b)) :
    verticalReduction W φ (verticalTranslateY W φ a b) =
      translationHom (W.map φ) (Affine.Point.some _ _ h) (genericY (W.map φ)) := by
  rw [verticalReduction_translateY]
  exact (genericCoords_translate (W.map φ) _ _ h (residueX_ne_integralScalar W φ a)).2

#print axioms verticalGenericImage_translateX
#print axioms verticalGenericImage_translateY
#print axioms verticalReduction_translateX_isTranslation
#print axioms verticalReduction_translateY_isTranslation

end CasselsWeierstrassVerticalGenericSecantScratch
