import CasselsWeierstrassVerticalReductionScratch

set_option autoImplicit false
noncomputable section

namespace CasselsWeierstrassVerticalSecantScratch

open WeierstrassCurve Affine Polynomial
open CasselsWeierstrassGoodReductionRingScratch CasselsWeierstrassVerticalDvrScratch
open CasselsWeierstrassVerticalReductionScratch
open scoped Polynomial.Bivariate

variable {R k : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R] [Field k]
variable (W : WeierstrassCurve.Affine R) (φ : R →+* k)

local notation "A" => W.CoordinateRing
local notation "T" => verticalRing W φ
local notation "F" => Affine.FunctionField (W.map φ)

abbrev verticalCoeff : R →+* T :=
  (algebraMap A T).comp (algebraMap R A)

def vX : T := algebraMap A T (CoordinateRing.mk W (C X))
def vY : T := algebraMap A T (CoordinateRing.mk W Y)
def secantDenom (a : R) : T := algebraMap A T (CoordinateRing.XClass W a)

private abbrev residueX : F :=
  algebraMap (W.map φ).CoordinateRing F (CoordinateRing.mk (W.map φ) (C X))

private abbrev residueY : F :=
  algebraMap (W.map φ).CoordinateRing F (CoordinateRing.mk (W.map φ) Y)

private abbrev residueScalar (a : k) : F :=
  algebraMap (W.map φ).CoordinateRing F (algebraMap k (W.map φ).CoordinateRing a)

theorem secantDenom_translateX (a : R) :
    secantDenom W φ a = vX W φ - verticalCoeff W φ a := by
  change algebraMap A T (CoordinateRing.mk W (C (X - C a))) =
    algebraMap A T (CoordinateRing.mk W (C X)) - algebraMap A T (algebraMap R A a)
  rw [Polynomial.C_sub,map_sub,map_sub]
  rfl

/-- The secant denominator has nonzero reduction at the genuine
generic point. Thus it is a unit of the vertical local ring,
regardless of the characteristic of the residue field. -/
theorem secantDenom_isUnit (a : R) : IsUnit (secantDenom W φ a) := by
  apply (IsLocalization.AtPrime.isUnit_to_map_iff T (verticalPrime W φ) _).2
  change specializeCoordinate W φ (CoordinateRing.XClass W a) ≠ 0
  change CoordinateRing.map W φ (CoordinateRing.XClass W a) ≠ 0
  rw [CoordinateRing.XClass,CoordinateRing.map_mk,Polynomial.map_C]
  change CoordinateRing.mk (W.map φ) (C ((X - C a).map φ)) ≠ 0
  rw [Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C]
  exact CoordinateRing.XClass_ne_zero (φ a)

@[simp]
theorem verticalReduction_vX : verticalReduction W φ (vX W φ) = residueX W φ := by
  rw [vX,verticalReduction_on_integral]
  change algebraMap (W.map φ).CoordinateRing F
    (CoordinateRing.map W φ (CoordinateRing.mk W (C X))) = _
  rw [CoordinateRing.map_mk,Polynomial.map_C]
  change algebraMap (W.map φ).CoordinateRing F (CoordinateRing.mk (W.map φ) (C (X.map φ))) = _
  rw [Polynomial.map_X]

@[simp]
theorem verticalReduction_vY : verticalReduction W φ (vY W φ) = residueY W φ := by
  rw [vY,verticalReduction_on_integral]
  change algebraMap (W.map φ).CoordinateRing F
    (CoordinateRing.map W φ (CoordinateRing.mk W Y)) = _
  rw [CoordinateRing.map_mk,Polynomial.map_X]

@[simp]
theorem verticalReduction_coeff (a : R) :
    verticalReduction W φ (verticalCoeff W φ a) = residueScalar W φ (φ a) := by
  change verticalReduction W φ (algebraMap A T (algebraMap R A a)) = _
  rw [verticalReduction_on_integral,specializeCoordinate_scalar]

/-- The genuine secant slope of the generic point and the integral
point lies in the vertical ring. -/
def verticalSlope (a b : R) : T :=
  (vY W φ - verticalCoeff W φ b) * ↑((secantDenom_isUnit W φ a).unit⁻¹)

theorem verticalReduction_slope (a b : R) :
    verticalReduction W φ (verticalSlope W φ a b) =
      (residueY W φ - residueScalar W φ (φ b)) /
        (residueX W φ - residueScalar W φ (φ a)) := by
  let f := verticalReduction W φ
  let u := (secantDenom_isUnit W φ a).unit
  change f ((vY W φ - verticalCoeff W φ b) * (↑(u⁻¹) : T)) = _
  have hu : (u : T) = secantDenom W φ a := (secantDenom_isUnit W φ a).unit_spec
  have hinv : f (↑(u⁻¹) : T) = (f (↑u : T))⁻¹ := by
    exact Units.val_inv_eq_inv_val (Units.map f.toMonoidHom u)
  rw [map_mul,map_sub,hinv,hu,secantDenom_translateX,map_sub,
    verticalReduction_vY,verticalReduction_coeff,verticalReduction_vX,verticalReduction_coeff,
    div_eq_mul_inv]

def verticalTranslateX (a b : R) : T :=
  (W.map (verticalCoeff W φ)).addX (vX W φ) (verticalCoeff W φ a) (verticalSlope W φ a b)

def verticalTranslateY (a b : R) : T :=
  (W.map (verticalCoeff W φ)).addY (vX W φ) (verticalCoeff W φ a)
    (vY W φ) (verticalSlope W φ a b)

private theorem verticalReduction_curve :
    (W.map (verticalCoeff W φ)).map (verticalReduction W φ) =
      (W.map φ).map (algebraMap k F) := by
  ext <;> apply verticalReduction_coeff

theorem verticalReduction_translateX (a b : R) :
    verticalReduction W φ (verticalTranslateX W φ a b) =
      ((W.map φ).map (algebraMap k F)).addX (residueX W φ) (residueScalar W φ (φ a))
        ((residueY W φ - residueScalar W φ (φ b)) /
          (residueX W φ - residueScalar W φ (φ a))) := by
  rw [verticalTranslateX,← map_addX,verticalReduction_curve,verticalReduction_vX,
    verticalReduction_coeff,verticalReduction_slope]

theorem verticalReduction_translateY (a b : R) :
    verticalReduction W φ (verticalTranslateY W φ a b) =
      ((W.map φ).map (algebraMap k F)).addY (residueX W φ) (residueScalar W φ (φ a))
        (residueY W φ) ((residueY W φ - residueScalar W φ (φ b)) /
          (residueX W φ - residueScalar W φ (φ a))) := by
  rw [verticalTranslateY,← map_addY,verticalReduction_curve,verticalReduction_vX,
    verticalReduction_coeff,verticalReduction_vY,verticalReduction_slope]

#print axioms verticalReduction_translateX
#print axioms verticalReduction_translateY
#print axioms secantDenom_isUnit
#print axioms verticalReduction_slope

end CasselsWeierstrassVerticalSecantScratch
