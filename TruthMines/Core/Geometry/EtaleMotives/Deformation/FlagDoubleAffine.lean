/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.CenterFamily

/-! # Closed flags in the two-parameter deformation
An affine centre X ⊆ Y ⊆ Z gives an actual closed X × A¹ inside D_Y Z.
This is the centre of the second deformation, not the simultaneous product filtration.
-/
open AlgebraicGeometry
open scoped Polynomial
namespace TruthMines.Core.Geometry.EtaleMotives.NormalDeformation
@[expose] public noncomputable section
universe u
variable {R : Type u} [CommRing R] (I J : Ideal R) (h : I ≤ J)

def flagCenterPolynomial : extendedRees I →+* Polynomial (R ⧸ J) :=
  (Polynomial.mapRingHom (Ideal.Quotient.factor h)).comp (centerPolynomial I)

theorem flagCenterPolynomial_surjective : Function.Surjective (flagCenterPolynomial I J h) :=
  (Polynomial.map_surjective _ (Ideal.Quotient.factor_surjective h)).comp (centerPolynomial_surjective I)

@[simp] theorem flagCenter_parameter : flagCenterPolynomial I J h (parameter I) = Polynomial.X := by
  simp [flagCenterPolynomial]

@[simp] theorem flagCenter_constant (x : R) :
    flagCenterPolynomial I J h (algebraMap R (extendedRees I) x) =
      Polynomial.C (Ideal.Quotient.mk J x) := by
  simp [flagCenterPolynomial, Ideal.Quotient.factor_mk]

theorem flagCenter_at_zero (z : extendedRees I) :
    Polynomial.constantCoeff (flagCenterPolynomial I J h z) =
      Ideal.Quotient.factor h (coneAugmentation I (specialize I z)) := by
  change ((centerPolynomial I z).map (Ideal.Quotient.factor h)).coeff 0 = _
  rw [Polynomial.coeff_map]
  exact congrArg (Ideal.Quotient.factor h) (centerPolynomial_at_zero I z)

def flagCylinderIdeal : Ideal (extendedRees I) := RingHom.ker (flagCenterPolynomial I J h)

abbrev flagDoubleDeformationRing : Type u := extendedRees (flagCylinderIdeal I J h)

def flagCylinderQuotient : (extendedRees I ⧸ flagCylinderIdeal I J h) ≃+* Polynomial (R ⧸ J) :=
  RingHom.quotientKerEquivOfSurjective (flagCenterPolynomial_surjective I J h)

end
end TruthMines.Core.Geometry.EtaleMotives.NormalDeformation
