/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-! # Actual coefficient maps on rational function fields -/

@[expose] public noncomputable section

open Polynomial
open scoped RatFunc nonZeroDivisors
attribute [local instance] Polynomial.algebra

namespace TruthMines.Core.FieldTheory.RationalFunction

universe u v w
variable {K : Type u} {L : Type v} {M : Type w}
variable [Field K] [Field L] [Field M]

theorem mapNonzero (f : K →+* L) :
    K[X]⁰ ≤ L[X]⁰.comap (Polynomial.mapRingHom f) := by
  intro p hp
  exact mem_nonZeroDivisors_iff_ne_zero.mpr
    ((Polynomial.map_ne_zero_iff f.injective).2 (nonZeroDivisors.ne_zero hp))

/-- Change the coefficients of the actual rational function. -/
def coefficientMap (f : K →+* L) : RatFunc K →+* RatFunc L :=
  RatFunc.mapRingHom (Polynomial.mapRingHom f) (mapNonzero f)

@[simp] theorem coefficientMap_polynomial (f : K →+* L) (p : K[X]) :
    coefficientMap f (algebraMap K[X] (RatFunc K) p) =
      algebraMap L[X] (RatFunc L) (p.map f) := by
  rw [← div_one (algebraMap K[X] (RatFunc K) p)]
  change RatFunc.map (Polynomial.mapRingHom f) (mapNonzero f) (algebraMap K[X] (RatFunc K) p / 1) = _
  rw [← map_one (algebraMap K[X] (RatFunc K)), RatFunc.map_apply_div]
  simp

@[simp] theorem coefficientMap_const (f : K →+* L) (x : K) :
    coefficientMap f (algebraMap K (RatFunc K) x) = algebraMap L (RatFunc L) (f x) := by
  rw [IsScalarTower.algebraMap_apply K K[X] (RatFunc K),
    IsScalarTower.algebraMap_apply L L[X] (RatFunc L)]
  simp only [Polynomial.algebraMap_eq, coefficientMap_polynomial, Polynomial.map_C]

@[simp] theorem coefficientMap_id :
    coefficientMap (RingHom.id K) = RingHom.id (RatFunc K) := by
  ext x
  induction x using RatFunc.induction_on with
  | f p q hq => simp

theorem coefficientMap_comp (f : K →+* L) (g : L →+* M) :
    coefficientMap (g.comp f) = (coefficientMap g).comp (coefficientMap f) := by
  ext x
  induction x using RatFunc.induction_on with
  | f p q hq => simp [Polynomial.map_map]

variable [Algebra K L]

theorem constant_algebraMap_eq :
    algebraMap (RatFunc K) (RatFunc L) = coefficientMap (algebraMap K L) := by
  apply RingHom.ext
  intro x
  induction x using RatFunc.induction_on with
  | f p q hq =>
    simp only [map_div₀, coefficientMap_polynomial, ← IsScalarTower.algebraMap_apply K[X] (RatFunc K),
      IsScalarTower.algebraMap_apply K[X] L[X] (RatFunc L)]
    rfl

end TruthMines.Core.FieldTheory.RationalFunction
