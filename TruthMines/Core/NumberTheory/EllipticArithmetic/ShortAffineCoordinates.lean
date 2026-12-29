module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.AffinePointChange
public import TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction.AffinePointCoordinates
import Mathlib.Tactic.LinearCombination

/-!
# Short Weierstrass affine coordinates

The two projections of the native coordinate pair on a short Weierstrass
model (zero at the point at infinity), and its cubic equation.
-/

@[expose] public section

noncomputable section

open WeierstrassCurve

namespace TruthMines.Core.NumberTheory.EllipticArithmetic

/-- Native affine x-coordinate of a short Weierstrass point, zero at infinity. -/
def shortPointX {K : Type*} [Field K] {A B : K} :
    (shortWeierstrassCurve A B).toAffine.Point → K :=
  fun P ↦ (LocalReduction.nativeAffineCoordinates (shortWeierstrassCurve A B) P).1

/-- Native affine y-coordinate of a short Weierstrass point, zero at infinity. -/
def shortPointY {K : Type*} [Field K] {A B : K} :
    (shortWeierstrassCurve A B).toAffine.Point → K :=
  fun P ↦ (LocalReduction.nativeAffineCoordinates (shortWeierstrassCurve A B) P).2

/-- The cubic equation in affine coordinates on the short Weierstrass model. -/
theorem shortCurve_eq_of_affine {F : Type*} [Field F] {A B x y : F}
    (heq : (shortWeierstrassCurve A B).toAffine.Equation x y) :
    y ^ 2 = x ^ 3 + A * x + B := by
  have h0 := ((shortWeierstrassCurve A B).toAffine.equation_iff x y).mp heq
  dsimp [shortWeierstrassCurve] at h0
  linear_combination h0

end TruthMines.Core.NumberTheory.EllipticArithmetic
