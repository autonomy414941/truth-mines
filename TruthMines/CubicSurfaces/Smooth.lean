import TruthMines.Core.NumberTheory.AdelicPlaceCharges
import TruthMines.Core.NumberTheory.SurfaceSieve.ProjectiveTangent

/-! # Smoothness of projective cubic surfaces over `ℚ̄` -/

open MvPolynomial TruthMines.Core.NumberTheory.SurfaceSieve
open scoped Classical
noncomputable section
namespace CubicSurfaces

/-- The projective hypersurface has no singular point over the algebraic closure.
For a cubic the Euler identity puts every zero of the gradient on the surface. -/
def Smooth (F : Form) :=
  ∀ x : Vec (AlgebraicClosure ℚ), (∀ j, value (pderiv j F) x = 0) → x = 0

end CubicSurfaces
