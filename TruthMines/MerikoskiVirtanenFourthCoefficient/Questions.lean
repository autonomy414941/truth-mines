module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.UnitaryGroup

/-! The normal-orbit formulation of Merikoski and Virtanen's conjecture (E₄)
in order five, as stated in Czechoslovak Math. J. 42 (1992), 193–198. -/

@[expose] public section

open Matrix Finset

namespace MerikoskiVirtanenFourthCoefficient

/-- The fourth elementary symmetric function of five complex numbers. -/
def fourth (x : Fin 5 → ℂ) : ℂ :=
  ∑ k : Fin 5, ∏ i ∈ Finset.univ.erase k, x i

/-- In order five the fourth elementary symmetric function of the eigenvalues
is precisely coefficient one of the ordinary characteristic polynomial. -/
def FourthCoefficientConjectureFive : Prop :=
  ∀ (a b : Fin 5 → ℂ) (U : Matrix.unitaryGroup (Fin 5) ℂ),
    (Matrix.diagonal a + (U : Matrix _ _ _) * Matrix.diagonal b * star (U : Matrix _ _ _)).charpoly.coeff 1
      ∈ convexHull ℝ (Set.range fun σ : Equiv.Perm (Fin 5) =>
          fourth (fun i => a i + b (σ i)))

end MerikoskiVirtanenFourthCoefficient
