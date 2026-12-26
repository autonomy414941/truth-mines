module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Statements for Merikoski–Virtanen Conjecture `(E_m)` Counterexamples

The normal-orbit formulation of Merikoski and Virtanen's conjecture `(E₄)` in order five,
and the single elementary-symmetric coefficient immediately below the determinant for every
fixed `m ≥ 4` in order `m + 1`, as stated in *Czechoslovak Math. J.* 42 (1992), 193–198.
-/

@[expose] public section

open Matrix Finset Polynomial

namespace TruthMines.Results.MerikoskiVirtanenFourthCoefficient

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

/-- Since this is the coefficient of `X` in `det (X I + M)`, it is the
elementary symmetric function of degree `card ι - 1` of the eigenvalues of
`M`, with no sign convention depending on the parity of the dimension. -/
noncomputable def nearLast {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) : ℂ :=
  (-M).charpoly.coeff 1

/-- Merikoski--Virtanen's conjecture (E_m) when the matrix order is m+1.
The two summands have spectra a and b, with an arbitrary unitary transition. -/
def NearLastConjecture (ι : Type*) [Fintype ι] [DecidableEq ι] : Prop :=
  ∀ (a b : ι → ℂ) (U : Matrix.unitaryGroup ι ℂ),
    nearLast (Matrix.diagonal a + (U : Matrix _ _ _) * Matrix.diagonal b * star (U : Matrix _ _ _)) ∈
      convexHull ℝ (Set.range fun σ : Equiv.Perm ι =>
        nearLast (Matrix.diagonal fun i => a i + b (σ i)))

/-- Every fixed degree m>=4 fails already in order m+1: here m=k+4, and the
index type consists of four core coordinates and k+1 additional coordinates. -/
def AllHigherFixedOrdersFail : Prop :=
  ∀ k : ℕ, ¬ NearLastConjecture (Fin 4 ⊕ Fin (k+1))

/-- Disproof of Merikoski--Virtanen's conjecture `(E₄)` in order five. -/
def Claim.not_fourthCoefficientConjectureFive_proved : Prop :=
  ¬ FourthCoefficientConjectureFive

/-- Disproof of Merikoski--Virtanen's conjecture `(E_m)` for every fixed `m ≥ 4` in order `m + 1`. -/
def Claim.allHigherFixedOrdersFail_proved : Prop :=
  AllHigherFixedOrdersFail

end TruthMines.Results.MerikoskiVirtanenFourthCoefficient
