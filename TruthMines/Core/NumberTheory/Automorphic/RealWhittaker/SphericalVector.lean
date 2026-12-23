module
public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.GramIwasawa
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
/-! # Gram-coordinate spherical inducing section on the actual real general linear group -/
@[expose] public section
noncomputable section
open Set Matrix BigOperators
open scoped Matrix
namespace TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
set_option autoImplicit false
variable {n:ℕ}
local notation "Ix" => Fin n
local notation "Mat" => Matrix Ix Ix ℝ
local notation "GL" => Matrix.GeneralLinearGroup Ix ℝ
def rootShift (i:Ix):ℂ:=((n:ℂ)-1)/2-(i.val:ℂ)

def sphericalVector (a:Ix→ℂ)(g:GL):ℂ:=
  ∏i:Ix,(diagonalCoordinate g i:ℂ)^(a i+rootShift i)
@[simp] theorem sphericalVector_one (a:Ix→ℂ):sphericalVector a (1:GL)=1:=by simp [sphericalVector]

theorem sphericalVector_right_orthogonal (a:Ix→ℂ)(g k:GL)(hk:(k:Mat)∈Matrix.orthogonalGroup Ix ℝ):
    sphericalVector a (g*k)=sphericalVector a g:=by
  unfold sphericalVector diagonalCoordinate
  simp only [flagVolume_right_orthogonal _ g k hk]

theorem sphericalVector_left_upper (a:Ix→ℂ)(b g:GL)(upper:(b:Mat).IsUpperTriangular):
    sphericalVector a (b*g)=(∏i:Ix,((|(b:Mat) i i|:ℝ):ℂ)^(a i+rootShift i))*sphericalVector a g:=by
  unfold sphericalVector
  rw [←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [diagonalCoordinate_upper _ _ upper]
  rw [Complex.ofReal_mul]
  exact Complex.mul_cpow_ofReal_nonneg (abs_nonneg _) (diagonalCoordinate_pos _ _).le _
end TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
