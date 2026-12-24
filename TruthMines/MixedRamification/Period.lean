module

public import TruthMines.MixedRamification.MixedTensor
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Analysis.Real.Cardinality

/-!
# The distinguished real eigenspace of the six-dimensional system

Projection of a rational vector to the first place is √5 times that
vector plus its image under the integral square root of five.
-/

@[expose] public section

namespace TruthMines.MixedRamification

noncomputable section

open KS
open scoped TensorProduct

namespace Family

abbrev Q := form ℚ source

def t : ℝ := Real.sqrt 5

theorem t_square : t^2 = 5 := Real.sq_sqrt (by norm_num)

theorem t_bounds : 2 < t ∧ t < 3 := by
  have he := t_square
  have hn : 0 ≤ t := Real.sqrt_nonneg _
  constructor <;> nlinarith

theorem rm : RM Q sqrtFive 5 := by
  simpa only [one_smul] using multiplication factors_source.rm 1

/-- The two terms are conjugate eigenprojections up to a common scalar. -/
def project (x : Six) : ℝ ⊗[ℚ] Six :=
  (t ⊗ₜ[ℚ] x) + (1 ⊗ₜ[ℚ] sqrtFive x)

theorem project_eigen (x : Six) : sqrtFive.baseChange ℝ (project x) = t • project x := by
  rw [project, map_add, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, square_five,
    TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_add,
    TensorProduct.smul_tmul' t, TensorProduct.smul_tmul' t, smul_eq_mul, smul_eq_mul,
    Rat.smul_def, ← sq, t_square, mul_one, mul_one, add_comm]
  norm_num

def coefficient (x y : Six) : ℝ :=
  t * (Q.polarBilin x y : ℝ) + Q.polarBilin (sqrtFive x) y

theorem polar_rational (x y : Six) :
    (Q.baseChange ℝ).polarBilin (project x) (1 ⊗ₜ[ℚ] y) = coefficient x y := by
  rw [QuadraticForm.polarBilin_baseChange, project, map_add, LinearMap.add_apply,
    LinearMap.BilinForm.baseChange_tmul, LinearMap.BilinForm.baseChange_tmul,
    Rat.smul_def, Rat.smul_def, coefficient, mul_one, one_mul, mul_one, mul_comm]

theorem polar_project (x y : Six) :
    (Q.baseChange ℝ).polarBilin (project x) (project y) = 2*t * coefficient x y := by
  rw [QuadraticForm.polarBilin_baseChange, project, project]
  simp only [map_add, LinearMap.add_apply, LinearMap.BilinForm.baseChange_tmul, Rat.smul_def,
    ← rm.adjoint, square_five, map_smul, LinearMap.smul_apply, smul_eq_mul, Rat.cast_mul,
    Rat.cast_ofNat, coefficient]
  linear_combination -(Q.polarBilin x y : ℝ) * t_square

def axis : Six := ![1,0,0,0,0,0]
def row : Six := ![-1,-2,2,0,0,0]
def column : Six := ![0,0,0,1,-2,0]

end Family

end

end TruthMines.MixedRamification
