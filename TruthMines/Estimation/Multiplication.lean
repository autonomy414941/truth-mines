module

public import TruthMines.Estimation.Smooth
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Multiplication operators and the Euclidean gradient pairing -/

@[expose] public noncomputable section

open scoped Classical ContDiff RealInnerProductSpace
open Finset Module
namespace TruthMines.Estimation

variable {V : Type*} [Fintype V]

def mult (g : Smooth V) : Op V := LinearMap.mulLeft ℝ g

@[simp] theorem mult_apply (g h : Smooth V) : mult g h = g * h := rfl

theorem mult_injective : Function.Injective (mult (V := V)) := by
  intro g h he
  simpa using LinearMap.congr_fun he 1

@[simp] theorem mult_zero : mult (0 : Smooth V) = 0 := by
  apply LinearMap.ext
  intro f
  simp

theorem mult_scal (c : ℝ) (g : Smooth V) : mult (c • g) = c • mult g := by
  apply LinearMap.ext
  intro f
  simp

theorem mult_add (g h : Smooth V) : mult (g + h) = mult g + mult h := by
  apply LinearMap.ext
  intro f
  simp [add_mul]

theorem mult_sub (g h : Smooth V) : mult (g - h) = mult g - mult h := by
  apply LinearMap.ext
  intro f
  simp [sub_mul]

theorem mult_const (c : ℝ) : mult (c • (1 : Smooth V)) = c • 1 := by
  rw [mult_scal]
  congr 1
  apply LinearMap.ext
  intro f
  simp

theorem central (r : ℝ) (A : Op V) : ⁅r • (1 : Op V), A⁆ = 0 := by
  rw [Ring.lie_def, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, sub_self]

theorem mult_commute (g h : Smooth V) : ⁅mult g, mult h⁆ = 0 := by
  rw [Ring.lie_def, sub_eq_zero]
  apply LinearMap.ext
  intro f
  simp [mul_left_comm]

theorem mult_of_commuting (A : Op V) (h : ∀ g : Smooth V, ⁅A, mult g⁆ = 0) : A = mult (A 1) := by
  apply LinearMap.ext
  intro f
  have hh := LinearMap.congr_fun (h f) 1
  simp [Ring.lie_def] at hh
  simpa [mul_comm] using sub_eq_zero.mp hh

theorem diff_mult (u : Space V) (g : Smooth V) : ⁅D u, mult g⁆ = mult (D u g) := by
  apply LinearMap.ext
  intro f
  simp [Ring.lie_def, D_mul]

variable [DecidableEq V]

def unitVec (i : V) : Space V := EuclideanSpace.single i 1

theorem expand (v : Space V) : ∑ i, v i • unitVec i = v := by
  apply PiLp.ext
  intro j
  change EuclideanSpace.proj j (∑ i, v i • unitVec i) = v j
  simp only [map_sum, map_smul]
  change ∑ i, v i * (unitVec i j) = v j
  simp [unitVec, EuclideanSpace.single, PiLp.single_apply]

theorem expand_D (v : Space V) (f : Smooth V) (x : Space V) :
    (D v f).val x = ∑ i, v i * (D (unitVec i) f).val x := by
  simp only [eval_D]
  conv_lhs => rw [← expand v, map_sum]
  simp [map_smul]

def gamma (f g : Smooth V) := ∑ i, D (unitVec i) f * D (unitVec i) g

theorem gamma_linear (v : Space V) (g : Smooth V) : gamma (linear v) g = D v g := by
  apply func_ext
  intro x
  rw [gamma, eval_sum, expand_D]
  apply sum_congr rfl
  intro i _
  simp [D_linear, unitVec, EuclideanSpace.inner_single_right]

theorem gamma_nonneg (f : Smooth V) (x : Space V) : 0 ≤ (gamma f f).val x := by
  rw [gamma, eval_sum]
  exact sum_nonneg fun _ _ => mul_self_nonneg _

end TruthMines.Estimation
