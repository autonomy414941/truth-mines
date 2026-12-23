module

public import TruthMines.OddRamifiedKugaSatake.Cuts

/-!
# Rational coefficients of the period tensor are balanced

Taking the coefficients of x ⊗ y over the rationals preserves a
balancing identity for every rational operator acting as a common
scalar on x and y. The scalars on the period need not be rational.
-/

@[expose] public section
noncomputable section

namespace TruthMines.OddRamifiedKugaSatake

namespace KS

open CliffordAlgebra
open scoped TensorProduct

variable {V : Type*} [AddCommGroup V] [Module ℚ V]


namespace Descent

open TensorProduct.AlgebraTensorModule

/-- The rational two-tensor cut out by one functional on the reals. -/
def part (φ : Coeff) (x y : Space V) : V ⊗[ℚ] V :=
  cut φ ((distribBaseChange ℚ ℝ V V).symm (x ⊗ₜ[ℝ] y))

theorem part_tmul (φ : Coeff) (a b : ℝ) (v w : V) :
    part φ (a ⊗ₜ[ℚ] v) (b ⊗ₜ[ℚ] w) = φ (a * b) • (v ⊗ₜ[ℚ] w) := by
  rw [part, distribBaseChange_symm_tmul, cut_tmul]

theorem part_add_left (φ : Coeff) (x y z : Space V) :
    part φ (x + y) z = part φ x z + part φ y z := by
  rw [part, TensorProduct.add_tmul, map_add, map_add]
  rfl

theorem part_add_right (φ : Coeff) (x y z : Space V) :
    part φ x (y + z) = part φ x y + part φ x z := by
  rw [part, TensorProduct.tmul_add, map_add, map_add]
  rfl

theorem part_scalar (φ : Coeff) (x y : Space V) (a : ℝ) :
    part φ (a • x) y = part φ x (a • y) := by
  rw [part, part, TensorProduct.smul_tmul]

theorem part_left (φ : Coeff) (A : Module.End ℚ V) (x y : Space V) :
    A.rTensor V (part φ x y) = part φ (A.baseChange ℝ x) y := by
  induction x using TensorProduct.inductionOn with
  | add x z hx hz => rw [part_add_left, map_add, map_add, part_add_left, hx, hz]
  | tmul a v =>
    induction y using TensorProduct.inductionOn with
    | add y z hy hz => rw [part_add_right, map_add, part_add_right, hy, hz]
    | tmul b w =>
      rw [LinearMap.baseChange_tmul, part_tmul, part_tmul, map_smul, LinearMap.rTensor_tmul]

theorem part_right (φ : Coeff) (A : Module.End ℚ V) (x y : Space V) :
    A.lTensor V (part φ x y) = part φ x (A.baseChange ℝ y) := by
  induction y using TensorProduct.inductionOn with
  | add y z hy hz => rw [part_add_right, map_add, map_add, part_add_right, hy, hz]
  | tmul b w =>
    induction x using TensorProduct.inductionOn with
    | add x z hx hz => rw [part_add_left, map_add, part_add_left, hx, hz]
    | tmul a v =>
      rw [LinearMap.baseChange_tmul, part_tmul, part_tmul, map_smul, LinearMap.lTensor_tmul]

/-- Operators with scalar action on both period vectors. -/
def ScalarAt (x y : Space V) (A : Module.End ℚ V) : Prop :=
  ∃ a : ℝ, A.baseChange ℝ x = a • x ∧ A.baseChange ℝ y = a • y

theorem ScalarAt.balance {x y : Space V} {A : Module.End ℚ V}
    (h : ScalarAt x y A) (φ : Coeff) :
    A.rTensor V (part φ x y) = A.lTensor V (part φ x y) := by
  obtain ⟨a, hx, hy⟩ := h
  rw [part_left, part_right, hx, hy, part_scalar]

theorem ScalarAt.pow {x y : Space V} {A : Module.End ℚ V}
    (h : ScalarAt x y A) (n : ℕ) : ScalarAt x y (A ^ n) := by
  obtain ⟨a, hx, hy⟩ := h
  refine ⟨a ^ n, ?_⟩
  induction n with
  | zero => rw [pow_zero, pow_zero, LinearMap.baseChange_one, one_smul, one_smul]; exact ⟨rfl, rfl⟩
  | succ n ih =>
    rw [pow_succ', LinearMap.baseChange_mul, Module.End.mul_apply, Module.End.mul_apply,
      ih.1, ih.2, map_smul, map_smul, hx, hy, smul_smul, smul_smul, pow_succ]
    exact ⟨rfl, rfl⟩

end Descent

end KS

end TruthMines.OddRamifiedKugaSatake
