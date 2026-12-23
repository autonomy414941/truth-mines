module

public import TruthMines.OddRamifiedKugaSatake.SimplePeriod
public import TruthMines.OddRamifiedKugaSatake.BaseChange

/-!
# Rational Hodge endomorphisms in the oriented-plane description

On the real period plane the map is complex linear. On its orthogonal
complement, of type (1,1), the map must preserve that complement.
Each element of the real multiplication field satisfies both conditions.
-/

@[expose] public section
noncomputable section

namespace TruthMines.OddRamifiedKugaSatake

namespace KS

open RM
open CliffordAlgebra
open scoped TensorProduct

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [Module (E ℚ) V]
  [IsScalarTower ℚ (E ℚ) V]

variable {Q : QuadraticForm (E ℚ) V}

/-- Preserving the Hodge splitting of a K3-type weight-two structure
in terms of its orthonormal real frame. -/
def IsHodge (D : Period Q) (L : Module.End ℚ V) : Prop :=
  (∃ a b : ℝ, L.baseChange ℝ D.x = a • D.x + b • D.y ∧
    L.baseChange ℝ D.y = (-b) • D.x + a • D.y) ∧
  ∀ z, QuadraticMap.polar (realForm (original Q)) D.x z = 0 →
    QuadraticMap.polar (realForm (original Q)) D.y z = 0 →
    QuadraticMap.polar (realForm (original Q)) D.x (L.baseChange ℝ z) = 0 ∧
    QuadraticMap.polar (realForm (original Q)) D.y (L.baseChange ℝ z) = 0

/-- Scalar multiplication as a rational linear map. -/
def fieldMap (V : Type*) [AddCommGroup V] [Module ℚ V] [Module (E ℚ) V]
    [IsScalarTower ℚ (E ℚ) V] (a : E ℚ) : Module.End ℚ V :=
  Algebra.lsmul ℚ ℚ V a

theorem fieldMap_apply (a : E ℚ) (x : V) :
    fieldMap V a x = a.re • x + a.im • act V x := by
  change a • x = _
  conv_lhs => rw [← QuadraticAlgebra.re_smul_add_im_smul a]
  rw [add_smul, smul_assoc, smul_assoc, one_smul]
  rfl

theorem fieldMap_real (a : E ℚ) (x : Space V) :
    (fieldMap V a).baseChange ℝ x = (a.re : ℝ) • x + (a.im : ℝ) • action V x := by
  induction x using TensorProduct.inductionOn with
  | tmul c v =>
    rw [← smul_inc, map_smul, map_smul, action_inc,
      show (fieldMap V a).baseChange ℝ (inc v) = inc (fieldMap V a v) from
        LinearMap.baseChange_tmul _ _ _, fieldMap_apply, map_add, map_smul, map_smul,
        ← Rat.cast_smul_eq_qsmul ℝ a.re, ← Rat.cast_smul_eq_qsmul ℝ a.im]
    module
  | add x y hx hy =>
    rw [map_add, hx, hy, map_add]
    module

theorem fieldMap_eigen (a : E ℚ) {x : Space V} (h : action V x = s • x) :
    (fieldMap V a).baseChange ℝ x = sigma a • x := by
  rw [fieldMap_real, h, sigma_apply]
  module

theorem action_self_adjoint (Q : QuadraticForm (E ℚ) V) (x y : Space V) :
    QuadraticMap.polar (realForm (original Q)) (action V x) y =
      QuadraticMap.polar (realForm (original Q)) x (action V y) := by
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' =>
    rw [map_add, QuadraticMap.polar_add_left, QuadraticMap.polar_add_left, hx, hx']
  | tmul a v =>
    rw [← smul_inc, map_smul, QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_left]
    congr 1
    induction y using TensorProduct.inductionOn with
    | add y y' hy hy' =>
      rw [map_add, QuadraticMap.polar_add_right, QuadraticMap.polar_add_right, hy, hy']
    | tmul b w =>
      rw [← smul_inc, map_smul, QuadraticMap.polar_smul_right, QuadraticMap.polar_smul_right,
        action_inc, action_inc, polar_inc, polar_inc, polar_original, polar_original,
        act_apply, act_apply, QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right]

theorem fieldMap_hodge (D : Period Q) (a : E ℚ) : IsHodge D (fieldMap V a) := by
  refine ⟨⟨sigma a, 0, ?_, ?_⟩, ?_⟩
  · rw [fieldMap_eigen a D.fixedX, zero_smul, add_zero]
  · rw [fieldMap_eigen a D.fixedY, neg_zero, zero_smul, zero_add]
  intro z hz hw
  rw [fieldMap_real]
  constructor
  · rw [QuadraticMap.polar_add_right, QuadraticMap.polar_smul_right,
      QuadraticMap.polar_smul_right, ← action_self_adjoint, D.fixedX,
      QuadraticMap.polar_smul_left, hz, smul_zero, smul_zero, smul_zero, zero_add]
  · rw [QuadraticMap.polar_add_right, QuadraticMap.polar_smul_right,
      QuadraticMap.polar_smul_right, ← action_self_adjoint, D.fixedY,
      QuadraticMap.polar_smul_left, hw, smul_zero, smul_zero, smul_zero, zero_add]

end KS

end TruthMines.OddRamifiedKugaSatake
