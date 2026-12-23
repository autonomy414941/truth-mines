module

public import TruthMines.OddRamifiedKugaSatake.Realization
public import TruthMines.OddRamifiedKugaSatake.TraceSpace

/-!
# Real isometries between the original and changed polarizations

We construct both square-root isometries on the actual real scalar
extensions of the rational trace spaces. They agree pointwise on the
eigenspace containing the oriented K3 period plane.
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

/-- The action of the generator after extending scalars to ℝ. -/
abbrev action (V : Type*) [AddCommGroup V] [Module ℚ V] [Module (E ℚ) V]
    [IsScalarTower ℚ (E ℚ) V] := (act V).baseChange ℝ

@[simp] theorem action_inc (v : V) : action V (inc v) = inc (act V v) :=
  LinearMap.baseChange_tmul _ _ _

@[simp] theorem action_twice (v : Space V) : action V (action V v) = (2 : ℝ) • v := by
  induction v using TensorProduct.inductionOn with
  | tmul a v =>
    rw [action, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, act_twice,
      two_smul ℚ, TensorProduct.tmul_add, two_smul ℝ]
  | add v w hv hw => rw [map_add, map_add, hv, hw, smul_add]

variable {P H N P' H' N' : ℚ}

/-- Real endomorphism a + bA of the underlying space. -/
def scale (V : Type*) [AddCommGroup V] [Module ℚ V] [Module (E ℚ) V]
    [IsScalarTower ℚ (E ℚ) V] (w : Weights P H N) : Module.End ℝ (Space V) :=
  w.a • LinearMap.id + w.b • action V

theorem scale_apply (w : Weights P H N) (x : Space V) :
    scale V w x = w.a • x + w.b • action V x := rfl

theorem scale_inc (w : Weights P H N) (x : V) :
    scale V w (inc x) = w.a • inc x + w.b • inc (act V x) := by
  rw [scale_apply, action_inc]

theorem scale_comp (w : Weights P H N) (u : Weights P' H' N') (x : Space V) :
    scale V w (scale V u x) =
      (w.a * u.a + 2 * w.b * u.b) • x + (w.b * u.a + w.a * u.b) • action V x := by
  rw [scale_apply, scale_apply, map_add, map_smul, map_smul, action_twice]
  module

theorem scale_conjugate (w : Weights P H N) {x : Space V} (hx : action V x = s • x) :
    scale V w.conjugate x = scale V w x := by
  rw [scale_apply, scale_apply, hx]
  simp only [Weights.conjugate, smul_smul, ← add_smul]
  congr 1
  linear_combination w.a / 2 * s_sq

omit [Module (E ℚ) V] [IsScalarTower ℚ (E ℚ) V] in
theorem polar_inc (q : QuadraticForm ℚ V) (x y : V) :
    QuadraticMap.polar (realForm q) (inc x) (inc y) = ((QuadraticMap.polar q x y : ℚ) : ℝ) := by
  rw [QuadraticMap.polar, ← map_add, realForm_inc, realForm_inc, realForm_inc,
    QuadraticMap.polar, Rat.cast_sub, Rat.cast_sub]

theorem scale_form (Q : QuadraticForm (E ℚ) V) (w : Weights.Forward N) :
    (realForm (changed Q)).comp (scale V w) = realForm (original Q) := by
  apply baseChange_ext
  intro x
  change realForm (changed Q) (scale V w (inc x)) = realForm (original Q) (inc x)
  rw [scale_inc, QuadraticMap.map_add (realForm (changed Q)), QuadraticMap.map_smul, QuadraticMap.map_smul,
    QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right, polar_inc,
    realForm_inc, realForm_inc, realForm_inc, changed_act, changed_cross]
  simp only [smul_eq_mul]
  push_cast
  linear_combination (changed Q x : ℝ) * w.sum +
    4 * ((original Q x : ℝ) - (changed Q x : ℝ)) * w.cross

/-- Real isometry used to compare the two Clifford actions. -/
def normalize (Q : QuadraticForm (E ℚ) V) (w : Weights.Forward N) :
    (realForm (original Q)).IsometryEquiv (realForm (changed Q)) where
  __ := scale V w
  invFun := scale V w.inverse
  left_inv x := by
    change scale V w.inverse (scale V w x) = x
    rw [scale_comp, show w.inverse.a * w.a + 2 * w.inverse.b * w.b = 1 by
      linear_combination w.inverse_const,
      show w.inverse.b * w.a + w.inverse.a * w.b = 0 by linear_combination w.inverse_linear]
    simp
  right_inv x := by
    change scale V w (scale V w.inverse x) = x
    rw [scale_comp, w.inverse_const, w.inverse_linear, one_smul, zero_smul, add_zero]
  map_app' x := DFunLike.congr_fun (scale_form Q w) x

theorem normalize_apply (Q : QuadraticForm (E ℚ) V) (w : Weights.Forward N) (x : Space V) :
    normalize Q w x = scale V w x := rfl

theorem normalize_symm_apply (Q : QuadraticForm (E ℚ) V) (w : Weights.Forward N) (x : Space V) :
    (normalize Q w).symm x = scale V w.inverse x := rfl

end KS

end TruthMines.OddRamifiedKugaSatake
