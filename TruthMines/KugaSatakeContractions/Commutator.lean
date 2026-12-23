module

public import TruthMines.KugaSatakeContractions.Simplicity
public import TruthMines.KugaSatakeContractions.Comparison
public import TruthMines.KugaSatakeContractions.EvenCoefficients
public import Mathlib.Tactic.Abel

/-!
# The weight-two action on the prescribed tensor

The commutator with the weight-one complex structure gives the infinitesimal
rotation of the vector input. The rational coefficients of these rotations
detect the weight-two Hodge condition.
-/

@[expose] public section
noncomputable section

namespace TruthMines.KugaSatakeContractions

namespace KS

open CliffordAlgebra

section Real

variable {U : Type*} [AddCommGroup U] [Module ℝ U]
  {q r : QuadraticForm ℝ U}

namespace Frame

theorem volume_commutator (P : Frame q) (z : U) :
    P.volume.val * ι q z - ι q z * P.volume.val = ι q (P.rotation z) := by
  change ι q P.x * ι q P.y * ι q z - ι q z * (ι q P.x * ι q P.y) = _
  rw [mul_assoc, eq_sub_of_add_eq (ι_mul_ι_add_swap (Q := q) P.y z), mul_sub,
    ← mul_assoc (ι q P.x) (ι q z), eq_sub_of_add_eq (ι_mul_ι_add_swap (Q := q) P.x z),
    sub_mul, mul_assoc (ι q z), ← Algebra.commutes, ← Algebra.smul_def, ← Algebra.smul_def,
    rotation_apply, map_sub, map_smul, map_smul]
  abel

theorem kappa_rotation (P : Frame q) (e z : U) (c : even q) :
    P.J (Spin.kappa q e z c) - Spin.kappa q e z (P.J c) = Spin.kappa q e (P.rotation z) c := by
  apply Subtype.ext
  rw [Subalgebra.coe_sub, J_apply, J_apply, Subalgebra.coe_mul, Spin.kappa_val,
    Spin.kappa_val, Spin.kappa_val, Subalgebra.coe_mul, ← volume_commutator]
  simp only [sub_mul, mul_assoc]

end Frame

end Real

open scoped TensorProduct

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

namespace Descent

variable {q r : QuadraticForm ℚ V}
  {P : Frame (realForm q)} {T : Frame (realForm r)}

/-- Rational coefficients of the weight-two rotation. -/
def axis (P : Frame (realForm q)) (φ : Coeff) : Module.End ℚ V :=
  (cut φ).comp ((P.rotation.restrictScalars ℚ).comp inc)

/-- Rational coefficients of the weight-one complex structure. -/
def leftJ (P : Frame (realForm q)) (φ : Coeff) : Module.End ℚ (even q) :=
  LinearMap.mulLeft ℚ (project q φ P.volume)

theorem project_tensor_right (φ : Coeff) (e z : V) (c : even (realForm q)) :
    project q φ (Spin.kappa (realForm q) (inc e) (inc z) c) =
      Spin.kappa q e z (project q φ c) := by
  induction c using induction_even with
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | pure a c => rw [map_smul, ← realize_kappa, project_pure, project_pure, map_smul]

theorem project_tensor_left (φ : Coeff) (e : V) (z : Space V) (c : even q) :
    project q φ (Spin.kappa (realForm q) (inc e) z (realize q c)) =
      Spin.kappa q e (cut φ z) c := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
    rw [map_add (Spin.kappa _ _), LinearMap.add_apply, map_add, map_add, map_add,
      LinearMap.add_apply, hx, hy]
  | tmul a z =>
    rw [cut_tmul, ← smul_inc, map_smul (Spin.kappa _ _), LinearMap.smul_apply,
      ← realize_kappa, project_pure, map_smul, LinearMap.smul_apply]

theorem axis_commutator (P : Frame (realForm q)) (φ : Coeff) (e x : V) :
    Spin.kappa q e (axis P φ x) = leftJ P φ * Spin.kappa q e x - Spin.kappa q e x * leftJ P φ := by
  apply LinearMap.ext
  intro c
  have he := congrArg (project q φ) (P.kappa_rotation (inc e) (inc x) (realize q c))
  rw [map_sub, ← realize_kappa, Frame.J_apply, project_right, project_tensor_right,
    Frame.J_apply, project_right, project_tensor_left] at he
  exact he.symm

end Descent

end KS

namespace KS

open CliffordAlgebra
open scoped TensorProduct

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

namespace Descent

variable {W : Type*} [AddCommGroup W] [Module ℚ W]
  {q : QuadraticForm ℚ V} {r : QuadraticForm ℚ W}
  {P : Frame (realForm q)} {T : Frame (realForm r)}

theorem cut_polar (q : QuadraticForm ℚ V) (φ : Coeff) (z : Space V) (v : V) :
    φ (QuadraticMap.polar (realForm q) z (inc v)) = QuadraticMap.polar q (cut φ z) v := by
  induction z using TensorProduct.inductionOn with
  | add z w hz hw =>
    rw [QuadraticMap.polar_add_left, map_add, map_add, QuadraticMap.polar_add_left, hz, hw]
  | tmul a x =>
    rw [cut_tmul, ← smul_inc, QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_left,
      polar_inc, smul_eq_mul, mul_comm a, ← smul_eq_mul, Rat.cast_smul_eq_qsmul ℝ,
      map_smul, smul_eq_mul, smul_eq_mul, mul_comm]

theorem axis_skew (P : Frame (realForm q)) (φ : Coeff) (x y : V) :
    QuadraticMap.polar q (axis P φ x) y = -QuadraticMap.polar q x (axis P φ y) := by
  change QuadraticMap.polar q (cut φ (P.rotation (inc x))) y =
    -QuadraticMap.polar q x (cut φ (P.rotation (inc y)))
  rw [QuadraticMap.polar_comm _ x, ← cut_polar, ← cut_polar, P.rotation_skew,
    QuadraticMap.polar_comm _ (inc x), map_neg]

theorem hodge_of_axes {f : V →ₗ[ℚ] W} (h : ∀ φ x, f (axis P φ x) = axis T φ (f x)) :
    HodgeMap P T f := by
  apply Frame.morphism_of_rotation
  intro z
  induction z using TensorProduct.inductionOn with
  | add z w hz hw => rw [map_add, map_add, map_add, map_add, hz, hw]
  | tmul a x =>
    rw [← smul_inc, map_smul, map_smul, map_smul, map_smul]
    congr 1
    apply cut_ext
    intro φ
    rw [cut_natural, show f.baseChange ℝ (inc x) = inc (f x) from LinearMap.baseChange_tmul _ _ _]
    exact h φ x

theorem hodge_of_pairing (ht : T.NegativeComplement) {f : V →ₗ[ℚ] W}
    (h : ∀ φ x y, QuadraticMap.polar r (f (axis P φ x)) y +
      QuadraticMap.polar r (f x) (axis T φ y) = 0) : HodgeMap P T f := by
  apply hodge_of_axes
  intro φ x
  apply rational_nondegenerate ht
  apply LinearMap.ext
  intro y
  rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polarBilin_apply_apply,
    axis_skew T]
  exact eq_neg_of_add_eq_zero_left (h φ x y)

end Descent

end KS

end TruthMines.KugaSatakeContractions
