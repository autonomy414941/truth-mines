module

public import TruthMines.OddRamifiedKugaSatake.Rotation
public import TruthMines.OddRamifiedKugaSatake.CoefficientMaps

/-!
# The Clifford commutator realizes weight-two rotation

The identity holds on the real even algebra. Extracting any rational
coefficient gives a rational commutator identity on the original
even algebra and a skew operator on the original quadratic space.
-/

@[expose] public section
noncomputable section

namespace TruthMines.OddRamifiedKugaSatake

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

end TruthMines.OddRamifiedKugaSatake
