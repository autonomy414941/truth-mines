module

public import TruthMines.OddRamifiedKugaSatake.CliffordRotation
public import TruthMines.OddRamifiedKugaSatake.SimpleMaps
public import TruthMines.OddRamifiedKugaSatake.Adjoint

/-!
# Rational tests for maps of weight two

The rational coefficients of the infinitesimal rotations are skew
for the rational polar forms. Intertwining them simultaneously
recovers both parts of the usual Hodge condition.
-/

@[expose] public section
noncomputable section

namespace TruthMines.OddRamifiedKugaSatake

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

end TruthMines.OddRamifiedKugaSatake
