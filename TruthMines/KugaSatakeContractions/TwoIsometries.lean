module

public import TruthMines.KugaSatakeContractions.QuadraticRoots

/-!
# The two isometries of a quadratic comparison

Both choices intertwine the complex structures for every pair of
aligned periods, with no dependence on the reference frame.
-/

@[expose] public section
noncomputable section

namespace TruthMines.KugaSatakeContractions

namespace KS

open CliffordAlgebra
open scoped TensorProduct

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

namespace Descent

variable {q r : QuadraticForm ℚ V}
  {P : Frame (realForm q)} {T : Frame (realForm r)}

variable {A : Module.End ℚ V}

namespace Quadratic

variable [FiniteDimensional ℚ V]

/-- The two signs are recorded by a real number a with a² = n. -/
def iso (D : Quadratic A) (hp : P.NegativeComplement)
    (h : Frame.Compares (realForm r) (realForm q) (A.baseChange ℝ)) {a : ℝ}
    (ha : a ^ 2 = D.n) : (realForm q).IsometryEquiv (realForm r) :=
  h.isometry hp (D.poly a) (D.poly_square ha)

variable (D : Quadratic A) (hp : P.NegativeComplement)
  (h : Frame.Compares (realForm r) (realForm q) (A.baseChange ℝ))
  {a : ℝ} (ha : a ^ 2 = D.n)

theorem iso_apply (x : Space V) :
    D.iso hp h ha x = (D.scale a)⁻¹ • (A.baseChange ℝ x + a • x) :=
  D.poly_eval a x

theorem iso_inc (v : V) :
    D.iso hp h ha (inc v) = (D.scale a)⁻¹ • (inc (A v) + a • inc v) :=
  D.iso_apply hp h ha _

theorem iso_square (x : Space V) :
    D.iso hp h ha (D.iso hp h ha x) = A.baseChange ℝ x :=
  D.poly_square ha x

theorem intertwines {P' : Frame (realForm q)} (B : P'.Aligned T)
    (ht : T.NegativeComplement) (c : even (realForm q)) :
    Spin.evenEquiv (D.iso hp h ha) (P'.J c) = T.J (Spin.evenEquiv (D.iso hp h ha) c) := by
  obtain ⟨b, hx, hy⟩ := h.common_scalar B.reverse ht
  have hv := Frame.scalar_volume B.reverse (D.iso hp h ha) ((D.scale a)⁻¹ * (b + a))
    (by rw [iso_apply, hx, ← add_smul, smul_smul])
    (by rw [iso_apply, hy, ← add_smul, smul_smul])
  rw [Frame.J_apply, map_mul, Frame.volume_push, hv, Frame.J_apply]

omit [FiniteDimensional ℚ V] in
theorem neg_sq : (-D.delta) ^ 2 = D.n := by rw [_root_.neg_sq, delta_sq]

end Quadratic

end Descent

end KS

end TruthMines.KugaSatakeContractions
