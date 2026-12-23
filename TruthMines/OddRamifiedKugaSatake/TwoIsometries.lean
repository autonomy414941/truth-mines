module

public import TruthMines.OddRamifiedKugaSatake.QuadraticRoots

/-!
# The two isometries of a quadratic comparison

The rational coefficient identities for the Clifford volumes are
simultaneous for both signs. A weighted sum of the inverse isometries
gives the identity on the vector input.
-/

@[expose] public section
noncomputable section

namespace TruthMines.OddRamifiedKugaSatake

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

def normalizer : Normalizer A (D.iso hp h ha) where
  S := (D.poly a).support
  t := (D.poly a).coeff
  expand x := by
    change polynomial (A.baseChange ℝ) (D.poly a) x = _
    rw [polynomial_apply]
    simp only [LinearMap.baseChange_pow]
  square := ⟨A, D.iso_square hp h ha⟩

theorem intertwines (B : P.Aligned T) (ht : T.NegativeComplement)
    (c : even (realForm q)) :
    Spin.evenEquiv (D.iso hp h ha) (P.J c) = T.J (Spin.evenEquiv (D.iso hp h ha) c) := by
  let N := D.normalizer hp h ha
  have hA : ScalarAt P.x P.y A := h.common_scalar B.reverse ht
  obtain ⟨b, hx, hy⟩ := N.scalar hA
  have hv := Frame.scalar_volume B.reverse _ b hx hy
  rw [Frame.J_push, Frame.J_apply, hv, Frame.J_apply]

theorem matching (B : P.Aligned T) (ht : T.NegativeComplement) :
    Matches P T (Spin.evenEquiv (D.iso hp h ha)) := by
  let N := D.normalizer hp h ha
  have hA : ScalarAt P.x P.y A := h.common_scalar B.reverse ht
  obtain ⟨b, hx, hy⟩ := N.scalar hA
  have hv := Frame.scalar_volume B.reverse _ b hx hy
  intro φ
  rw [N.match_volume P hA φ, hv]

theorem inv_scaled (x : Space V) :
    D.scale a • A.baseChange ℝ ((D.iso hp h ha).symm x) =
      A.baseChange ℝ x + a • x := by
  rw [← D.iso_square hp h ha, QuadraticMap.IsometryEquiv.apply_symm_apply,
    D.iso_apply hp h ha, smul_inv_smul₀ (D.scale_ne ha)]

omit [FiniteDimensional ℚ V] in
theorem neg_sq : (-D.delta) ^ 2 = D.n := by rw [_root_.neg_sq, delta_sq]

theorem recover_vector (x : Space V) :
    (D.scale D.delta / 2) • (D.iso hp h D.delta_sq).symm x +
      (D.scale (-D.delta) / 2) • (D.iso hp h D.neg_sq).symm x = x := by
  apply h.injective hp
  rw [map_add, map_smul, map_smul,
    show D.scale D.delta / 2 = (1 / 2 : ℝ) * D.scale D.delta by ring,
    show D.scale (-D.delta) / 2 = (1 / 2 : ℝ) * D.scale (-D.delta) by ring,
    ← smul_smul, ← smul_smul (1 / 2 : ℝ) (D.scale (-D.delta)),
    D.inv_scaled hp h D.delta_sq, D.inv_scaled hp h D.neg_sq]
  module

end Quadratic

end Descent

end KS

end TruthMines.OddRamifiedKugaSatake
