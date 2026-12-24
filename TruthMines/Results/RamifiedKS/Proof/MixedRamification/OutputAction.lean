module

public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.SpinAction

/-!
# Spin equivariance on the output of the tensor

The additional terms in the opposite parity cancel between a bivector
and its conjugate. This gives the same ground-field intertwining
relation on both weight-one spaces.
-/

@[expose] public section

namespace TruthMines.MixedRamification

noncomputable section

namespace KS

open CliffordAlgebra

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {q r : QuadraticForm K V} {D C : Module.End K V} {d : K}

namespace Change

variable [CharZero K] (h : Change q r D C d) {v w : V} (hv : q v ≠ 0) (hw : r w ≠ 0)

/-- The correction term from the second parity. -/
def skew (r : QuadraticForm K V) (D C : Module.End K V) (x y : V) :=
  pair r x (D (C y)) - pair r (C x) (D y)

include h in
omit [CharZero K] in
theorem skew_zero (x y : V) : skew r D C x y + d⁻¹ • skew r D C (D x) (D y) = 0 := by
  unfold skew
  rw [← h.commute, ← h.commute, h.tgt.square, h.tgt.square]
  simp only [map_smul, smul_sub, inv_smul_smul₀ h.tgt.nonzero]
  exact h.shift_skew x y

omit [CharZero K] in
private theorem rearrange (a b c e : H r) : a + b + (c - e) = a + c + (b - e) := by
  abel

include hw

theorem opposite_blocks (x y : V) (u : H r) :
    h.forward w x (h.back w y u) = (2 : K)⁻¹ •
      ((pair r x (C y) + pair r (C x) y) * u +
        (r w)⁻¹ • d⁻¹ • (skew r D C x y * h.tgt.θ u * pair r (D w) w)) := by
  rw [h.forward_back_apply, RM.plus_apply, RM.minus_apply, map_smul, map_smul,
    map_add, map_sub, h.κ_θ, h.κ_θ, κ_twice, κ_twice, ← smul_add, smul_comm,
    rearrange, ← smul_add, smul_add (r w)⁻¹, inv_smul_smul₀ hw,
    ← add_mul, ← smul_sub, ← sub_mul, ← sub_mul, skew]

theorem opposite_invariant (x y : V) (u : H r) :
    h.forward w x (h.back w y u) + d⁻¹ • h.forward w (D x) (h.back w (D y) u) =
      invariantPair r D d (C x) y * u := by
  rw [h.opposite_blocks hw, h.opposite_blocks hw, smul_comm d⁻¹ (2 : K)⁻¹,
    ← smul_add, smul_add d⁻¹, add_add_add_comm,
    smul_comm d⁻¹ (r w)⁻¹, ← smul_add, ← smul_add, ← smul_mul_assoc,
    ← smul_mul_assoc, ← add_mul, ← add_mul,
    ← smul_mul_assoc d⁻¹ (skew r D C (D x) (D y)) (h.tgt.θ u), ← add_mul, h.skew_zero, zero_mul, zero_mul,
    smul_zero, smul_zero, add_zero]
  rw [smul_add, add_add_add_comm, ← h.commute, ← h.commute]
  change (2 : K)⁻¹ • ((invariantPair r D d x (C y) + invariantPair r D d (C x) y) * u) = _
  rw [h.invariant_shift, ← two_smul K, smul_mul_assoc, inv_smul_smul₀ two_ne_zero]

include hv

theorem output_pair (x y : V) (u : H q) :
    h.output hw v (pair q x y * u) = h.forward w x (h.back w y (h.output hw v u)) := by
  apply smul_right_injective _ hv
  dsimp only
  rw [← map_smul, ← κ_twice, h.output_κ hv, h.transport_κ hv, map_smul]

theorem invariant_output (x y : V) (u : H q) :
    h.output hw v (invariantPair q D d x y * u) =
      invariantPair r D d (C x) y * h.output hw v u := by
  rw [invariantPair, add_mul, smul_mul_assoc, map_add, map_smul, h.output_pair hv,
    h.output_pair hv, h.opposite_invariant hw]

end Change

end KS

end

end TruthMines.MixedRamification
