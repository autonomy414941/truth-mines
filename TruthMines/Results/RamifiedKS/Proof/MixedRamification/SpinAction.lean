module

public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.Transport

/-!
# Simultaneous spin action for every period in one real eigenspace

We use the sum of a bivector and its parity conjugate. On vectors
in a common eigenspace this sum specializes to twice their product.
The operator identity here is over the ground field.
-/

@[expose] public section

namespace TruthMines.MixedRamification

noncomputable section

namespace KS

open CliffordAlgebra

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {q r : QuadraticForm K V} {D C : Module.End K V} {d : K}

/-- Fixed part of a product of vectors, with the factor two retained. -/
def invariantPair (q : QuadraticForm K V) (D : Module.End K V) (d : K) (x y : V) : H q :=
  pair q x y + d⁻¹ • pair q (D x) (D y)

theorem RM.fixed_pair (h : RM q D d) (x y : V) :
    h.θ (invariantPair q D d x y) = invariantPair q D d x y := by
  unfold invariantPair
  rw [← h.θ_pair, map_add, h.θ_involutive, add_comm]

theorem Change.invariant_shift (h : Change q r D C d) (x y : V) :
    invariantPair r D d (C x) y = invariantPair r D d x (C y) := h.shift x y

namespace Change

variable [CharZero K] (h : Change q r D C d) {w : V} (hw : r w ≠ 0)

theorem invariant_plus (x y : V) (u : H q) :
    h.transport hw (invariantPair q D d x y * h.src.plus u) =
      invariantPair r D d (C x) y * h.tgt.plus (h.transport hw u) := by
  have e : h.transport hw (invariantPair q D d x y * h.src.plus u) =
      h.tgt.plus (invariantPair r D d (C x) y * h.tgt.plus (h.transport hw u)) +
      h.tgt.minus (invariantPair r D d x y * h.tgt.plus (h.transport hw u)) := by
    simp only [invariantPair, add_mul, smul_mul_assoc, map_add, map_smul, block_input_plus,
      ← h.commute, smul_add]
    exact add_add_add_comm _ _ _ _
  rw [e, h.tgt.plus_left (h.tgt.fixed_pair _ _), h.tgt.minus_left (h.tgt.fixed_pair _ _),
    RM.plus_plus, RM.minus_plus, mul_zero, add_zero]

theorem invariant_minus (x y : V) (u : H q) :
    h.transport hw (invariantPair q D d x y * h.src.minus u) =
      invariantPair r D d (C x) y * h.tgt.minus (h.transport hw u) := by
  have e : h.transport hw (invariantPair q D d x y * h.src.minus u) =
      h.tgt.plus (invariantPair r D d (C x) (C y) * h.tgt.minus (h.transport hw u)) +
      h.tgt.minus (invariantPair r D d x (C y) * h.tgt.minus (h.transport hw u)) := by
    simp only [invariantPair, add_mul, smul_mul_assoc, map_add, map_smul, block_input_minus,
      ← h.commute, smul_add]
    exact add_add_add_comm _ _ _ _
  rw [e, h.tgt.plus_left (h.tgt.fixed_pair _ _), h.tgt.minus_left (h.tgt.fixed_pair _ _),
    RM.minus_minus, RM.plus_minus, mul_zero, zero_add, h.invariant_shift]

theorem invariant_transport (x y : V) (u : H q) :
    h.transport hw (invariantPair q D d x y * u) =
      invariantPair r D d (C x) y * h.transport hw u := by
  conv_lhs => rw [← h.src.split u]
  rw [mul_add, map_add, invariant_plus, invariant_minus, ← mul_add, h.tgt.split]

end Change

end KS

end

end TruthMines.MixedRamification
