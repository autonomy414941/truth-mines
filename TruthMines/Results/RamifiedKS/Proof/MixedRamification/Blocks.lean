module

public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.Representation

/-!
# Intertwining the rational parities

The parity of the input controls the multiplier on the second vector.
The parity of the output controls the multiplier on the first vector.
-/

@[expose] public section

namespace TruthMines.MixedRamification

noncomputable section

namespace KS

open CliffordAlgebra

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {q r : QuadraticForm K V} {D C : Module.End K V} {d : K}

namespace RM

variable (h : RM q D d)

theorem θ_plus_comm (u : H q) : h.θ (h.plus u) = h.plus (h.θ u) := by
  rw [θ_plus, plus_θ]

theorem θ_minus_comm (u : H q) : h.θ (h.minus u) = h.minus (h.θ u) := by
  rw [θ_minus, minus_θ]

end RM

namespace Change

variable [CharZero K] (h : Change q r D C d) {w : V} (hw : r w ≠ 0)

theorem transport_θ (u : H q) :
    h.transport hw (h.src.θ u) = h.tgt.θ (h.transport hw u) := by
  induction u using KS.induction with
  | scalar t => simp only [map_smul, map_one, transport_one]
  | add u v hu hv => simp only [map_add, hu, hv]
  | step x y u ih =>
    rw [map_mul, RM.θ_pair, smul_mul_assoc, map_smul, h.transport_blocks, ih, h.transport_blocks]
    simp only [map_add, RM.θ_plus_comm, RM.θ_minus_comm, map_mul, RM.θ_pair,
      ← h.commute, smul_mul_assoc, map_smul, smul_add]

theorem transport_plus (u : H q) :
    h.transport hw (h.src.plus u) = h.tgt.plus (h.transport hw u) := by
  rw [RM.plus_apply, map_smul, map_add, h.transport_θ, RM.plus_apply]

theorem transport_minus (u : H q) :
    h.transport hw (h.src.minus u) = h.tgt.minus (h.transport hw u) := by
  rw [RM.minus_apply, map_smul, map_sub, h.transport_θ, RM.minus_apply]

theorem block_input_plus (x y : V) (u : H q) :
    h.transport hw (pair q x y * h.src.plus u) =
      h.tgt.plus (pair r (C x) y * h.tgt.plus (h.transport hw u)) +
      h.tgt.minus (pair r x y * h.tgt.plus (h.transport hw u)) := by
  rw [h.transport_blocks, h.transport_plus]
  simp only [RM.plus_plus, RM.minus_plus, mul_zero, map_zero, add_zero]

theorem block_input_minus (x y : V) (u : H q) :
    h.transport hw (pair q x y * h.src.minus u) =
      h.tgt.plus (pair r (C x) (C y) * h.tgt.minus (h.transport hw u)) +
      h.tgt.minus (pair r x (C y) * h.tgt.minus (h.transport hw u)) := by
  rw [h.transport_blocks, h.transport_minus]
  simp only [RM.minus_minus, RM.plus_minus, mul_zero, map_zero, zero_add]

end Change

end KS

end

end TruthMines.MixedRamification
