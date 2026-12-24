module

public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.Blocks

/-!
# Inversion of the rational transport

Both composites commute with multiplication by each pair of vectors.
The even induction principle makes them the identity everywhere.
-/

@[expose] public section

namespace TruthMines.MixedRamification

noncomputable section

namespace KS

open CliffordAlgebra

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {q r : QuadraticForm K V} {D C : Module.End K V} {d : K}

namespace Change

variable [CharZero K] {B : Module.End K V} (h : Change q r D C d) (g : Change r q D B d)
variable {v w : V} (hv : q v ≠ 0) (hw : r w ≠ 0)

/-- Inverting the multiplier reverses every matrix block of the transport. -/
theorem transport_inverse (hbc : ∀ x, B (C x) = x) (u : H q) :
    g.transport hv (h.transport hw u) = u := by
  induction u using KS.induction with
  | scalar t => simp only [map_smul, transport_one]
  | add u v hu hv => simp only [map_add, hu, hv]
  | step x y u ih =>
    rw [h.transport_blocks]
    simp only [map_add, g.transport_plus, g.transport_minus,
      g.block_input_plus, g.block_input_minus, RM.plus_plus, RM.minus_minus,
      RM.plus_minus, RM.minus_plus, add_zero, zero_add, hbc, ih]
    rw [← map_add, ← map_add, ← mul_add, h.src.split, g.tgt.split]

/-- The canonical parity-preserving equivalence of the two weight-one spaces. -/
def weightOne (hbc : ∀ x, B (C x) = x) (hcb : ∀ x, C (B x) = x) :
    H q ≃ₗ[K] H r where
  toLinearMap := h.transport hw
  invFun := g.transport hv
  left_inv := h.transport_inverse g hv hw hbc
  right_inv := g.transport_inverse h hw hv hcb

end Change

end KS

end

end TruthMines.MixedRamification
