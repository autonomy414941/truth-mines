module

public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.Directions

/-!
# The opposite contraction identity

In the other order the two terms involving θ cancel by the diagonal
shift identity in the quadratic subfield.
-/

@[expose] public section

namespace TruthMines.MixedRamification

noncomputable section

namespace KS

open CliffordAlgebra

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {q r : QuadraticForm K V} {D C : Module.End K V} {d : K}

namespace Change

variable (h : Change q r D C d) {w : V} (hw : r w ≠ 0)

theorem κ_θ (x y : V) (u : H r) :
    κ r w x (h.tgt.θ (κ r w y u)) =
      d⁻¹ • (pair r x (D y) * h.tgt.θ u * pair r (D w) w) := by
  rw [RM.θ_κ, map_smul, κ_comp]

theorem κ_θ_symm (x : V) (u : H r) :
    κ r w x (h.tgt.θ (κ r w (C x) u)) = κ r w (C x) (h.tgt.θ (κ r w x u)) := by
  rw [h.κ_θ, h.κ_θ, h.shift_diag]

theorem forward_back_apply [CharZero K] (x y : V) (u : H r) :
    h.forward w x (h.back w y u) =
      (r w)⁻¹ • (κ r w x (h.tgt.plus (κ r w (C y) u)) +
        κ r w (C x) (h.tgt.minus (κ r w y u))) := by
  simp only [back_apply, map_smul, forward_apply, map_add, RM.plus_plus, RM.minus_minus,
    RM.plus_minus, RM.minus_plus, map_zero, add_zero, zero_add]

include hw

theorem forward_back [CharZero K] (x : V) (u : H r) :
    h.forward w x (h.back w x u) = q x • u := by
  rw [h.forward_back_apply, RM.plus_apply, RM.minus_apply, map_smul, map_smul,
    map_add, map_sub, h.κ_θ_symm, κ_twice, κ_twice, ← smul_add, add_add_sub_cancel,
    ← smul_add, add_comm, ← add_mul, h.sum_pair, smul_mul_assoc, smul_mul_assoc, one_mul,
    smul_comm (r w) (2 : K), inv_smul_smul₀ two_ne_zero, inv_smul_smul₀ hw]

end Change

end KS

end

end TruthMines.MixedRamification
