module

public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.Multiplier

/-!
# The two directions of Clifford multiplication

After identifying both parities with the target even algebra, the
polarization change acts on the input or output parity according to the
direction of multiplication. The two resulting operators contract to
the source quadratic form.
-/

@[expose] public section

namespace TruthMines.MixedRamification

noncomputable section

namespace KS

open CliffordAlgebra

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {q r : QuadraticForm K V} {D C : Module.End K V} {d : K}

namespace Change

variable (h : Change q r D C d) (w : V)

/-- Send the even module to the odd module identified by right multiplication by w. -/
def forward : V →ₗ[K] Module.End K (H r) where
  toFun x := (κ r w x).comp h.tgt.plus + (κ r w (C x)).comp h.tgt.minus
  map_add' x y := by
    simp only [map_add, LinearMap.add_comp]
    exact add_add_add_comm _ _ _ _
  map_smul' t x := by
    simp only [map_smul, RingHom.id_apply, LinearMap.smul_comp, smul_add]

/-- Send this copy of the odd module back to the even one. -/
def back : V →ₗ[K] Module.End K (H r) where
  toFun x := (r w)⁻¹ • (h.tgt.plus.comp (κ r w (C x)) + h.tgt.minus.comp (κ r w x))
  map_add' x y := by
    simp only [map_add, LinearMap.comp_add]
    rw [add_add_add_comm, smul_add]
  map_smul' t x := by
    simp only [map_smul, RingHom.id_apply, LinearMap.comp_smul]
    rw [← smul_add, smul_comm]

theorem forward_apply (x : V) (u : H r) :
    h.forward w x u = κ r w x (h.tgt.plus u) + κ r w (C x) (h.tgt.minus u) := rfl

theorem back_apply (x : V) (u : H r) :
    h.back w x u = (r w)⁻¹ • (h.tgt.plus (κ r w (C x) u) + h.tgt.minus (κ r w x u)) := rfl

variable {w : V} (hw : r w ≠ 0)

include hw

theorem blocks (x y : V) (u : H r) :
    h.back w x (h.forward w y u) =
      (h.tgt.plus (pair r (C x) y * h.tgt.plus u) +
       h.tgt.plus (pair r (C x) (C y) * h.tgt.minus u)) +
      (h.tgt.minus (pair r x y * h.tgt.plus u) +
       h.tgt.minus (pair r x (C y) * h.tgt.minus u)) := by
  simp only [back_apply, forward_apply, map_add, κ_twice, map_smul, smul_add, inv_smul_smul₀ hw]
  exact add_add_add_comm _ _ _ _

theorem back_forward [CharZero K] (x : V) (u : H r) :
    h.back w x (h.forward w x u) = q x • u := by
  have h₁ : h.tgt.plus (pair r (C x) x * h.tgt.plus u) = q x • h.tgt.plus u := by
    rw [RM.plus_apply, map_mul, h.swap, RM.θ_plus, ← add_mul, h.sum_pair,
      smul_mul_assoc, smul_mul_assoc, one_mul, inv_smul_smul₀ two_ne_zero]
  have h₂ : h.tgt.minus (pair r x (C x) * h.tgt.minus u) = q x • h.tgt.minus u := by
    rw [RM.minus_apply, map_mul, h.swap', RM.θ_minus, mul_neg, sub_neg_eq_add,
      add_comm, ← add_mul, h.sum_pair, smul_mul_assoc, smul_mul_assoc, one_mul,
      inv_smul_smul₀ two_ne_zero]
  rw [h.blocks hw, h₁, h₂, pair_self, pair_self, Algebra.algebraMap_eq_smul_one,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, smul_mul_assoc, one_mul, one_mul,
    map_smul, map_smul, RM.plus_minus, RM.minus_plus, smul_zero, smul_zero, add_zero,
    zero_add, ← smul_add, h.tgt.split]

end Change

end KS

end

end TruthMines.MixedRamification
