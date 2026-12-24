module

public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.Involution

/-!
# The two rational parity projectors

The + part has even degree in both eigenspaces of D and the − part has
odd degree in both. The eigenspaces themselves need not be rational.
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

def plus : Module.End K (H q) :=
  (2 : K)⁻¹ • (LinearMap.id + h.θ.toLinearMap)

def minus : Module.End K (H q) :=
  (2 : K)⁻¹ • (LinearMap.id - h.θ.toLinearMap)

theorem plus_apply (u : H q) : h.plus u = (2 : K)⁻¹ • (u + h.θ u) := rfl

theorem minus_apply (u : H q) : h.minus u = (2 : K)⁻¹ • (u - h.θ u) := rfl

theorem split [CharZero K] (u : H q) : h.plus u + h.minus u = u := by
  rw [plus_apply, minus_apply, ← smul_add, add_add_sub_cancel, ← two_smul K,
    inv_smul_smul₀ two_ne_zero]

theorem θ_plus (u : H q) : h.θ (h.plus u) = h.plus u := by
  rw [plus_apply, map_smul, map_add, θ_involutive, add_comm]

theorem θ_minus (u : H q) : h.θ (h.minus u) = -h.minus u := by
  rw [minus_apply, map_smul, map_sub, θ_involutive, ← neg_sub, smul_neg]

theorem plus_θ (u : H q) : h.plus (h.θ u) = h.plus u := by
  rw [plus_apply, θ_involutive, add_comm, plus_apply]

theorem minus_θ (u : H q) : h.minus (h.θ u) = -h.minus u := by
  rw [minus_apply, θ_involutive, ← neg_sub, smul_neg, minus_apply]

@[simp] theorem minus_plus (u : H q) : h.minus (h.plus u) = 0 := by
  rw [minus_apply, θ_plus, sub_self, smul_zero]

@[simp] theorem plus_minus (u : H q) : h.plus (h.minus u) = 0 := by
  rw [plus_apply, θ_minus, add_neg_cancel, smul_zero]

@[simp] theorem plus_plus [CharZero K] (u : H q) : h.plus (h.plus u) = h.plus u := by
  simpa only [minus_plus, add_zero] using h.split (h.plus u)

@[simp] theorem minus_minus [CharZero K] (u : H q) : h.minus (h.minus u) = h.minus u := by
  simpa only [plus_minus, zero_add] using h.split (h.minus u)

theorem plus_left {a : H q} (ha : h.θ a = a) (u : H q) :
    h.plus (a * u) = a * h.plus u := by
  rw [plus_apply, map_mul, ha, ← mul_add, ← mul_smul_comm, plus_apply]

theorem minus_left {a : H q} (ha : h.θ a = a) (u : H q) :
    h.minus (a * u) = a * h.minus u := by
  rw [minus_apply, map_mul, ha, ← mul_sub, ← mul_smul_comm, minus_apply]

end RM

end KS

end

end TruthMines.MixedRamification
