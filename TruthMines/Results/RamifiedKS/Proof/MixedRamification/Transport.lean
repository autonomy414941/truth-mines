module

public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.Inverse

/-!
# Exact two-term identity for the specified Kuga–Satake tensor

Transport for the input and the output need not coincide. The input
splits by two rational projectors. Only the second summand requires the
argument of the tensor to be multiplied by C.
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

/-- The transport for the output of the tensor, using right multiplication
by v and w to identify the odd and even modules. -/
def output (v : V) : H q →ₗ[K] H r :=
  (q v)⁻¹ • (q v)⁻¹ • ((h.forward w v).comp ((h.transport hw).comp (κ q v v)))

theorem output_apply (x : V) (u : H q) :
    h.output hw x u =
      (q x)⁻¹ • (q x)⁻¹ • h.forward w x (h.transport hw (κ q x x u)) := rfl

include hv

theorem output_κ (x : V) (u : H q) :
    h.output hw v (κ q v x u) = h.forward w x (h.transport hw u) := by
  rw [h.output_apply, κ_twice, map_smul, h.transport_pair, map_smul,
    h.forward_back hw, inv_smul_smul₀ hv, inv_smul_smul₀ hv]

theorem transport_κ (x : V) (u : H q) :
    h.transport hw (κ q v x u) = q v • h.back w x (h.output hw v u) := by
  rw [h.output_apply, map_smul, map_smul, smul_inv_smul₀ hv, ← h.transport_pair]
  have e : pair q x v * κ q v v u = q v • κ q v x u := by
    rw [← κ_mul, pair_self, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, map_smul]
  rw [e, map_smul, inv_smul_smul₀ hv]

theorem transport_tensor (x : V) (u : H q) :
    h.output hw v (κ q v x u) =
      κ r w x (h.transport hw (h.src.plus u)) +
      κ r w (C x) (h.transport hw (h.src.minus u)) := by
  rw [h.output_κ hv, h.forward_apply, h.transport_plus, h.transport_minus]

end Change

end KS

end

end TruthMines.MixedRamification
