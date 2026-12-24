module

public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.Transport

/-!
# The equivalence on outputs of the Kuga–Satake tensor

The inverse on the output of the tensor differs from the inverse on
its input. This gives a formula in the original even Clifford space.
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

/-- Reversing the transport on the odd module using the inverse polarization change. -/
def outputEquiv (hbc : ∀ x, B (C x) = x) (hcb : ∀ x, C (B x) = x) :
    H q ≃ₗ[K] H r where
  toLinearMap := h.output hw v
  invFun u := (q v)⁻¹ • κ q v v (g.transport hv (h.back w v u))
  left_inv u := by
    change (q v)⁻¹ • κ q v v (g.transport hv (h.back w v (h.output hw v u))) = u
    rw [h.output_apply, map_smul (h.back w v), map_smul (h.back w v), h.back_forward hw,
      inv_smul_smul₀ hv, map_smul, h.transport_inverse g hv hw hbc, map_smul, κ_square,
      inv_smul_smul₀ hv, inv_smul_smul₀ hv]
  right_inv u := by
    change h.output hw v ((q v)⁻¹ • κ q v v (g.transport hv (h.back w v u))) = u
    rw [map_smul, h.output_κ hv, g.transport_inverse h hw hv hcb, h.forward_back hw,
      inv_smul_smul₀ hv]

theorem recover_tensor (hbc : ∀ x, B (C x) = x) (hcb : ∀ x, C (B x) = x)
    (x : V) (u : H q) :
    κ q v x u = (h.outputEquiv g hv hw hbc hcb).symm
      (κ r w x (h.weightOne g hv hw hbc hcb (h.src.plus u)) +
       κ r w (C x) (h.weightOne g hv hw hbc hcb (h.src.minus u))) := by
  rw [LinearEquiv.eq_symm_apply]
  exact h.transport_tensor hv hw x u

end Change

end KS

end

end TruthMines.MixedRamification
