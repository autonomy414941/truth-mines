module

public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.Output
public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.OutputAction

/-!
# Rational comparison of the two Kuga–Satake tensors

The input and output isomorphisms are simultaneous for every invariant
bivector. The sum describing the transported tensor contains two terms
over the ground field and uses the prescribed auxiliary vectors.
-/

@[expose] public section

namespace TruthMines.MixedRamification

noncomputable section

namespace KS

open CliffordAlgebra

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {q r : QuadraticForm K V} {D C : Module.End K V} {d : K}

/-- Equivariance with respect to all diagonal bivectors. -/
def Intertwines (q r : QuadraticForm K V) (D C : Module.End K V) (d : K)
    (f : H q →ₗ[K] H r) : Prop :=
  ∀ x y u, f (invariantPair q D d x y * u) =
    invariantPair r D d (C x) y * f u

theorem Change.comparison [CharZero K] {B : Module.End K V}
    (h : Change q r D C d) (g : Change r q D B d)
    (hbc : ∀ x, B (C x) = x) (hcb : ∀ x, C (B x) = x)
    {v w : V} (hv : q v ≠ 0) (hw : r w ≠ 0) :
    ∃ (i j : H q ≃ₗ[K] H r),
      Intertwines q r D C d i.toLinearMap ∧ Intertwines q r D C d j.toLinearMap ∧
      Intertwines q r D C d (i.toLinearMap.comp h.src.plus) ∧
      Intertwines q r D C d (i.toLinearMap.comp h.src.minus) ∧
      ∀ x u, κ q v x u =
        j.symm (κ r w x (i (h.src.plus u)) + κ r w (C x) (i (h.src.minus u))) := by
  refine ⟨h.weightOne g hv hw hbc hcb, h.outputEquiv g hv hw hbc hcb,
    h.invariant_transport hw, h.invariant_output hv hw, ?_, ?_, h.recover_tensor g hv hw hbc hcb⟩
  · intro x y u
    rw [LinearMap.comp_apply, h.src.plus_left (h.src.fixed_pair _ _), LinearMap.comp_apply]
    exact h.invariant_transport hw x y _
  · intro x y u
    rw [LinearMap.comp_apply, h.src.minus_left (h.src.fixed_pair _ _), LinearMap.comp_apply]
    exact h.invariant_transport hw x y _

end KS

end

end TruthMines.MixedRamification
