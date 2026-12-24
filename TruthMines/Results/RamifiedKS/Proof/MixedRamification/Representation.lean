module

public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.Opposite

/-!
# Representation of the source even algebra on the target module

The contraction identities suffice to build the map, with no choice of
basis on either Clifford algebra.
-/

@[expose] public section

namespace TruthMines.MixedRamification

noncomputable section

namespace KS

open CliffordAlgebra

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {q r : QuadraticForm K V} {D C : Module.End K V} {d : K}

namespace Change

variable [CharZero K] (h : Change q r D C d) {w : V} (hw : r w ≠ 0)

/-- Representation of the even algebra of q on the weight-one space of r. -/
def representation : H q →ₐ[K] Module.End K (H r) :=
  even.lift q {
    bilin := (LinearMap.mul K (Module.End K (H r))).compl₁₂ (h.back w) (h.forward w)
    contract := fun x => by
      apply LinearMap.ext
      intro u
      rw [Algebra.algebraMap_eq_smul_one]
      exact h.back_forward hw x u
    contract_mid := fun x y z => by
      apply LinearMap.ext
      intro u
      change h.back w x (h.forward w y (h.back w y (h.forward w z u))) =
        q y • h.back w x (h.forward w z u)
      rw [h.forward_back hw, map_smul] }

theorem representation_pair (x y : V) :
    h.representation hw (pair q x y) = h.back w x * h.forward w y :=
  even.lift_ι _ _ x y

/-- The change of the weight-one space is determined by sending 1 to 1. -/
def transport : H q →ₗ[K] H r where
  toFun u := h.representation hw u 1
  map_add' x y := by rw [map_add]; rfl
  map_smul' t x := by rw [map_smul]; rfl

theorem transport_one : h.transport hw 1 = 1 := by
  change h.representation hw 1 1 = 1
  rw [map_one (h.representation hw)]
  rfl

theorem transport_pair (x y : V) (u : H q) :
    h.transport hw (pair q x y * u) = h.back w x (h.forward w y (h.transport hw u)) := by
  change h.representation hw (pair q x y * u) 1 = _
  rw [map_mul, h.representation_pair]
  rfl

theorem transport_blocks (x y : V) (u : H q) :
    h.transport hw (pair q x y * u) =
      (h.tgt.plus (pair r (C x) y * h.tgt.plus (h.transport hw u)) +
       h.tgt.plus (pair r (C x) (C y) * h.tgt.minus (h.transport hw u))) +
      (h.tgt.minus (pair r x y * h.tgt.plus (h.transport hw u)) +
       h.tgt.minus (pair r x (C y) * h.tgt.minus (h.transport hw u))) := by
  rw [h.transport_pair, h.blocks hw]

end Change

end KS

end

end TruthMines.MixedRamification
