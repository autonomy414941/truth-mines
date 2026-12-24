module

public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.Tensor

/-!
# Quadratic real multiplication on the even Clifford module

The involution measures the parity in either of the two orthogonal
eigenspaces. Its definition works over the ground field.
-/

@[expose] public section

namespace TruthMines.MixedRamification

noncomputable section

namespace KS

open CliffordAlgebra

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {q r : QuadraticForm K V} {D C : Module.End K V} {d : K}

/-- An operator D representing a quadratic square root. The form is
multiplied by d under D, hence D is self-adjoint. -/
structure RM (q : QuadraticForm K V) (D : Module.End K V) (d : K) : Prop where
  nonzero : d ≠ 0
  square (x : V) : D (D x) = d • x
  scale (x : V) : q (D x) = d * q x

namespace RM

variable (h : RM q D d)

/-- Map xy to (Dx)(Dy)/d. -/
def θ : H q →ₐ[K] H q :=
  even.lift q {
    bilin := d⁻¹ • (pair q).compl₁₂ D D
    contract := fun x => by
      change d⁻¹ • pair q (D x) (D x) = _
      rw [pair_self, h.scale, Algebra.smul_def, ← map_mul, inv_mul_cancel_left₀ h.nonzero]
    contract_mid := fun x y z => by
      change (d⁻¹ • pair q (D x) (D y)) * (d⁻¹ • pair q (D y) (D z)) =
        q y • d⁻¹ • pair q (D x) (D z)
      rw [smul_mul_assoc, mul_smul_comm, (even.ι q).contract_mid, h.scale,
        smul_smul d⁻¹ (d * q y), inv_mul_cancel_left₀ h.nonzero, smul_comm] }

theorem θ_pair (x y : V) : h.θ (pair q x y) = d⁻¹ • pair q (D x) (D y) :=
  even.lift_ι _ _ x y

theorem θ_involutive (u : H q) : h.θ (h.θ u) = u := by
  have e : h.θ.comp h.θ = AlgHom.id K _ := by
    ext x y : 4
    change h.θ (h.θ (pair q x y)) = pair q x y
    rw [θ_pair, map_smul, θ_pair, h.square, h.square, map_smul, map_smul, LinearMap.smul_apply,
      inv_smul_smul₀ h.nonzero, inv_smul_smul₀ h.nonzero]
  exact DFunLike.congr_fun e u

theorem θ_κ (v x : V) (u : H q) :
    h.θ (κ q v x u) = d⁻¹ • κ q (D v) (D x) (h.θ u) := by
  induction u using KS.induction generalizing x with
  | scalar t =>
    rw [map_smul, map_smul, κ_one, θ_pair, map_smul, map_one, map_smul, κ_one, smul_comm]
  | add u v hu hv => rw [map_add, map_add, hu, hv, map_add, map_add, smul_add]
  | step y z u ih =>
    rw [κ_mul, map_mul, θ_pair, ih, map_mul, θ_pair, smul_mul_assoc, mul_smul_comm,
      smul_mul_assoc, map_smul, κ_mul]

end RM

end KS

end

end TruthMines.MixedRamification
