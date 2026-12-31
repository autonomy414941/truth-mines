module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.AtiyahTensorExtensions
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.AtiyahJetBar

/-! # Prepending one-forms to ordered affine cotangent tensors
-/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Abelian
open scoped TensorProduct
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah
open DiagonalDegreeOne
universe u
variable {k : Type u} [CommRing k] (A : CommAlgCat.{u} k)

/-- Identify a new leading form and the existing ordered tensor with the
one-longer power, preserving rather than reversing the tensor order. -/
def prependTensor (n : ℕ) :
    Ω[A⁄k] ⊗[A] cotangentTensor A n ≃ₗ[A] cotangentTensor A (n+1) :=
  let one : cotangentTensor A 1 ≃ₗ[A] Ω[A⁄k] :=
    PiTensorProduct.subsingletonEquiv (R := A) (s := fun _ : Fin 1 => Ω[A⁄k]) 0
  (one.symm.rTensor (cotangentTensor A n)).trans <|
    TensorPower.mulEquiv.trans (TensorPower.cast A Ω[A⁄k] (Nat.one_add n))

@[simp] theorem prependTensor_tprod {n : ℕ} (v : Ω[A⁄k]) (w : Fin n → Ω[A⁄k]) :
    prependTensor A n (v ⊗ₜ[A] PiTensorProduct.tprod A w) =
      PiTensorProduct.tprod A (Fin.cons v w) := by
  let u : Fin 1 → Ω[A⁄k] := fun _ => v
  have hm : TensorPower.mulEquiv (PiTensorProduct.tprod A u ⊗ₜ[A] PiTensorProduct.tprod A w) =
      PiTensorProduct.tprod A (Fin.append u w) := TensorPower.tprod_mul_tprod A u w
  change TensorPower.cast A Ω[A⁄k] (Nat.one_add n) (TensorPower.mulEquiv
    ((PiTensorProduct.subsingletonEquiv (R := A) (s := fun _ : Fin 1 => Ω[A⁄k]) 0).symm v
      ⊗ₜ[A] PiTensorProduct.tprod A w)) = _
  rw [PiTensorProduct.subsingletonEquiv_symm_apply', hm, TensorPower.cast_tprod]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · change Fin.append u w (Fin.cast (Nat.one_add n).symm 0) = v
    exact Fin.append_left u w (0 : Fin 1)
  · change Fin.append u w (Fin.cast (Nat.one_add n).symm j.succ) = w j
    rw [show Fin.cast (Nat.one_add n).symm j.succ = Fin.natAdd 1 j from Fin.ext (by simp; omega)]
    exact Fin.append_right u w j

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah
