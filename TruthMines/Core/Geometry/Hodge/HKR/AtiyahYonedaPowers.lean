module

public import TruthMines.Core.Geometry.Hodge.HKR.AtiyahTensorExtensions
public import TruthMines.Core.Geometry.Hodge.HKR.AtiyahJetBar

/-! # The native right-tensored Yoneda powers of the first diagonal jets

Construction is independent of the HKR comparison. Exterior projection
and factorial normalization are applied only after taking the actual
iterated extension with its entire ordered tensor of coefficients.
-/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Abelian
open scoped TensorProduct
namespace TruthMines.Core.Geometry.Hodge.Hochschild.Atiyah
open DiagonalDegreeOne
universe u
variable {k : Type u} [CommRing k] (A : CommAlgCat.{u} k)

/-- Atiyah's class with a whole coefficient module, not a scalar contraction. -/
def coefficientClass (M : ModuleCat.{u} A) :
    Ext (symmCoefficient k A M) (symmCoefficient k A (ModuleCat.of A (Ω[A⁄k] ⊗[A] M))) 1 :=
  (coefficientSequence_shortExact A M).extClass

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

/-- Atiyah's tensor power as a native Ext class: degree zero is the unit,
and every successor is an actual Yoneda composition with a jet sequence. -/
def uncontractedPower : (n : ℕ) →
    relativeCohomology k A (ModuleCat.of A (cotangentTensor A n)) n
  | 0 =>
    let e : cotangentTensor A 0 ≃ₗ[A] A :=
      PiTensorProduct.isEmptyEquiv (R := A) (s := fun _ : Fin 0 => Ω[A⁄k]) (Fin 0)
    Ext.mk₀ ((ModuleCat.restrictScalars (multiplication k A)).map (ModuleCat.ofHom e.symm.toLinearMap))
  | n+1 =>
    let M := ModuleCat.of A (cotangentTensor A n)
    let g := (ModuleCat.restrictScalars (multiplication k A)).map
      (ModuleCat.ofHom (prependTensor A n).toLinearMap)
    ((uncontractedPower n).comp (coefficientClass A M) rfl).comp (Ext.mk₀ g) (Nat.add_zero _)

/-- The standard exterior projection, distinct from any contraction by
vectors or scalar covectors. -/
def unnormalizedExteriorPower (n : ℕ) :
    relativeCohomology k A (ModuleCat.of A (⋀[A]^n Ω[A⁄k])) n :=
  (uncontractedPower A n).comp
    (Ext.mk₀ ((ModuleCat.restrictScalars (multiplication k A)).map (ModuleCat.ofHom (tensorToExterior A n))))
    (Nat.add_zero _)

variable {K : Type u} [Field K] [CharZero K] (B : CommAlgCat.{u} K)

/-- The degree-by-degree geometric exponential. Division by the nonzero
factorial is performed on the genuine coefficient module, not stipulated
as an HKR inverse image. -/
def normalizedAtiyahPower (n : ℕ) :
    relativeCohomology K B (ModuleCat.of B (⋀[B]^n Ω[B⁄K])) n :=
  (unnormalizedExteriorPower B n).comp
    (Ext.mk₀ ((ModuleCat.restrictScalars (multiplication K B)).map (SignedBar.inverseFactorialForms B n)))
    (Nat.add_zero _)

end TruthMines.Core.Geometry.Hodge.Hochschild.Atiyah
