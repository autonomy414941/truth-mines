module

public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.EvenMap
public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.Congruence

/-!
# Even Clifford algebras and change of scale

Rescaling the quadratic form by a nonzero scalar leaves the even algebra
unchanged. The proof uses the two contraction identities, with no square
root of the scalar.
-/

@[expose] public section

namespace TruthMines.MixedRamification

noncomputable section

namespace Spin

open CliffordAlgebra

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  {q r : QuadraticForm K V} {a b : K}

def rescale (h : ∀ x, q x = a * r x) : even q →ₐ[K] even r :=
  even.lift q {
    bilin := a • (even.ι r).bilin
    contract := fun v => by
      change a • (even.ι r).bilin v v = _
      rw [EvenHom.contract, h, map_mul, Algebra.smul_def]
    contract_mid := fun x y z => by
      change (a • (even.ι r).bilin x y) * (a • (even.ι r).bilin y z) =
        q y • a • (even.ι r).bilin x z
      rw [smul_mul_assoc, mul_smul_comm, EvenHom.contract_mid, h, mul_smul, smul_comm a (r y)] }

theorem rescale_ι (h : ∀ x, q x = a * r x) (x y : V) :
    rescale h ((even.ι q).bilin x y) = a • (even.ι r).bilin x y :=
  even.lift_ι _ _ x y

theorem rescale_inverse (h : ∀ x, q x = a * r x) (g : ∀ x, r x = b * q x)
    (hab : a * b = 1) : (rescale g).comp (rescale h) = AlgHom.id K _ := by
  ext x y : 4
  change rescale g (rescale h ((even.ι q).bilin x y)) = (even.ι q).bilin x y
  rw [rescale_ι, map_smul, rescale_ι, smul_smul, hab, one_smul]

def rescaleEquiv (h : ∀ x, q x = a * r x) (ha : a ≠ 0) : even q ≃ₐ[K] even r :=
  let g : ∀ x, r x = a⁻¹ * q x := fun x => by rw [h, inv_mul_cancel_left₀ ha]
  AlgEquiv.ofAlgHom (rescale h) (rescale g)
    (rescale_inverse g h (inv_mul_cancel₀ ha)) (rescale_inverse h g (mul_inv_cancel₀ ha))

end Spin

open Matrix

theorem form_scale (K : Type) [Field K] {n : ℕ} (m : ℤ) (q : Sq n) (x : Fin n → K) :
    form K (m • q) x = (m : K) * form K q x := by
  have h : scalar K (m • q) = (m : K) • scalar K q := by
    ext i j
    simp only [scalar_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul]
  rw [form_apply, form_apply, h, smul_mulVec, dotProduct_smul, smul_eq_mul]

end

end TruthMines.MixedRamification
