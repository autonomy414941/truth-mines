/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.NormalCoordinateCriterion

/-! # Coordinates given by actual initial forms of ideal generators -/

@[expose] public noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {R : Type u} [CommRing R]

/-- A coordinate family consists of actual generators of the ideal; its coefficient and
variable maps are compared to the canonical centre inclusion and the actual initial forms. -/
structure NormalCoordinates (I : Ideal R) (n : ℕ) where
  generators : Fin n → I
  span_eq : Ideal.span (Set.range fun i ↦ (generators i).val) = I
  equiv : MvPolynomial (Fin n) (R ⧸ I) ≃+* normalRing I
  map_C : ∀ c, equiv (MvPolynomial.C c) = normalOverCenter I c
  map_X : ∀ i, equiv (MvPolynomial.X i) = normalLinearInitial I (generators i)

def NormalCoordinates.intrinsic {I : Ideal R} {n : ℕ} (c : NormalCoordinates I n) :
    SymmetricAlgebra (R ⧸ I) I.Cotangent ≃ₐ[R ⧸ I] normalRing I :=
  normalBundleOfCoordinates I c.generators c.span_eq c.equiv c.map_C c.map_X

theorem normalOverCenter_zero_surjective :
    Function.Surjective (normalOverCenter (⊥ : Ideal R)) := by
  intro z
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective z
  refine ⟨Ideal.Quotient.mk _ (p.val.coeff 0),?_⟩
  change Ideal.Quotient.mk _ (algebraMap R (reesAlgebra (⊥ : Ideal R)) (p.val.coeff 0)) = _
  apply congrArg (Ideal.Quotient.mk _)
  apply Subtype.ext
  change Polynomial.C (p.val.coeff 0) = p.val
  ext n
  cases n with
  | zero => simp
  | succ n =>
    have h := p.property (n+1)
    rw [Ideal.bot_pow (Nat.succ_ne_zero n)] at h
    simpa using (show p.val.coeff (n+1) = 0 from h).symm

def emptyNormalCoordinates : NormalCoordinates (⊥ : Ideal R) 0 := by
  let e := RingEquiv.ofBijective (normalOverCenter (⊥ : Ideal R))
    ⟨Function.LeftInverse.injective (coneAugmentation_normalOverCenter (⊥ : Ideal R)),normalOverCenter_zero_surjective⟩
  refine ⟨Fin.elim0,?_,(MvPolynomial.isEmptyRingEquiv _ (Fin 0)).trans e,?_,fun i ↦ i.elim0⟩
  · simp
  · intro c
    change e (MvPolynomial.isEmptyRingEquiv _ (Fin 0) (MvPolynomial.C c)) = _
    rw [← MvPolynomial.isEmptyRingEquiv_symm_apply _ (Fin 0) c,RingEquiv.apply_symm_apply]
    rfl

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation