/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.RingTheory.Polynomial.Quotient
public import Mathlib.Algebra.MvPolynomial.Equiv

/-! # Polynomial coordinates of a fibre over a principal closed subscheme -/

open MvPolynomial
@[expose] public noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
variable {A B : Type u} [CommRing A] [CommRing B] {σ : Type v} (x : A)
local notation "I" => (Ideal.span (singleton x : Set A))
variable (e : MvPolynomial σ A ≃+* B)
local notation "J" => (Ideal.span (singleton (e (MvPolynomial.C x)) : Set B))

def coordinateQuotEquiv : MvPolynomial σ (A ⧸ I) ≃+* B ⧸ J :=
  (MvPolynomial.quotientEquivQuotientMvPolynomial (σ := σ) I).toRingEquiv.trans
    (Ideal.quotientEquiv ((I).map MvPolynomial.C) J e (by
      rw [Ideal.map_map,Ideal.map_span,Set.image_singleton,RingHom.comp_apply]
      rfl))

theorem coordinateQuotEquiv_C (c : A) :
    coordinateQuotEquiv x e (MvPolynomial.C (Ideal.Quotient.mk I c)) =
      Ideal.Quotient.mk J (e (MvPolynomial.C c)) := by
  unfold coordinateQuotEquiv
  rw [RingEquiv.trans_apply]
  have h : (MvPolynomial.quotientEquivQuotientMvPolynomial (σ := σ) I).toRingEquiv
      (MvPolynomial.C (Ideal.Quotient.mk I c)) = Ideal.Quotient.mk ((I).map MvPolynomial.C) (MvPolynomial.C c) :=
    AlgEquiv.commutes _ c
  rw [h]; rfl

theorem coordinateQuotEquiv_X (i : σ) :
    coordinateQuotEquiv x e (MvPolynomial.X i) = Ideal.Quotient.mk J (e (MvPolynomial.X i)) := by
  unfold coordinateQuotEquiv
  rw [RingEquiv.trans_apply]
  suffices h : (MvPolynomial.quotientEquivQuotientMvPolynomial (σ := σ) I).toRingEquiv (MvPolynomial.X i) =
      Ideal.Quotient.mk ((I).map MvPolynomial.C) (MvPolynomial.X i) by rw [h]; rfl
  change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X i) = _
  simp only [MvPolynomial.coe_eval₂Hom,MvPolynomial.eval₂_X]

/-- A regular scalar stays regular in any genuine polynomial coordinate presentation. -/
theorem regular_coordinate_scalar (hx : IsRegular x) : IsRegular (e (MvPolynomial.C x)) := by
  apply (Commute.isRegular_iff (fun z ↦ mul_comm _ z)).mpr
  intro y z h
  obtain ⟨p,rfl⟩ := e.surjective y
  obtain ⟨q,rfl⟩ := e.surjective z
  apply congrArg e
  have h' := e.injective (by simpa only [map_mul] using h :
      e (MvPolynomial.C x * p) = e (MvPolynomial.C x * q))
  ext d
  apply hx.left
  simpa only [MvPolynomial.coeff_C_mul] using congrArg (fun f : MvPolynomial σ A ↦ f.coeff d) h'

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation