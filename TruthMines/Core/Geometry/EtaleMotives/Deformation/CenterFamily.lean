/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.EtaleMotives.Deformation.ConeCartesian

/-! # The canonical centre times the affine line inside the deformation -/

open LaurentPolynomial AddMonoidAlgebra
open scoped LaurentPolynomial Polynomial
@[expose] public noncomputable section
namespace TruthMines.Core.Geometry.EtaleMotives.NormalDeformation
universe u
variable {R S : Type u} [CommRing R] [CommRing S]

/-- The ordinary polynomial coordinate is the inverse Laurent variable. -/
def polynomialTime (I : Ideal R) : Polynomial R →+* extendedRees I :=
  (((invert (R := R)).toRingEquiv.toRingHom).comp Polynomial.toLaurent).codRestrict
    (extendedRees I).toSubring fun p n ↦ by
      change (invert (Polynomial.toLaurent p)).coeff n ∈ _
      rw [invert_apply]
      by_cases h : n ≤ 0
      · simp [Int.toNat_eq_zero.mpr h]
      · rw [toLaurent_coeff_neg _ _ (by omega)]; exact Ideal.zero_mem _

@[simp] theorem polynomialTime_X (I : Ideal R) : polynomialTime I Polynomial.X = parameter I := by
  apply Subtype.ext
  change invert (Polynomial.toLaurent Polynomial.X) = _
  simp [parameter]

@[simp] theorem polynomialTime_C (I : Ideal R) (r : R) :
    polynomialTime I (Polynomial.C r) = algebraMap R (extendedRees I) r := by
  apply Subtype.ext
  change invert (Polynomial.toLaurent (Polynomial.C r)) = LaurentPolynomial.C r
  simp

/-- The deformation of the zero ideal has no positive Laurent powers and hence is the
ordinary polynomial algebra, with the specified orientation of the coordinate. -/
def zeroIdealEquiv (R : Type u) [CommRing R] : Polynomial R ≃+* extendedRees (⊥ : Ideal R) :=
  RingEquiv.ofBijective (polynomialTime ⊥) ⟨fun p q h ↦ Polynomial.toLaurent_injective <|
    (invert (R := R)).injective (congrArg Subtype.val h),fun z ↦ by
      refine ⟨trunc (invert z.val),Subtype.ext ?_⟩
      change invert (Polynomial.toLaurent (trunc (invert z.val))) = z.val
      apply (invert (R := R)).injective
      rw [involutive_invert]
      apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro i
      change (Polynomial.toLaurent (trunc (invert z.val))).coeff i = _
      by_cases hi : i < 0
      · rw [toLaurent_coeff_neg _ _ hi]
        change 0 = (invert z.val).coeff i
        rw [invert_apply]
        have hz := z.property (-i)
        have hn : (-i).toNat ≠ 0 := by omega
        have hp : (⊥ : Ideal R) ^ (-i).toNat = ⊥ := zero_pow hn
        change z.val.coeff (-i) ∈ (⊥ : Ideal R)^(-i).toNat at hz
        rw [hp] at hz
        exact (Ideal.mem_bot.mp hz).symm
      · lift i to ℕ using le_of_not_gt hi
        rw [toLaurent_coeff_nat,trunc_coeff]⟩

theorem quotient_map_le (I : Ideal R) : I.map (Ideal.Quotient.mk I) ≤ ⊥ := by
  rw [Ideal.map_le_iff_le_comap]
  intro a ha
  exact Ideal.Quotient.eq_zero_iff_mem.mpr ha

def centerPolynomial (I : Ideal R) : extendedRees I →+* Polynomial (R ⧸ I) :=
  (zeroIdealEquiv (R ⧸ I)).symm.toRingHom.comp
    (map (Ideal.Quotient.mk I) I ⊥ (quotient_map_le I))

@[simp] theorem centerPolynomial_parameter (I : Ideal R) :
    centerPolynomial I (parameter I) = Polynomial.X := by
  apply (zeroIdealEquiv (R ⧸ I)).injective
  change (zeroIdealEquiv _) ((zeroIdealEquiv _).symm _) = polynomialTime _ Polynomial.X
  rw [RingEquiv.apply_symm_apply,map_parameter,polynomialTime_X]

@[simp] theorem centerPolynomial_constant (I : Ideal R) (r : R) :
    centerPolynomial I (algebraMap R (extendedRees I) r) = Polynomial.C (Ideal.Quotient.mk I r) := by
  apply (zeroIdealEquiv (R ⧸ I)).injective
  change (zeroIdealEquiv _) ((zeroIdealEquiv _).symm _) = polynomialTime _ (Polynomial.C _)
  rw [RingEquiv.apply_symm_apply,map_constant,polynomialTime_C]

theorem centerPolynomial_polynomialTime (I : Ideal R) :
    (centerPolynomial I).comp (polynomialTime I) = Polynomial.mapRingHom (Ideal.Quotient.mk I) := by
  apply Polynomial.ringHom_ext
  · intro a; simp
  · simp

theorem centerPolynomial_surjective (I : Ideal R) : Function.Surjective (centerPolynomial I) := by
  intro q
  obtain ⟨p,h⟩ := Polynomial.map_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective q
  refine ⟨polynomialTime I p,?_⟩
  exact (DFunLike.congr_fun (centerPolynomial_polynomialTime I) p).trans h

theorem centerPolynomial_coeff (I : Ideal R) (z : extendedRees I) (n : ℕ) :
    (centerPolynomial I z).coeff n = Ideal.Quotient.mk I (z.val.coeff (-(n : ℤ))) := by
  have eq := (zeroIdealEquiv (R ⧸ I)).apply_symm_apply (map (Ideal.Quotient.mk I) I ⊥ (quotient_map_le I) z)
  have hz := congrArg (fun y : extendedRees (⊥ : Ideal (R ⧸ I)) ↦ y.val.coeff (-(n : ℤ))) eq
  change (invert (Polynomial.toLaurent (centerPolynomial I z))).coeff (-(n : ℤ)) =
    (map (Ideal.Quotient.mk I) I ⊥ (quotient_map_le I) z).val.coeff (-(n : ℤ)) at hz
  simpa only [invert_apply,neg_neg,toLaurent_coeff_nat,map_coeff] using hz

def centerMap (f : R →+* S) (I : Ideal R) (J : Ideal S) (h : I.map f ≤ J) :
    R ⧸ I →+* S ⧸ J := Ideal.quotientMap J f (Ideal.map_le_iff_le_comap.mp h)

theorem centerPolynomial_natural (f : R →+* S) (I : Ideal R) (J : Ideal S) (h : I.map f ≤ J)
    (z : extendedRees I) : centerPolynomial J (map f I J h z) =
      (centerPolynomial I z).map (centerMap f I J h) := by
  apply Polynomial.ext; intro n
  simp only [centerPolynomial_coeff,map_coeff,Polynomial.coeff_map,centerMap,Ideal.quotientMap_mk]

/-- The restriction at time zero is the genuine augmentation of the associated graded algebra. -/
theorem centerPolynomial_at_zero (I : Ideal R) (z : extendedRees I) :
    Polynomial.constantCoeff (centerPolynomial I z) = coneAugmentation I (specialize I z) := by
  let f := Polynomial.constantCoeff.comp (centerPolynomial I)
  have h : f (parameter I) = 0 := by simp [f]
  rw [show Polynomial.constantCoeff (centerPolynomial I z) =
    normalDesc I f h (specialize I z) from (normalDesc_specialize I f h z).symm]
  have eq : normalDesc I f h = coneAugmentation I := by
    apply RingHom.ext; intro y
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← specialize_positiveEmbedding,normalDesc_specialize,specialize_positiveEmbedding]
    change (centerPolynomial I (positiveEmbedding I p)).coeff 0 = Ideal.Quotient.mk I (p.val.coeff 0)
    rw [centerPolynomial_coeff]
    change Ideal.Quotient.mk I ((Polynomial.toLaurent p.val).coeff ((-(0 : ℤ)) : ℤ)) = _
    simp only [neg_zero]
    exact congrArg (Ideal.Quotient.mk I) (toLaurent_coeff_nat p.val 0)
  rw [eq]

end TruthMines.Core.Geometry.EtaleMotives.NormalDeformation
