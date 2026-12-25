/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.EtaleMotives.Deformation.NormalConeFiber
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.RingTheory.Polynomial.Quotient

/-! # Affine deformation to the normal cone

The zero fibre and the punctured open are the actual base change and open subscheme of a single flat affine morphism. -/

open LaurentPolynomial AddMonoidAlgebra
open scoped LaurentPolynomial Polynomial nonZeroDivisors
@[expose] public noncomputable section
namespace TruthMines.Core.Geometry.EtaleMotives.NormalDeformation
universe u
variable {R : Type u} [CommRing R]

def baseParameter (k : Type*) [CommRing k] [Algebra k R] (I : Ideal R) :
    Polynomial k →+* extendedRees I :=
  (((LaurentPolynomial.invert (R := R)).toRingEquiv.toRingHom.comp Polynomial.toLaurent).comp
    (Polynomial.mapRingHom (algebraMap k R))).codRestrict (extendedRees I).toSubring (by
      intro p n
      change (LaurentPolynomial.invert (Polynomial.toLaurent (p.map (algebraMap k R)))).coeff n ∈ _
      rw [LaurentPolynomial.invert_apply]
      by_cases h : n ≤ 0
      · simp [Int.toNat_eq_zero.mpr h]
      · rw [toLaurent_coeff_neg _ _ (by omega)]; exact Ideal.zero_mem _)

theorem baseParameter_X (k : Type*) [CommRing k] [Algebra k R] (I : Ideal R) :
    baseParameter k I Polynomial.X = parameter I := by
  apply Subtype.ext
  change LaurentPolynomial.invert (Polynomial.toLaurent (Polynomial.X.map (algebraMap k R))) = _
  simp [parameter]

theorem baseParameter_flat (k : Type*) [Field k] [Algebra k R] (I : Ideal R) :
    (baseParameter k I).Flat := by
  let := (baseParameter k I).toAlgebra
  change Module.Flat (Polynomial k) (extendedRees I)
  have tf : Module.IsTorsionFree (Polynomial k) (extendedRees I) := by
    apply Module.isTorsionFree_iff_smul_eq_zero.mpr
    intro q z h
    by_cases hq : q = 0
    · exact Or.inl hq
    right
    rcases subsingleton_or_nontrivial R with hs | hr
    · exact Subsingleton.elim _ _
    have hqR : (q.map (algebraMap k R)).leadingCoeff ∈ nonZeroDivisors R := by
      have hc : IsUnit q.leadingCoeff := isUnit_iff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hq)
      rw [Polynomial.leadingCoeff_map_eq_of_isUnit_leadingCoeff _ hc]
      exact (hc.map (algebraMap k R)).mem_nonZeroDivisors
    have reg : Polynomial.toLaurent (q.map (algebraMap k R)) ∈ nonZeroDivisors (LaurentPolynomial R) :=
      IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers (Polynomial.X : Polynomial R)) _
        (Polynomial.mem_nonZeroDivisors_of_leadingCoeff hqR)
    have eq := congrArg (fun a : extendedRees I ↦ LaurentPolynomial.invert a.val) h
    change LaurentPolynomial.invert
      (LaurentPolynomial.invert (Polynomial.toLaurent (q.map (algebraMap k R))) * z.val) = 0 at eq
    rw [map_mul,LaurentPolynomial.involutive_invert _] at eq
    have hz := (mem_nonZeroDivisors_iff_right.mp reg) _ ((mul_comm _ _).trans eq)
    exact Subtype.ext ((LaurentPolynomial.invert (R := R)).injective (hz.trans (map_zero _).symm))
  infer_instance

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
variable {S : Type u} [CommRing S]

/-- The honest affine deformation scheme and its flat morphism, not just
two separately assigned fibres. -/
abbrev deformationScheme (I : Ideal R) := Spec (CommRingCat.of (extendedRees I))

def toAffineLine (k : Type u) [CommRing k] [Algebra k R] (I : Ideal R) :
    deformationScheme I ⟶ Spec (CommRingCat.of (Polynomial k)) :=
  Spec.map (CommRingCat.ofHom (baseParameter k I))

instance (k : Type u) [Field k] [Algebra k R] (I : Ideal R) :
    AlgebraicGeometry.Flat (toAffineLine k I) :=
  AlgebraicGeometry.Flat.SpecMap_iff.mpr (baseParameter_flat k I)

abbrev originIdeal (k : Type u) [CommRing k] : Ideal (Polynomial k) := Ideal.span {Polynomial.X}
abbrev originPoint (k : Type u) [CommRing k] := Spec (CommRingCat.of (Polynomial k ⧸ originIdeal k))
abbrev originInclusion (k : Type u) [CommRing k] :
    originPoint k ⟶ Spec (CommRingCat.of (Polynomial k)) := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk _))

/-- The fibre of the actual flat morphism at the origin is the affine
normal cone, on the Rees representative of its graded algebra. -/
def zeroFiberIso (k : Type u) [CommRing k] [Algebra k R] (I : Ideal R) :
    pullback (toAffineLine k I) (originInclusion k) ≅
      Spec (CommRingCat.of (reesAlgebra I ⧸ I.map (algebraMap R (reesAlgebra I)))) := by
  letI := (baseParameter k I).toAlgebra
  let J := originIdeal k
  have he : J.map (algebraMap (Polynomial k) (extendedRees I)) = Ideal.span {parameter I} := by
    change Ideal.map (baseParameter k I) (Ideal.span _) = _
    rw [Ideal.map_span,Set.image_singleton,baseParameter_X]
  let H := Algebra.TensorProduct.quotIdealMapEquivTensorQuot (extendedRees I) J
  let e := (normalConeSpecialFiber I).trans ((Ideal.quotEquivOfEq he.symm).trans H.toRingEquiv)
  exact pullbackSpecIso (Polynomial k) (extendedRees I) (Polynomial k ⧸ J) ≪≫
    Scheme.Spec.mapIso e.toCommRingCatIso.op

/-- Coefficient maps preserving the ideal give actual maps of deformation
algebras, including maps preserving powers only by inclusion. -/
def map (f : R →+* S) (I : Ideal R) (J : Ideal S) (h : I.map f ≤ J) :
    extendedRees I →+* extendedRees J :=
  ((AddMonoidAlgebra.mapRingHom ℤ f).comp (extendedRees I).val.toRingHom).codRestrict
    (extendedRees J).toSubring (fun z n ↦ by
      change (AddMonoidAlgebra.mapRingHom ℤ f z.val).coeff n ∈ J ^ n.toNat
      rw [AddMonoidAlgebra.coeff_mapRingHom]
      exact Ideal.pow_right_mono h _ (Ideal.map_pow f I _ ▸ Ideal.mem_map_of_mem f (z.property n)))

@[simp] theorem map_coeff (f : R →+* S) (I : Ideal R) (J : Ideal S)
    (h : I.map f ≤ J) (z : extendedRees I) (i : ℤ) :
    (map f I J h z).val.coeff i = f (z.val.coeff i) :=
  AddMonoidAlgebra.coeff_mapRingHom f z.val i

@[simp] theorem map_constant (f : R →+* S) (I : Ideal R) (J : Ideal S)
    (h : I.map f ≤ J) (r : R) :
    map f I J h (algebraMap R (extendedRees I) r) =
      algebraMap S (extendedRees J) (f r) := by
  apply Subtype.ext
  change AddMonoidAlgebra.mapRingHom ℤ f (AddMonoidAlgebra.single 0 r) =
    AddMonoidAlgebra.single 0 (f r)
  exact AddMonoidAlgebra.mapRingHom_single _ _ _

@[simp] theorem map_parameter (f : R →+* S) (I : Ideal R) (J : Ideal S) (h : I.map f ≤ J) :
    map f I J h (parameter I) = parameter J := by
  apply Subtype.ext
  change AddMonoidAlgebra.mapRingHom ℤ f (T (-1)) = T (-1)
  simp only [T,AddMonoidAlgebra.mapRingHom_single,map_one]

/-- Over the punctured parameter line the actual scheme is the affine
Laurent extension of the original ring. -/
def puncturedSchemeIso (I : Ideal R) :
    Scheme.Opens.toScheme (X := deformationScheme I) (PrimeSpectrum.basicOpen (parameter I)) ≅
      Spec (CommRingCat.of (LaurentPolynomial R)) := by
  letI := away_isLocalization I
  let e := IsLocalization.algEquiv (Submonoid.powers (parameter I))
    (Localization.Away (parameter I)) (LaurentPolynomial R)
  exact basicOpenIsoSpecAway (R := CommRingCat.of (extendedRees I)) (parameter I) ≪≫
    Scheme.Spec.mapIso e.symm.toRingEquiv.toCommRingCatIso.op

theorem punctured_is_parameter_preimage (k : Type u) [CommRing k] [Algebra k R] (I : Ideal R) :
    (toAffineLine k I) ⁻¹ᵁ (PrimeSpectrum.basicOpen (Polynomial.X : Polynomial k)) =
        PrimeSpectrum.basicOpen (parameter I) := by
  change PrimeSpectrum.basicOpen (baseParameter k I Polynomial.X) = _
  rw [baseParameter_X]

end TruthMines.Core.Geometry.EtaleMotives.NormalDeformation
