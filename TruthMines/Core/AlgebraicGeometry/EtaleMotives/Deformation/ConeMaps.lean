/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.AffineFamily
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.GradedCone

/-! # The normal-cone algebra over the actual closed centre -/

@[expose] public noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
universe u
variable {R S : Type u} [CommRing R] [CommRing S]

abbrev normalRing (I : Ideal R) :=
  reesAlgebra I ⧸ I.map (algebraMap R (reesAlgebra I))

def specialize (I : Ideal R) : extendedRees I →+* normalRing I :=
  (normalConeSpecialFiber I).symm.toRingHom.comp (Ideal.Quotient.mk _)

theorem specialize_surjective (I : Ideal R) : Function.Surjective (specialize I) :=
  (normalConeSpecialFiber I).symm.surjective.comp Ideal.Quotient.mk_surjective

@[simp] theorem specialize_positiveEmbedding (I : Ideal R) (p : reesAlgebra I) :
    specialize I (positiveEmbedding I p) = Ideal.Quotient.mk _ p := by
  apply (normalConeSpecialFiber I).injective
  change normalConeSpecialFiber I ((normalConeSpecialFiber I).symm _) = _
  rw [RingEquiv.apply_symm_apply]
  rfl

@[simp] theorem specialize_constant (I : Ideal R) (a : R) :
    specialize I (algebraMap R (extendedRees I) a) = algebraMap R (normalRing I) a := by
  rw [← (positiveEmbedding I).commutes a,specialize_positiveEmbedding]
  rfl

def normalOverCenter (I : Ideal R) : (R ⧸ I) →+* normalRing I :=
  Ideal.Quotient.lift I (algebraMap R (normalRing I)) fun _ hr ↦
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hr)

@[simp] theorem normalOverCenter_mk (I : Ideal R) (a : R) :
    normalOverCenter I (Ideal.Quotient.mk I a) = algebraMap R (normalRing I) a := rfl

/-- On the cone, restriction to its vertex is the actual degree-zero coefficient. -/
def coneAugmentation (I : Ideal R) : normalRing I →+* R ⧸ I :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk I).comp
    (Polynomial.constantCoeff.comp (reesAlgebra I).val.toRingHom)) fun p hp ↦ by
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      simpa using (mem_map_algebraMap_reesAlgebra_iff p).mp hp 0

@[simp] theorem coneAugmentation_normalOverCenter (I : Ideal R) (x : R ⧸ I) :
    coneAugmentation I (normalOverCenter I x) = x := by
  obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective x
  change Ideal.Quotient.mk I (Polynomial.constantCoeff (Polynomial.C r)) = _
  simp

def specialQuotMap (f : R →+* S) (I : Ideal R) (J : Ideal S) (h : I.map f ≤ J) :
    (extendedRees I ⧸ Ideal.span {parameter I}) →+*
    (extendedRees J ⧸ Ideal.span {parameter J}) :=
  Ideal.quotientMap _ (map f I J h) (Ideal.span_le.mpr fun z hz ↦ by
    obtain rfl : z = parameter I := Set.mem_singleton_iff.mp hz
    change map f I J h (parameter I) ∈ Ideal.span {parameter J}
    rw [map_parameter]; exact Ideal.subset_span (Set.mem_singleton _))

def normalMap (f : R →+* S) (I : Ideal R) (J : Ideal S) (h : I.map f ≤ J) :
    normalRing I →+* normalRing J :=
  (normalConeSpecialFiber J).symm.toRingHom.comp
    ((specialQuotMap f I J h).comp (normalConeSpecialFiber I).toRingHom)

@[simp] theorem normalMap_specialize (f : R →+* S) (I : Ideal R) (J : Ideal S)
    (h : I.map f ≤ J) (z : extendedRees I) :
    normalMap f I J h (specialize I z) = specialize J (map f I J h z) := by
  change (normalConeSpecialFiber J).symm
    (specialQuotMap f I J h ((normalConeSpecialFiber I) ((normalConeSpecialFiber I).symm _))) = _
  rw [RingEquiv.apply_symm_apply]
  rfl

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
