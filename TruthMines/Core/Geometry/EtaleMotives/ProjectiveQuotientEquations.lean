/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Geometry.EtaleMotives.AffineQuotientProjectivization
public import Mathlib.LinearAlgebra.Isomorphisms

/-! # Scheme equations for a quotient projectivization

The symmetric-algebra kernel of an arbitrary module surjection is generated
by the degree-one images of its linear kernel. In a locally split line
kernel chart this gives the genuine principal equation including nilpotents. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory SymmetricAlgebra
open TruthMines.Core.Algebra.SymmetricGrading
open TruthMines.Core.Geometry.EtaleMotives.VectorTotalSpace
namespace TruthMines.Core.Geometry.EtaleMotives.Projectivization.Quotient
universe u
variable {R M N : Type u} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
variable (q : M →ₗ[R] N) (hq : Function.Surjective q)

include hq

theorem ker_linearGraded :
    RingHom.ker (linearGraded q).toRingHom = Ideal.span ((ι R M) '' (LinearMap.ker q : Set M)) := by
  let I := Ideal.span ((ι R M) '' (LinearMap.ker q : Set M))
  let g := (Ideal.Quotient.mkₐ R I).toLinearMap.comp (ι R M)
  have hg : LinearMap.ker q ≤ LinearMap.ker g := by
    intro m hm
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact Ideal.subset_span ⟨m,hm,rfl⟩
  let j := q.liftOfSurjective hq ⟨g,hg⟩
  let h := SymmetricAlgebra.lift j
  have eq (z : SymmetricAlgebra R M) : h (linearGraded q z) = Ideal.Quotient.mk I z := by
    induction z using SymmetricAlgebra.induction with
    | algebraMap r => rw [linearGraded_scalar,AlgHom.commutes]; rfl
    | ι m =>
      rw [linearGraded_generator]
      change SymmetricAlgebra.lift j (ι R N (q m)) = _
      rw [SymmetricAlgebra.lift_ι_apply]
      exact LinearMap.equivOfSurjective_apply hq hg
    | mul a b ha hb => rw [map_mul,map_mul,ha,hb,map_mul]
    | add a b ha hb => rw [map_add,map_add,ha,hb,map_add]
  apply le_antisymm
  · intro z hz
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change Ideal.Quotient.mk I z = 0
    rw [←eq,show linearGraded q z = 0 from hz,map_zero]
  · apply Ideal.span_le.mpr
    rintro _ ⟨m,hm,rfl⟩
    change linearGraded q (ι R M m) = 0
    rw [linearGraded_generator,show q m = 0 from hm,map_zero]

/-- A chosen generator of the linear kernel cuts out the scheme-theoretic
quotient by one homogeneous equation, without assuming the base reduced. -/
theorem ker_linearGraded_of_principal (v : M) (hv : LinearMap.ker q = R ∙ v) :
    RingHom.ker (linearGraded q).toRingHom = Ideal.span {ι R M v} := by
  rw [ker_linearGraded q hq]
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨m,hm,rfl⟩
    rw [SetLike.mem_coe,hv,Submodule.mem_span_singleton] at hm
    obtain ⟨r,rfl⟩ := hm
    rw [map_smul,Algebra.smul_def]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
  · rw [Ideal.span_singleton_le_iff_mem]
    apply Ideal.subset_span
    exact ⟨v,by change v ∈ LinearMap.ker q; rw [hv]; exact Submodule.mem_span_singleton_self _,rfl⟩

/-- The complement of a quotient by a cyclic linear kernel is exactly the
standard open of its generator. -/
theorem chart_complement (v : M) (hv : LinearMap.ker q = R ∙ v) :
    (Set.range (affineQuotientMap q hq))ᶜ =
      (Proj.basicOpen (TruthMines.Core.Algebra.SymmetricGrading.gradedPiece R M) (ι R M v)).carrier := by
  ext x
  change ¬ x ∈ Set.range (Proj.map _ _) ↔ _
  rw [ProjectiveSpace.mem_range_projMap _ (linearGraded_surjective _ hq) x]
  change ¬ RingHom.ker (linearGraded q).toRingHom ≤ _ ↔ _
  rw [ker_linearGraded_of_principal q hq v hv,Ideal.span_singleton_le_iff_mem]; rfl
end TruthMines.Core.Geometry.EtaleMotives.Projectivization.Quotient
