/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.EtaleMotives.ProjectiveGradedQuotient
public import TruthMines.Core.Geometry.EtaleMotives.ProjectiveSpaceScheme

/-! # The coordinate hyperplane as a closed subscheme of projective space

Omitting a homogeneous coordinate induces the genuine scheme-theoretic closed
immersion, over any commutative base ring. Its complement is the standard affine
chart. In particular the construction does not replace the scheme by field-valued points. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory HomogeneousLocalization MvPolynomial

namespace TruthMines.Core.Geometry.EtaleMotives.ProjectiveSpace

universe u
variable (ι R : Type u) [CommRing R]
attribute [local instance] MvPolynomial.gradedAlgebra

/-- Kill the missing coordinate, preserving the usual polynomial grading. -/
def cutCoordinate : homogeneous R (Option ι) →+*ᵍ homogeneous R ι where
  __ := (MvPolynomial.killCompl (R := R) (Option.some_injective ι)).toRingHom
  map_mem := by
    intro n p hp
    change (MvPolynomial.killCompl (Option.some_injective ι) p).IsHomogeneous n
    unfold MvPolynomial.killCompl
    convert (show p.IsHomogeneous n from hp).aeval _ (n := 1) (fun i ↦ ?_) using 1
    · simp
    · split <;> first | exact MvPolynomial.isHomogeneous_X R _ | exact MvPolynomial.isHomogeneous_zero _ _ _

@[simp] theorem cutCoordinate_rename (p : MvPolynomial ι R) :
    cutCoordinate ι R (rename some p) = p := MvPolynomial.killCompl_rename_app _ p

@[simp] theorem cutCoordinate_none :
    cutCoordinate ι R (X none) = 0 := by
  change (killCompl (R := R) (Option.some_injective ι)) (X none) = 0
  simp [killCompl]

@[simp] theorem cutCoordinate_some (j : ι) : cutCoordinate ι R (X (some j)) = X j := by
  simpa only [MvPolynomial.rename_X] using cutCoordinate_rename ι R (X j)

theorem cutCoordinate_surjective : Function.Surjective (cutCoordinate ι R) :=
  fun p ↦ ⟨rename some p,cutCoordinate_rename ι R p⟩

theorem cutCoordinate_ker :
    RingHom.ker (cutCoordinate ι R).toRingHom = Ideal.span {MvPolynomial.X (R := R) (none : Option ι)} := by
  let I := Ideal.span {MvPolynomial.X (R := R) (none : Option ι)}
  let q := Ideal.Quotient.mk I
  have hzero : q (X none) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr <| Ideal.subset_span (Set.mem_singleton _)
  have he : (q.comp (rename (R := R) some).toRingHom).comp (cutCoordinate ι R).toRingHom = q := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change q (rename some (killCompl (Option.some_injective ι) (C r))) = _
      rw [killCompl_C,rename_C]
    · intro j
      cases j with
      | none => simpa only [RingHom.comp_apply,GradedRingHom.coe_toRingHom,cutCoordinate_none,
          map_zero] using hzero.symm
      | some i => simp only [RingHom.comp_apply,GradedRingHom.coe_toRingHom,cutCoordinate_some,
          AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,rename_X]
  apply le_antisymm
  · intro p hp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q p = 0
    rw [← he,RingHom.comp_apply,show (cutCoordinate ι R).toRingHom p = 0 from hp,map_zero]
  · rw [Ideal.span_singleton_le_iff_mem]
    exact cutCoordinate_none ι R

/-- The coordinate hyperplane in the quotient convention for projective space. -/
def hyperplane : scheme ι R ⟶ scheme (Option ι) R :=
  Proj.map (cutCoordinate ι R) (quotient_irrelevant _ (cutCoordinate_surjective ι R))

instance : IsClosedImmersion (hyperplane ι R) :=
  isClosedImmersion_projMap _ (cutCoordinate_surjective ι R)

/-- Its open complement is exactly the chart where the missing coordinate is nonzero. -/
theorem hyperplane_range_compl :
    (Set.range (hyperplane ι R))ᶜ = ((openChart R (none : Option ι)) : Set _) := by
  ext x
  change ¬ x ∈ Set.range (Proj.map _ _) ↔ _
  rw [mem_range_projMap (cutCoordinate ι R) (cutCoordinate_surjective ι R) x,cutCoordinate_ker,Ideal.span_singleton_le_iff_mem]
  rfl

private theorem cutCoordinate_scalar (s : MvPolynomial (Option ι) R) (r : R) :
    Away.map (cutCoordinate ι R) s
      (fromZeroRingHom (homogeneous R (Option ι)) _ (scalarZero (Option ι) R r)) =
    fromZeroRingHom (homogeneous R ι) _ (scalarZero ι R r) := by
  apply HomogeneousLocalization.val_injective
  change Localization.mk ((killCompl (Option.some_injective ι)) (C r)) _ = Localization.mk (C r) _
  rw [killCompl_C]
  congr 1
  exact Subtype.ext (map_one _)

set_option backward.isDefEq.respectTransparency false in
/-- The coordinate hyperplane is a morphism over the coefficient ring. -/
theorem hyperplane_projection : hyperplane ι R ≫ projection (Option ι) R = projection ι R := by
  let f := cutCoordinate ι R
  let h := quotient_irrelevant f (cutCoordinate_surjective ι R)
  apply (Proj.mapAffineOpenCover f h).openCover.hom_ext
  intro s
  let a : MvPolynomial (Option ι) R := s.2.val
  change Proj.awayι _ (f a) (f.2 s.2.property) s.1.property ≫
    Proj.map f h ≫ projection (Option ι) R =
    Proj.awayι _ (f a) (f.2 s.2.property) s.1.property ≫ projection ι R
  rw [Proj.awayι_comp_map_assoc f h s.1.property a s.2.property]
  unfold projection
  rw [Proj.awayι_toSpecZero_assoc,Proj.awayι_toSpecZero_assoc]
  simp only [← Spec.map_comp,← CommRingCat.ofHom_comp]
  apply congrArg (fun φ ↦ Spec.map (CommRingCat.ofHom φ))
  exact RingHom.ext fun r ↦ cutCoordinate_scalar ι R a r

end TruthMines.Core.Geometry.EtaleMotives.ProjectiveSpace
