/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.ReesQuotient
public import TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity.TimeChart

/-! # The strict zero-time transform in Rees coordinates

A surjective coefficient homomorphism induces a graded surjection
onto the Rees algebra of the extended ideal; ordinary tensor base change
need not be an isomorphism. Thus the induced map of blowups is a
closed immersion, in particular for the strict zero-time transform. -/

@[expose] public noncomputable section
open CategoryTheory _root_.AlgebraicGeometry Polynomial
open TruthMines.Core.AlgebraicGeometry.EtaleMotives
open scoped Polynomial
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace TruthMines.Core.AlgebraicGeometry.Blowup
universe u
variable {R : Type u} [CommRing R]
namespace AtInfinity
variable (I : Ideal R)

theorem center_map_eval : (center I).map (evalRingHom (0:R)) = I := by
  rw [center_eq_comap_eval_zero,Ideal.map_comap_of_surjective]
  exact fun r ↦ ⟨C r,eval_C ..⟩

/-- The genuine closed strict transform of the zero-time section,
defined by the quotient map of the two actual Rees algebras. -/
def affineStrictInclusion : overAffine I ⟶ overAffine (center I) :=
  compareTo (center I) (evalRingHom (0:R)) I (center_map_eval I)

instance : IsClosedImmersion (affineStrictInclusion I) :=
  compareTo_closed_of_surjective _ _ _ _ (fun r ↦ ⟨C r,eval_C ..⟩)

@[reassoc (attr := simp)]
theorem affineStrictInclusion_over :
    affineStrictInclusion I ≫ blowupProjection (center I) =
      blowupProjection I ≫ Spec.map (CommRingCat.ofHom (evalRingHom (0:R))) :=
  compareTo_projection ..

end AtInfinity
end TruthMines.Core.AlgebraicGeometry.Blowup
end
