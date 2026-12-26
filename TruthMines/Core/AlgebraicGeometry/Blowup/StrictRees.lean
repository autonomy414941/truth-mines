/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.ExceptionalRestriction
public import TruthMines.Core.AlgebraicGeometry.Blowup.TimeChart

/-! # The strict zero-time transform in Rees coordinates

Taking the Rees algebra preserves a ring quotient if the target ideal
is the actual extended ideal. Thus the induced map of blowups is a
closed immersion, in particular for the strict zero-time transform. -/

@[expose] public noncomputable section
open CategoryTheory _root_.AlgebraicGeometry Polynomial
open TruthMines.Core.Geometry.EtaleMotives
open scoped Polynomial
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace TruthMines.Core.AlgebraicGeometry.Blowup
universe u
variable {R T : Type u} [CommRing R] [CommRing T]
variable (f : R →+* T) (I : Ideal R) (K : Ideal T) (e : I.map f = K)

theorem mapReesPieces_surjective (hf : Function.Surjective f) :
    Function.Surjective (mapReesPieces f I K e.le) := by
  intro y
  let g := (mapReesPieces f I K e.le).toRingHom
  change y ∈ g.range
  rw [reesAlgebra.as_sum_support y]
  apply g.range.sum_mem
  intro n _
  have h : y.val.coeff n ∈ (I^n).map f := by rw [Ideal.map_pow,e]; exact y.property n
  obtain ⟨r,hr,eq⟩ := (Ideal.mem_map_iff_of_surjective f hf).mp h
  refine ⟨reesMonomial I n r hr,Subtype.ext ?_⟩
  change (monomial n r).map f = monomial n (y.val.coeff n)
  rw [Polynomial.map_monomial,eq]

/-- The functorial comparison for a closed affine base is a closed
immersion, not in general a Cartesian square. -/
theorem compareTo_closed_of_surjective (hf : Function.Surjective f) :
    IsClosedImmersion (compareTo I f K e) := by
  rw [←reesProjMap_eq_compareTo f I K e]
  exact ProjectiveSpace.isClosedImmersion_projMap _ (mapReesPieces_surjective f I K e hf)

namespace TimeChart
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

end TimeChart
end TruthMines.Core.AlgebraicGeometry.Blowup
end
