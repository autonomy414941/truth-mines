/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Geometry.EtaleMotives.AffineProjectivization
public import TruthMines.Core.Geometry.EtaleMotives.VectorBundleInfinityChart

/-! # Relative projective closed embeddings from quotient modules

A surjection of modules gives the actual closed embedding of the corresponding
projectivizations. Its effect on homogeneous linear generators fixes the map.
-/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomogeneousIdeal SymmetricAlgebra
open TruthMines.Core.Algebra.SymmetricGrading
open TruthMines.Core.Geometry.EtaleMotives.VectorTotalSpace
namespace TruthMines.Core.Geometry.EtaleMotives.Projectivization
universe u
variable {R M N : Type u} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- The honest immersion induced by a module quotient, not a chosen
coordinate hyperplane. -/
def affineQuotientMap (q : M →ₗ[R] N) (hq : Function.Surjective q) :
    affineProjectivization R N ⟶ affineProjectivization R M :=
  Proj.map (linearGraded q) (ProjectiveSpace.quotient_irrelevant _ (linearGraded_surjective q hq))

instance (q : M →ₗ[R] N) (hq : Function.Surjective q) : IsClosedImmersion (affineQuotientMap q hq) :=
  ProjectiveSpace.isClosedImmersion_projMap _ (linearGraded_surjective q hq)

@[reassoc] theorem affineQuotientMap_over (q : M →ₗ[R] N) (hq : Function.Surjective q) :
    affineQuotientMap q hq ≫ affineProjection (R := R) (M := M) = affineProjection (R := R) (M := N) := by
  apply ProjectiveSpace.projMap_over_scalars
  exact linearGraded_scalar _

end TruthMines.Core.Geometry.EtaleMotives.Projectivization
