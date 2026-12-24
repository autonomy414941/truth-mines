module

public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.RingTheory.Ideal.Quotient.Nilpotent

/-!
# Schematic closures for localization of cycles

An integral closed subscheme in an open of a scheme extends to its integral
schematic closure. Its original points are exactly the points of the closure
remaining in the chosen open. This is the geometric step in lifting rational
equivalences in the Chow localization sequence.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Set
open Scheme.IdealSheafData

namespace TruthMines.Core.Geometry.EtaleMotives

universe u

variable {Z U X : Scheme.{u}}

/-- The ideal of a map from a reduced scheme is the ideal of its closed image. -/
theorem kernel_eq_vanishing_image (f : Z ⟶ X) [AlgebraicGeometry.IsReduced Z] :
    f.ker = Scheme.IdealSheafData.vanishingIdeal (.closure (Set.range f)) := by
  rw [← map_bot, ← Scheme.nilradical_eq_bot (X := Z), ← vanishingIdeal_top,
    map_vanishingIdeal]
  simp

/-- The schematic image of a quasicompact map from a reduced scheme is reduced. -/
theorem reduced_scheme_image (f : Z ⟶ X) [QuasiCompact f] [AlgebraicGeometry.IsReduced Z] :
    AlgebraicGeometry.IsReduced f.image := by
  apply (IsReduced.iff_of_openCover _ f.ker.subschemeCover.openCover).2
  change ∀ U : X.affineOpens, AlgebraicGeometry.IsReduced
    (Spec (.of (Γ(X, U.1) ⧸ f.ker.ideal U)))
  intro U
  apply (affine_isReduced_iff _).2
  apply (Ideal.isRadical_iff_quotient_reduced _).1
  rw [Scheme.Hom.ker_apply, RingHom.ker_eq_comap_bot]
  exact Ideal.isRadical_bot.comap _

/-- In particular an integral scheme has integral schematic image, including
when its closure meets the boundary of a given open subscheme. -/
theorem integral_scheme_image (f : Z ⟶ X) [QuasiCompact f] [IsIntegral Z] :
    IsIntegral f.image := by
  apply (isIntegral_iff_irreducibleSpace_and_isReduced _).2
  refine ⟨(irreducibleSpace_def _).2 ?_, reduced_scheme_image f⟩
  change IsIrreducible (Set.univ : Set f.image)
  rw [← f.toImage.denseRange.closure_eq]
  apply IsIrreducible.closure
  simpa only [Set.image_univ] using
    (IrreducibleSpace.isIrreducible_univ Z).image f.toImage f.toImage.continuous.continuousOn

/-- Intersecting the schematic closure of a closed subscheme of an open
with that open recovers its full underlying point set. -/
theorem inverse_image_range_closed_open (i : Z ⟶ U) (j : U ⟶ X)
    [IsClosedImmersion i] [IsOpenImmersion j] [QuasiCompact (i ≫ j)] :
    j ⁻¹' Set.range (i ≫ j).imageι = Set.range i := by
  rw [Scheme.Hom.imageι, Scheme.IdealSheafData.range_subschemeι, Scheme.Hom.support_ker]
  change j ⁻¹' closure (Set.range (j ∘ i)) = _
  rw [Set.range_comp]
  exact j.isOpenEmbedding.isOpenMap.preimage_closure_image j.isOpenEmbedding.injective
    j.continuous _ i.isClosedEmbedding.isClosed_range

end TruthMines.Core.Geometry.EtaleMotives
