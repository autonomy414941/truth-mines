/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.EtaleMotives.ProjectiveCartierMoving
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.PullbackCarrier

/-! Finite affine neighbourhoods on a fibre product over an affine base. -/
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
@[expose] public noncomputable section
namespace TruthMines.Core.Geometry.EtaleMotives
universe u
variable {X Y S : Scheme.{u}}

/-- Condition (AF) is preserved by products over an affine base. The proof
uses the product of actual affine opens, not an affine embedding of either
factor. -/
theorem finiteAffineNeighborhoods_pullback [IsAffine S] (f : X ⟶ S) (g : Y ⟶ S)
    (hX : HasFiniteAffineNeighborhoods X) (hY : HasFiniteAffineNeighborhoods Y) :
    HasFiniteAffineNeighborhoods (pullback f g) := by
  classical
  intro A
  obtain ⟨U,hU,hx⟩ := hX (A.image (pullback.fst f g))
  obtain ⟨V,hV,hy⟩ := hY (A.image (pullback.snd f g))
  have : IsAffine U.toScheme := hU
  let i := pullback.snd U.ι (pullback.fst f g)
  let r := i ≫ pullback.snd f g
  have : IsAffineHom (U.ι ≫ f) := isAffineHom_of_isAffine _
  have : IsAffineHom (pullback.snd (U.ι ≫ f) g) :=
    MorphismProperty.of_isPullback (P := @IsAffineHom) (IsPullback.of_hasPullback (U.ι ≫ f) g) ‹IsAffineHom (U.ι ≫ f)›
  have : IsAffineHom r := by
    change IsAffineHom (pullback.snd U.ι (pullback.fst f g) ≫ pullback.snd f g)
    rw [← pullbackRightPullbackFstIso_hom_snd]
    infer_instance
  let W := r ⁻¹ᵁ V
  have hW : IsAffineOpen W := hV.preimage r
  have : IsAffine W.toScheme := hW
  let j := W.ι ≫ i
  refine ⟨j.opensRange,isAffineOpen_opensRange j,?_⟩
  intro z hz
  have hu := hx _ (Finset.mem_image_of_mem (pullback.fst f g) hz)
  have hv := hy _ (Finset.mem_image_of_mem (pullback.snd f g) hz)
  have hr : z ∈ Set.range i := by
    change z ∈ Set.range (pullback.snd U.ι (pullback.fst f g))
    rw [Scheme.Pullback.range_snd]
    exact ⟨⟨_,hu⟩,rfl⟩
  obtain ⟨w,rfl⟩ := hr
  exact ⟨⟨w,hv⟩,rfl⟩

end TruthMines.Core.Geometry.EtaleMotives

