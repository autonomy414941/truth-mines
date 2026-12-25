/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.EtaleMotives.ProjectiveLineSections
public import TruthMines.Core.Geometry.EtaleMotives.FieldExtensionSchemeDimension
public import TruthMines.Core.Geometry.EtaleMotives.FlatChowCoverDescent
public import TruthMines.Core.Geometry.EtaleMotives.AffineNeighborhoodProduct

/-! # The true relative projective line and its affine chart at a rational section -/
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
@[expose] public noncomputable section
namespace TruthMines.Core.Geometry.EtaleMotives
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}}

/-- For a finite-type scheme over a field the intrinsic pure dimension of
the scheme is also the dimension of the genuine structural fibre. -/
theorem fibersOfPureDimension_fieldStructure (g : X ⟶ Spec (.of K)) [LocallyOfFiniteType g] {r : ℕ}
    (hr : PureFieldDimension g r) : FibersOfPureDimension g r := by
  intro y w
  let φ := pointScalar (𝟙 (Spec (.of K))) y
  have sq : IsPullback (g.fiberToSpecResidueField y) (g.fiberι y) (Spec.map φ) g := by
    rw [show Spec.map φ = (Spec (.of K)).fromSpecResidueField y from (specMap_pointScalar (𝟙 _) y).trans (Category.comp_id _)]
    exact (IsPullback.of_hasPullback g ((Spec (.of K)).fromSpecResidueField y)).flip
  have hf : AlgebraicGeometry.Flat (g.fiberι y) := by
    change AlgebraicGeometry.Flat (pullback.fst g _)
    infer_instance
  have hη : g.fiberι y w.val ∈ genericPoints X :=
    (mem_genericPoints_iff_coheight_zero _).mpr (le_antisymm ((image_coheight_le_of_flat (g.fiberι y) w.val).trans
      (coheight_eq_zero_of_component_generic w.prop).le) bot_le)
  have hh := ChowPush.fieldExtension_component_of_isPullback sq w.val w.property
  exact (congrArg (fun c : Cardinal ↦ (c.toNat : ℤ)) hh).trans (hr ⟨_,hη⟩)

namespace ChowPush.ProjectiveLine
attribute [local instance] MvPolynomial.gradedAlgebra

variable (K) (s : X ⟶ Spec (.of K))

abbrev overScheme := pullback (toBase K) s
abbrev first : overScheme K s ⟶ lineScheme K := pullback.fst _ _
abbrev projection : overScheme K s ⟶ X := pullback.snd _ _

theorem pureOne : FibersOfPureDimension (toBase K) 1 := by
  apply fibersOfPureDimension_fieldStructure
  intro η
  have he : η.val = genericPoint (lineScheme K) := by simpa [genericPoints_eq_singleton] using η.prop
  change ((pointTranscendenceDegree (toBase K) η.val).toNat : ℤ) = _
  rw [he,generic_trdeg_one]
  simp

theorem relativePureOne : FibersOfPureDimension (projection K s) 1 :=
  pureDimension_of_cartesian (IsPullback.of_hasPullback (toBase K) s) (pureOne K)

theorem relativeFiniteAffineNeighborhoods (hX : HasFiniteAffineNeighborhoods X) :
    HasFiniteAffineNeighborhoods (overScheme K s) :=
  finiteAffineNeighborhoods_pullback (toBase K) s
    (finiteAffineNeighborhoods_affine_over_proj (grading K) (𝟙 _)) hX

/-- The actual rational closed section after arbitrary base change. -/
def marked (b : Bool) : X ⟶ overScheme K s :=
  pullback.lift (s ≫ markSection K b) (𝟙 _) (by rw [Category.assoc,markSection_toBase,Category.comp_id,Category.id_comp])

@[reassoc (attr := simp)] theorem marked_first (b : Bool) :
    marked K s b ≫ first K s = s ≫ markSection K b := pullback.lift_fst ..

@[reassoc (attr := simp)] theorem marked_projection (b : Bool) :
    marked K s b ≫ projection K s = 𝟙 X := pullback.lift_snd ..

theorem marked_cartesian (b : Bool) :
    IsPullback (marked K s b) s (first K s) (markSection K b) := by
  apply IsPullback.of_right _ (marked_first K s b) (IsPullback.of_hasPullback (toBase K) s).flip
  rw [marked_projection,markSection_toBase]
  exact IsPullback.of_id_fst

instance (b : Bool) : IsClosedImmersion (marked K s b) :=
  MorphismProperty.of_isPullback (P := @IsClosedImmersion) (marked_cartesian K s b).flip (inferInstanceAs (IsClosedImmersion (markSection K b)))

abbrev affinePart (b : Bool) := pullback (first K s) (chartMap K (!b))
abbrev affineInclusion (b : Bool) : affinePart K s b ⟶ overScheme K s := pullback.fst _ _

theorem marked_complement (b : Bool) :
    Set.range (marked K s b) = (Set.range (affineInclusion K s b))ᶜ := by
  rw [range_of_pullback_square (marked_cartesian K s b),Scheme.Pullback.range_fst,
    markSection_range]
  rw [show Set.range (chartMap K (!b)) = (openOfChart K (!b) : Set (lineScheme K)) from
    congrArg (fun U : (lineScheme K).Opens ↦ (U : Set (lineScheme K))) (chartMap_range K (!b))]
  rfl

end ChowPush.ProjectiveLine
end TruthMines.Core.Geometry.EtaleMotives

