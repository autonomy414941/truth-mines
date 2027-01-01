/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveCoordinateHyperplane
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveSpaceDimension

/-! # The hyperplane localization sequence of the true projective-space bundle
The closed hyperplane and its affine-space complement are constructed as
actual morphisms of schemes, compatibly with arbitrary changes of base. -/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveSpace

universe u
section
variable {P Q T B X : Scheme.{u}} {a : T ⟶ Q} {b : T ⟶ X} {w : Q ⟶ B}
  {s : X ⟶ B} (sq : IsPullback a b w s) (i : Q ⟶ P) (π : P ⟶ B) (hi : i ≫ π = w)

def baseMap : T ⟶ pullback π s :=
  pullback.lift (a ≫ i) b (by rw [Category.assoc,hi,sq.w])

private theorem baseMap_cartesian : IsPullback a (baseMap sq i π hi) i (pullback.fst π s) := by
  apply IsPullback.flip
  apply IsPullback.of_right (h₁₂ := pullback.snd π s) _ (pullback.lift_fst ..) (IsPullback.of_hasPullback π s).flip
  change IsPullback (baseMap sq i π hi ≫ pullback.snd π s) a s (i ≫ π)
  rw [hi,baseMap,pullback.lift_snd]
  exact sq.flip
end

section Ring
variable (ι k : Type u) [Fintype ι] [DecidableEq ι] [CommRing k]
variable {X : Scheme.{u}} (s : X ⟶ Spec (.of k))

/-- The closed projective hyperplane over the arbitrary base scheme. -/
def overHyperplane : over ι k s ⟶ over (Option ι) k s :=
  baseMap (IsPullback.of_hasPullback (projection ι k) s) (hyperplane ι k)
    (projection (Option ι) k) (hyperplane_projection ι k)

omit [Fintype ι] [DecidableEq ι] in
theorem overHyperplane_cartesian :
    IsPullback (pullback.fst (projection ι k) s) (overHyperplane ι k s)
      (hyperplane ι k) (pullback.fst (projection (Option ι) k) s) :=
  baseMap_cartesian ..

instance : IsClosedImmersion (overHyperplane ι k s) :=
  MorphismProperty.of_isPullback (overHyperplane_cartesian ι k s)
    (inferInstance : IsClosedImmersion (hyperplane ι k))

abbrev affineIndices := {j : Option ι // j ≠ none}

def affinePiece : 𝔸(affineIndices ι; Spec (.of k)) ⟶ scheme (Option ι) k :=
  (AffineSpace.SpecIso _ _).hom ≫ chartMap k none

private instance : IsOpenImmersion (affinePiece ι k) := by unfold affinePiece; infer_instance

theorem affinePiece_projection : affinePiece ι k ≫ projection (Option ι) k =
    𝔸(affineIndices ι; Spec (.of k)) ↘ Spec (.of k) := by
  rw [affinePiece,Category.assoc,chartMap_projection]
  apply (cancel_epi (AffineSpace.SpecIso (affineIndices ι) (.of k)).inv).mp
  rw [Iso.inv_hom_id_assoc,AffineSpace.SpecIso_inv_over]

/-- The affine open in the relative projective space comes from the actual
Mathlib affine-space bundle, so its Chow pullback agrees with affine homotopy. -/
def overAffinePiece : 𝔸(affineIndices ι; X) ⟶ over (Option ι) k s :=
  baseMap (AffineSpace.isPullback_map (n := affineIndices ι) s) (affinePiece ι k)
    (projection (Option ι) k) (affinePiece_projection ι k)

private theorem overAffinePiece_cartesian :
    IsPullback (AffineSpace.map (affineIndices ι) s) (overAffinePiece ι k s)
      (affinePiece ι k) (pullback.fst (projection (Option ι) k) s) := baseMap_cartesian ..

theorem overAffinePiece_projection : overAffinePiece ι k s ≫ overProjection (Option ι) k s =
    𝔸(affineIndices ι; X) ↘ X := pullback.lift_snd ..

instance : IsOpenImmersion (overAffinePiece ι k s) :=
  MorphismProperty.of_isPullback (overAffinePiece_cartesian ι k s)
    (inferInstance : IsOpenImmersion (affinePiece ι k))

theorem overHyperplane_complement :
    Set.range (overHyperplane ι k s) = (Set.range (overAffinePiece ι k s))ᶜ := by
  rw [range_of_pullback_square (overHyperplane_cartesian ι k s).flip,
    range_of_pullback_square (overAffinePiece_cartesian ι k s).flip]
  have hr : Set.range (affinePiece ι k) = (openChart k (none : Option ι) : Set _) := by
    change ((affinePiece ι k).opensRange : Set (scheme (Option ι) k)) = _
    exact congrArg (fun U : (scheme (Option ι) k).Opens ↦ (U : Set (scheme (Option ι) k)))
      ((Scheme.Hom.opensRange_comp_of_isIso (AffineSpace.SpecIso (affineIndices ι) (.of k)).hom
        (chartMap k none)).trans (chartMap_range k none))
  rw [hr,← hyperplane_range_compl]
  ext z; simp

end Ring

variable (ι k : Type u) [Fintype ι] [DecidableEq ι] [Field k]
variable {X : Scheme.{u}} (s : X ⟶ Spec (.of k))

/-- The closed hyperplane–open affine localization sequence, integral in
every degree, over every finite-type scheme over the given field. -/
theorem chowHyperplaneLocalization [LocallyOfFiniteType s] [QuasiCompact s] (p : ℤ) :
    let F := overProjection (Option ι) k s ≫ s
    letI := noetherianOverField F
    letI := noetherian_of_immersion (overHyperplane ι k s)
    letI := noetherian_of_immersion (overAffinePiece ι k s)
    Function.Exact (fieldClosedChowPush F (overHyperplane ι k s) p)
      (fieldOpenChowRestrict F (overAffinePiece ι k s) p) ∧
    Function.Surjective (fieldOpenChowRestrict F (overAffinePiece ι k s) p) :=
  chow_localization_over_field _ _ _ (overHyperplane_complement ι k s) p

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveSpace
