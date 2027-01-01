/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre.RegularCompletionCharts
/-! # Projective completion of a regular normal cone
For a locally regular embedding this identifies the actual exceptional scheme
at infinity with the projectivization of the actual augmented conormal sheaf.
The comparison is over the original centre; no global choice of equations,
splitting, irreducibility, or reducedness is used. -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TruthMines.Core.AlgebraicGeometry.EtaleMotives TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation Projectivization
open TruthMines.Core.Algebra.SymmetricGrading
namespace TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] completionRing
variable {X : Scheme.{u}} (I : X.IdealSheafData) (c : ℕ) (h : LocallyRegularSequence I c)
local notation "E" => conormalModule I
local notation "A" => VectorTotalSpace.augmented E
local notation "hf" => VectorTotalSpace.augmented_hasLocalFrames E c (he I c h)
local notation "S" => regularCompletionCover I c h
local notation "pglue" => Relative.gluing A (c+1) hf
local notation "π" => Relative.projection A (c+1) hf
def augIndex (U : FramedAmbient I c) : FramedAffine A (c+1) :=
  VectorTotalSpace.augmentOpen E c (frameU I c U.val U.property.some)
abbrev chartP (U : FramedAmbient I c) := (pglue).cover.f (augIndex I c U)
theorem localMap_compatible {U V : FramedAmbient I c} (a : U ≤ V) :
    (S).trans (homOfLE a) ≫ regularLocalMap I c h V = regularLocalMap I c h U := by
  let ab : augIndex I c U ≤ augIndex I c V := centerFramed_le I c a U.property.some V.property.some
  let ha := VectorTotalSpace.augmented_hasLocalFrames E c (he I c h)
  let b := (Relative.chartFunctor A (c+1) ha).map (homOfLE ab)
  have r : (S).trans (homOfLE a) ≫ (regularCompletionChartIso I c h V).hom =
      (regularCompletionChartIso I c h U).hom ≫ b := by
    change Proj.map _ _ ≫ Proj.map _ _ = Proj.map _ _ ≫ Proj.map _ _
    rw [←Proj.map_comp,←Proj.map_comp]
    congr 1
    exact completedRegular_restrict I c h a U.property.some V.property.some
  unfold regularLocalMap
  rw [←Category.assoc,r,Category.assoc]
  exact congrArg ((regularCompletionChartIso I c h U).hom ≫ ·) (Relative.chartOver A (c+1) ha ab)

/-- The map is glued on the centre's ambient-affine basis, not postulated
from an ungraded isomorphism of affine normal bundles. -/
def regularCompletedMap : exceptional (I.map (infinitySection X)) ⟶ bundle I c h :=
  (S).glueMorphismsOfLocallyDirected (regularLocalMap I c h) (fun j ↦ localMap_compatible I c h (leOfHom j))

@[reassoc (attr := simp)] theorem regularCompletedMap_chart (U : FramedAmbient I c) :
    completedConeChart I U.val ≫ regularCompletedMap I c h = regularLocalMap I c h U :=
  (S).map_glueMorphismsOfLocallyDirected (regularLocalMap I c h)
    (fun j ↦ localMap_compatible I c h (leOfHom j)) U

@[reassoc] theorem regularCompletedMap_over :
    regularCompletedMap I c h ≫ π = exceptionalToOldCenter I := by
  apply (S).hom_ext; intro U
  rw [←Category.assoc,regularCompletedMap_chart,regularLocalMap_over,completedConeChart_toCenter]

private theorem chartP_range (U : FramedAmbient I c) :
    (chartP I c h U).opensRange = π ⁻¹ᵁ centerOpen I U.val :=
  ((pglue).toBase_preimage_eq_opensRange_ι _).symm.trans
    (congrArg (fun W : I.subscheme.Opens ↦ π ⁻¹ᵁ W) (Scheme.Opens.opensRange_ι _))

theorem regularCompletedMap_cartesian (U : FramedAmbient I c) :
    IsPullback (regularCompletionChartIso I c h U).hom (completedConeChart I U.val)
      (chartP I c h U) (regularCompletedMap I c h) := by
  apply IsOpenImmersion.isPullback
  · exact regularCompletedMap_chart I c h U
  · rw [chartP_range]
    change (regularCompletedMap I c h ≫ π) ⁻¹ᵁ centerOpen I U.val = _
    rw [regularCompletedMap_over]
    apply TopologicalSpace.Opens.ext
    exact (completionChart_range I U.val).symm

/-- The global comparison is an isomorphism. On each affine open of a
frame it is the Proj of the canonical graded map that fixes S. -/
def regularCompletedBundleIso :
    exceptional (I.map (infinitySection X)) ≅ bundle I c h := by
  let T : (bundle I c h).OpenCover := {
    I₀ := FramedAmbient I c
    X U := (pglue).cover.X (augIndex I c U)
    f U := chartP I c h U
    mem₀ := by
      rw [Scheme.presieve₀_mem_precoverage_iff]
      refine ⟨fun p ↦ ?_,fun U ↦ inferInstanceAs (IsOpenImmersion (chartP I c h U))⟩
      obtain ⟨U,m,b,_⟩ := goodChart_at I c h (π p)
      refine ⟨⟨U,b⟩,?_⟩
      change p ∈ (chartP I c h ⟨U,b⟩).opensRange
      rwa [chartP_range] }
  have : IsIso (regularCompletedMap I c h) := by
    apply (IsZariskiLocalAtTarget.iff_of_openCover (P := MorphismProperty.isomorphisms Scheme) T).mpr
    intro U
    change IsIso (pullback.snd (regularCompletedMap I c h) (chartP I c h U))
    rw [←(regularCompletedMap_cartesian I c h U).flip.isoPullback_inv_snd]
    infer_instance
  exact asIso (regularCompletedMap I c h)

@[reassoc] theorem regularCompletedBundleIso_over :
    (regularCompletedBundleIso I c h).hom ≫ π = exceptionalToOldCenter I :=
  regularCompletedMap_over I c h
end TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre
end
