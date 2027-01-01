/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.RegularComparisonCoefficients
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.RegularConeAffineCover
/-! # The normal cone of a regular closed immersion
The actual map induced by the degree-one conormal ideal is an isomorphism, Zariski locally on the geometric vector bundle. -/

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
/-- The actual affine coordinate map describes the restriction of the morphism. -/
theorem affineChartRead_map {X Y : Scheme.{u}} {R S : CommRingCat.{u}}
    (f : X ⟶ Y) (i : Spec S ⟶ X) [IsOpenImmersion i] (j : Spec R ⟶ Y) [IsOpenImmersion j]
    (A : X.Opens) (B : Y.Opens) (hi : i.opensRange = A) (hj : j.opensRange = B) (hl : A ≤ f ⁻¹ᵁ B) :
    i ≫ f = Spec.map ((affineChartReadIso j B hj).inv ≫ f.appLE B A hl ≫ (affineChartReadIso i A hi).hom) ≫ j := by
  have incl : Set.range (i ≫ f) ⊆ Set.range j := by
    rintro _ ⟨x,rfl⟩
    exact hj.ge (hl (hi.le ⟨x,rfl⟩))
  let k := IsOpenImmersion.lift j (i ≫ f) incl
  let v := (Scheme.Spec.preimage k).unop
  have e : i ≫ f = Spec.map v ≫ j := by
    rw [show Spec.map v = k from Scheme.Spec.map_preimage _]
    exact (IsOpenImmersion.lift_fac ..).symm
  have h0 := affineChartRead_overLE f i j B A hl hi hj v e
  have h1 : _ = v := (congrArg ((affineChartReadIso j B hj).inv ≫ ·) h0).trans (Iso.inv_hom_id_assoc ..)
  exact e.trans (congrArg (fun l : R ⟶ S ↦ Spec.map l ≫ j) h1.symm)
namespace NormalDeformation
open Projectivization VectorTotalSpace.Universal
variable {X : Scheme.{u}} (I : X.IdealSheafData) (c : ℕ) (h : LocallyRegularSequence I c)
local instance : Quiver.IsThin (gluing I).cover.I₀ := inferInstanceAs (Quiver.IsThin X.affineOpens)
variable (U : X.affineOpens) (b : OpenVectorFrame (conormalModule I) (centerOpen I U) c)
abbrev ambientBundleChart := chartIn (conormalModule I) c (he I c h) (frameU I c U b)
theorem coneMap_cartesian :
    IsPullback (Spec.map (comparisonRing I c h U b)) (coneIn I U) (ambientBundleChart I c h U b) (regularConeMap I c h) := by
  apply IsOpenImmersion.isPullback
  · exact affineChartRead_map _ _ _ _ _ (coneRange I U) (chartRange _ _ _ _) (compare_le I c h U b)
  · rw [chartRange,coneRange]
    change (regularConeMap I c h ≫ bundleProjection I c h) ⁻¹ᵁ (centerOpen I U) =
      (normalConeToCenter I) ⁻¹ᵁ centerOpen I U
    rw [regularConeMap_over]
theorem coneMap_on_goodChart (coords : NormalCoordinates (I.ideal U) c) :
    IsIso (pullback.snd (regularConeMap I c h) (ambientBundleChart I c h U b)) := by
  have bi := comparisonRing_bijective I c h U b coords
  have iso : IsIso (comparisonRing I c h U b) := (ConcreteCategory.isIso_iff_bijective _).mpr bi
  rw [← (coneMap_cartesian I c h U b).flip.isoPullback_inv_snd]
  infer_instance

/-- For a regular immersion, the global degree-one cone comparison is the
canonical isomorphism to the entire geometric normal vector bundle. -/
theorem regularConeMap_isIso : IsIso (regularConeMap I c h) := by
  let p := bundleProjection I c h
  let V := VectorTotalSpace.total (conormalModule I) c (he I c h)
  choose A ha fr cr using fun x : V ↦ goodChart_at I c h (p x)
  let b (x : V) := (fr x).some
  let T : V.OpenCover := {
    I₀ := V
    X := fun x ↦ Spec (CommRingCat.of (algSource I (A x)))
    f := fun x ↦ ambientBundleChart I c h (A x) (b x)
    mem₀ := by
      rw [Scheme.presieve₀_mem_precoverage_iff]
      refine ⟨fun x ↦ ⟨x,?_⟩,?_⟩
      · change x ∈ (ambientBundleChart I c h (A x) (b x)).opensRange
        rw [show (ambientBundleChart I c h (A x) (b x)).opensRange =
            VectorTotalSpace.Universal.chartDomain (conormalModule I) c (he I c h) (frameU I c (A x) (b x)) from
              VectorTotalSpace.Universal.chartRange ..]
        exact ha x
      · intro x; infer_instance }
  apply (IsZariskiLocalAtTarget.iff_of_openCover (P := MorphismProperty.isomorphisms Scheme) T).mpr
  intro x
  exact coneMap_on_goodChart I c h (A x) (b x) ((cr x).some)

/-- The normal cone and the vector bundle of the conormal sheaf, with no
Noetherian hypothesis or choice of a global sequence defining the centre. -/
def regularConeIso :
    globalNormalCone I ≅ VectorTotalSpace.total (conormalModule I) c (he I c h) := by
  have := regularConeMap_isIso I c h
  exact asIso (regularConeMap I c h)

@[simp] theorem regularConeIso_hom : (regularConeIso I c h).hom = regularConeMap I c h := rfl

@[reassoc (attr := simp)] theorem regularConeIso_over :
    (regularConeIso I c h).hom ≫ bundleProjection I c h = normalConeToCenter I :=
  regularConeMap_over I c h

end NormalDeformation
end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives
