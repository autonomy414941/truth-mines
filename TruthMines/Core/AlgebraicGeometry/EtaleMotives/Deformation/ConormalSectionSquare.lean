/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.ConormalInitialBaseChange
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ComposedModuleSectionPullback

/-! # Local generators of the conormal comparison on a Cartesian square
The epimorphism on actual conormal modules sends each generator coming from
an ambient equation to the class of its inverse image, as a section on every
subordinate chart of the test centre. -/

open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry Opposite TopologicalSpace
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation.ChangeAmbient
open Projectivization
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {X Y : Scheme.{u}} (f : Y ⟶ X) (I : X.IdealSheafData)
local notation "J" => I.comap f

theorem restrictCenter (A : Pair f) :
    centerOpen (J) (src A) ≤ (centerMap f I) ⁻¹ᵁ centerOpen I (tgt A) := by
  change _ ≤ (centerMap f I ≫ I.subschemeι) ⁻¹ᵁ _
  rw [←(centerCartesian f I).w]
  exact (Opens.map (J).subschemeι.base).monotone A.property

theorem ambient_pullSections (A : Pair f) (v : Γ(ambientIdealModule I,(tgt A).val)) :
    (pullAmbientIdeal f I).app (src A).val
      (pullSections f (tgt A).val (src A).val A.property v) =
      pulledIdealSection f I A v := by
  change (pullAmbientIdeal f I).app (src A).val
    (((Scheme.Modules.pullback f).obj (ambientIdealModule I)).presheaf.map _ _) = _
  rw [hom_on_restricted_section,pullAmbientIdeal_unit]

set_option maxHeartbeats 600000 in
theorem pullConormal_generator (A : Pair f) (v : Γ(ambientIdealModule I,(tgt A).val)) :
    (pullConormal f I).app (centerOpen (J) (src A))
      (pullSections (centerMap f I) (centerOpen I (tgt A)) (centerOpen (J) (src A))
        (restrictCenter f I A) (pullSections I.subschemeι (tgt A).val (centerOpen I (tgt A)) le_rfl v)) =
      pullSections (J).subschemeι (src A).val (centerOpen (J) (src A)) le_rfl
        (pulledIdealSection f I A v) := by
  let u := centerMap f I
  let i := I.subschemeι
  let j := (J).subschemeι
  let L := ambientIdealModule I
  let W := centerOpen (J) (src A)
  have t := pullSections_square u i j f (centerCartesian f I).w.symm L (tgt A).val
    (centerOpen I (tgt A)) (src A).val W le_rfl A.property (restrictCenter f I A) le_rfl v
  refine (congrArg (fun z : Γ((Scheme.Modules.pullback j).obj ((Scheme.Modules.pullback f).obj L),W) ↦
    ((Scheme.Modules.pullback j).map (pullAmbientIdeal f I)).app W z) t).trans ?_
  exact (pullSections_natural j (pullAmbientIdeal f I) (src A).val W le_rfl _).trans
    (congrArg (pullSections j (src A).val W le_rfl) (ambient_pullSections f I A v))

end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation.ChangeAmbient
