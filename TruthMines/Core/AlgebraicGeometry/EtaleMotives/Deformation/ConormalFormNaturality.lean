/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.ConormalSectionSquare
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorBaseChangeUniversal

/-! # Functoriality of the universal conormal linear form
The square on normal cones carries the tautological initial form to the
actual quotient on conormal sheaves. This holds for arbitrary changes of
ambient scheme, even when the inverse image is not a regular immersion. -/
open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry Opposite TopologicalSpace
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation.ChangeAmbient
open Projectivization VectorTotalSpace.Universal
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {X Y : Scheme.{u}} (f : Y ⟶ X) (I : X.IdealSheafData)
local notation "J" => I.comap f
local notation "cj" => normalConeToCenter (J)
local notation "uZ" => centerMap f I

@[reassoc] theorem coneMap_center : coneMap f I ≫ normalConeToCenter I = cj ≫ uZ := by
  apply (cancel_mono I.subschemeι).mp
  change coneMap f I ≫ toAmbient I = (cj ≫ uZ) ≫ I.subschemeι
  rw [coneMap_ambient]
  exact (Category.assoc ..).trans ((congrArg (cj ≫ ·) (centerCartesian f I).w).trans (Category.assoc ..).symm)

abbrev centrePullForm :=
  baseAdjoint (uZ) (cj) (pullConormal f I ≫ conormalInitialForm (J))
abbrev conePullForm :=
  onTestOver (coneMap f I) (coneMap_center f I) (conormalInitialForm I)

/-- The actual equation on any pair of affine chart opens after pulling the
source equations from the target centre. -/
theorem centrePullForm_on (A : Pair f) (v : Γ(ambientIdealModule I,(tgt A).val)) :
    (globalNormalCone (J)).presheaf.map (homOfLE ((Opens.map (cj).base).monotone (restrictCenter f I A))).op
      ((centrePullForm f I).app (centerOpen I (tgt A)) (pullModuleSection I.subschemeι _ (tgt A).val v)) =
        initialComponent (J) (src A) (pulledIdealSection f I A v) := by
  have hz := baseAdjoint_on (uZ) (cj) (pullConormal f I ≫ conormalInitialForm (J))
    (centerOpen I (tgt A)) (centerOpen (J) (src A)) (restrictCenter f I A)
    (pullModuleSection I.subschemeι _ (tgt A).val v)
  refine hz.trans ?_
  have e := pullConormal_generator f I A v
  simp only [pullSections_full] at e
  refine (congrArg (fun z ↦ (conormalInitialForm (J)).app (centerOpen (J) (src A)) z) e).trans ?_
  exact conormalInitialForm_unit (J) (src A) _

theorem conePullForm_on (A : Pair f) (v : Γ(ambientIdealModule I,(tgt A).val)) :
    (globalNormalCone (J)).presheaf.map (homOfLE ((Opens.map (cj).base).monotone (restrictCenter f I A))).op
      ((conePullForm f I).app (centerOpen I (tgt A)) (pullModuleSection I.subschemeι _ (tgt A).val v)) =
        initialComponent (J) (src A) (pulledIdealSection f I A v) := by
  have ht := onTestOver_on (coneMap f I) (coneMap_center f I) (conormalInitialForm I)
    (centerOpen I (tgt A)) (coneVertical (J) (src A))
    ((Opens.map (cj).base).monotone (restrictCenter f I A)) (coneMap_vertical f I A)
    (pullModuleSection I.subschemeι _ (tgt A).val v)
  rw [conormalInitialForm_unit] at ht
  exact ht.trans (initialComponent_change f I A v)

theorem conormalForm_natural : centrePullForm f I = conePullForm f I := by
  let x := I.subschemeι
  let N := directStructure (cj ≫ uZ)
  let L := ambientIdealModule I
  let adj := (Scheme.Modules.pullbackPushforwardAdjunction x).homEquiv L N
  apply adj.injective
  apply Scheme.Modules.hom_ext
  intro W
  let Q := (Scheme.Modules.pushforward x).obj N
  have eq : (adj (centrePullForm f I)).mapPresheaf = (adj (conePullForm f I)).mapPresheaf := by
    apply TopCat.Sheaf.hom_ext L.presheaf (⟨Q.presheaf,Q.isSheaf⟩ : TopCat.Sheaf Ab X)
      (show Opens.IsBasis (Set.range (fun U : X.affineOpens ↦ U.val)) by simpa using X.isBasis_affineOpens)
    intro U
    ext v
    apply TopCat.Presheaf.IsSheaf.section_ext (F := (globalNormalCone (J)).presheaf) (globalNormalCone (J)).sheaf.property
      (U := op ((cj ≫ uZ) ⁻¹ᵁ centerOpen I U))
    intro z hz
    have hz' : toAmbient (J) z ∈ f ⁻¹ᵁ U.val := by
      change (((cj ≫ uZ) ≫ x) z) ∈ U.val at hz
      rw [Category.assoc,←(centerCartesian f I).w] at hz
      exact hz
    obtain ⟨V,hV,hzV,hVU⟩ := Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens hz'
    let A : Pair f := ⟨(⟨V,hV⟩,⟨U,Set.mem_univ _⟩),hVU⟩
    refine ⟨coneVertical (J) (src A),(Opens.map (cj).base).monotone (restrictCenter f I A),hzV,?_⟩
    exact (centrePullForm_on f I A v).trans (conePullForm_on f I A v).symm
  exact congrArg (fun (t : L.presheaf ⟶ Q.presheaf) ↦ t.app (op W)) eq

end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation.ChangeAmbient
