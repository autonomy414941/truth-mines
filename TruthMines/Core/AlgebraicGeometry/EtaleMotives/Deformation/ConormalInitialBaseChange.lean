/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.ConormalSurjection
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.TestConeBundle
/-! # Degree-one functions under the actual map of normal cones
On any compatible pair of affine charts, the morphism of cones sends an
initial form to the initial form of the pulled ambient function, including
when the change of base is nonflat. -/
open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry Opposite
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation.ChangeAmbient
open TruthMines.Core.AlgebraicGeometry.SchemeModuleSections
open VectorTotalSpace.Universal
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {X Y : Scheme.{u}} (f : Y ⟶ X) (I : X.IdealSheafData)
local notation "J" => I.comap f

@[reassoc] theorem coneMap_ambient : coneMap f I ≫ toAmbient I = toAmbient (J) ≫ f := by
  rw [toAmbient,normalConeToCenter_ambient,←Category.assoc,coneMap_inclusion,Category.assoc,morphism_over,
    ←Category.assoc,←normalConeToCenter_ambient]

abbrev changeNormalRing (A : Pair f) :=
  normalMap (scalar A).hom (I.ideal (tgt A)) ((J).ideal (src A))
    (ideal_comap_chart f I _ _ A.property).symm.le

@[reassoc] theorem coneMap_on_chart (A : Pair f) :
    coneIn (J) (src A) ≫ coneMap f I =
      Spec.map (CommRingCat.ofHom (changeNormalRing f I A)) ≫ coneIn I (tgt A) := by
  apply (cancel_mono (globalConeInclusion I)).mp
  rw [Category.assoc,coneMap_inclusion,←Category.assoc,←(coneChartCartesian (J) (src A)).w,
    Category.assoc,morphism_on_chart,Category.assoc,←(coneChartCartesian I (tgt A)).w]
  exact (reassoc_of% (coneTransitionCartesian (scalar A).hom (I.ideal (tgt A)) ((J).ideal (src A))
    (ideal_comap_chart f I _ _ A.property).symm.le).w) _

theorem coneMap_vertical (A : Pair f) :
    coneVertical (J) (src A) ≤ (coneMap f I) ⁻¹ᵁ coneVertical I (tgt A) := by
  change _ ≤ (coneMap f I ≫ toAmbient I) ⁻¹ᵁ (tgt A).val
  rw [coneMap_ambient,Scheme.Hom.comp_preimage]
  exact (TopologicalSpace.Opens.map (toAmbient (J)).base).monotone A.property

theorem read_coneMap (A : Pair f) :
    (coneMap f I).appLE (coneVertical I (tgt A)) (coneVertical (J) (src A))
        (coneMap_vertical f I A) ≫ (read (J) (src A)).hom =
      (read I (tgt A)).hom ≫ CommRingCat.ofHom (changeNormalRing f I A) :=
  affineChartRead_overLE _ _ _ _ _ _ (coneRange (J) (src A)) (coneRange I (tgt A))
    _ (coneMap_on_chart f I A)

abbrev pulledIdealSection (A : Pair f) (x : Γ(ambientIdealModule I,(tgt A).val)) :
    Γ(ambientIdealModule (J),(src A).val) :=
  (ambientIdealModule (J)).presheaf.map (homOfLE A.property).op ((idealAdjoint f I).app (tgt A).val x)

theorem pulledIdealSection_value (A : Pair f) (x : Γ(ambientIdealModule I,(tgt A).val)) :
    (idealVal (J) (src A) (pulledIdealSection f I A x)).val =
      scalar A (idealVal I (tgt A) x).val := by
  have eu := congr($(idealModuleOnAffine_ι I (tgt A)).hom x)
  have ev := congr($(idealModuleOnAffine_ι (J) (src A)).hom (pulledIdealSection f I A x))
  refine ev.trans ?_
  let t := kernel.ι (idealEquation (J))
  change t.val.app (op (src A).val) ((ambientIdealModule (J)).val.map (homOfLE A.property).op _) = _
  rw [PresheafOfModules.naturality_apply]
  have hn := congrArg (fun k ↦ k.val.app (op (tgt A).val) x) (idealAdjoint_inclusion f I)
  change t.val.app _ ((idealAdjoint f I).app _ x) = f.app _ _ at hn
  change Y.presheaf.map (homOfLE A.property).op (t.val.app _ _) = _
  refine (congrArg (Y.presheaf.map (homOfLE A.property).op) hn).trans ?_
  exact congrArg (scalar A) eu.symm

theorem initialComponent_change (A : Pair f) (x : Γ(ambientIdealModule I,(tgt A).val)) :
    (coneMap f I).appLE _ _ (coneMap_vertical f I A) (initialComponent I (tgt A) x) =
      initialComponent (J) (src A) (pulledIdealSection f I A x) := by
  apply (ConcreteCategory.bijective_of_isIso (read (J) (src A)).hom).injective
  have readMap := congr($(read_coneMap f I A).hom (initialComponent I (tgt A) x))
  refine readMap.trans ?_
  change changeNormalRing f I A ((read I (tgt A)).hom _) = _
  rw [read_initial,read_initial,normalLinearInitial_eq,normalLinearInitial_eq]
  unfold changeNormalRing
  rw [normalMap_monomial]
  congr 1
  exact Subtype.ext (pulledIdealSection_value f I A x).symm

end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation.ChangeAmbient
