/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.ExceptionalTwistNaturality

/-! # The exceptional ideal inclusion on each affine base chart -/
public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open TruthMines.Core.Geometry.EtaleMotives TruthMines.Core.Geometry.EtaleMotives.NormalDeformation
namespace TruthMines.Core.AlgebraicGeometry.Blowup
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X : Scheme.{u}} (I : X.IdealSheafData)
private abbrev inc {Y : Scheme.{u}} (A : Y.IdealSheafData) :
    ambientIdealModule A ⟶ (SheafOfModules.unit Y.ringCatSheaf : Y.Modules) :=
  kernel.ι (SheafOfModules.unitToPushforwardObjUnit A.subschemeι.toRingCatSheafHom)
private abbrev K := (divisorInBlowup I).ker
private abbrev L (U : X.affineOpens) := ProjTwist.moduleSheaf (reesPiece (I.ideal U)) 1
private abbrev E (U : X.affineOpens) := exceptionalEmbedding (I.ideal U)
/-- An isomorphism of subobjects together with its equality over the parent. -/
private structure Comparison {C : Type*} [Category* C] {A B T : C} (a : A ⟶ T) (b : B ⟶ T) where
  iso : A ≅ B
  over : iso.hom ≫ b = a

private def composeComparison {C : Type*} [Category* C] {A B D T : C}
    {a : A ⟶ T} {b : B ⟶ T} {d : D ⟶ T} (v : Comparison a b) (w : Comparison b d) : Comparison a d :=
  ⟨v.iso ≪≫ w.iso, (Category.assoc _ _ _).trans ((congrArg (v.iso.hom ≫ ·) w.over).trans v.over)⟩

private def reverseComparison {C : Type*} [Category* C] {A B T : C}
    {a : A ⟶ T} {b : B ⟶ T} (v : Comparison a b) : Comparison b a :=
  ⟨v.iso.symm,(congrArg (v.iso.inv ≫ ·) v.over.symm).trans (v.iso.inv_hom_id_assoc _)⟩

section
variable {Y T C : Scheme.{u}} (A : Y.IdealSheafData) (j : T ⟶ Y) [IsOpenImmersion j]
  (g : C ⟶ T) [QuasiCompact g] (q : A.comap j = g.ker) {F : T.Modules}
  (e : F ≅ kernel (idealRestriction g))
private def restrictComparison : Comparison (restrictedIdealι A j) (inc (A.comap j)) :=
  ⟨asIso (restrictedIdealMap A j),
    kernel.lift_ι (SheafOfModules.unitToPushforwardObjUnit (A.comap j).subschemeι.toRingCatSheafHom)
      (restrictedIdealι A j) (restrictedIdealι_condition A j)⟩

private def transportComparison {L N : T.IdealSheafData} (h : L = N) : Comparison (inc L) (inc N) := by
  subst N
  exact ⟨Iso.refl _,Category.id_comp (inc L)⟩
private def kernelComparison' : Comparison (inc g.ker) (kernel.ι (idealRestriction g)) :=
  ⟨ambientIdealIsKernel g,ambientIdealIsKernel_ι g⟩
private def localComparison (v : F ⟶ (SheafOfModules.unit T.ringCatSheaf : T.Modules))
    (ev : e.hom ≫ kernel.ι (idealRestriction g) = v) : Comparison (restrictedIdealι A j) v :=
  composeComparison (restrictComparison A j)
    (composeComparison (transportComparison q)
      (composeComparison (kernelComparison' g) (reverseComparison ⟨e,ev⟩)))
end

private def chartComparison (U : X.affineOpens) :
    Comparison (restrictedIdealι (K I) (reesChartIn I U)) (positiveTwistToStructure (I.ideal U)) :=
  localComparison (K I) (reesChartIn I U) (E I U) (exceptional_chart_ideal I U)
    (exceptionalIdealIso (I.ideal U)) _ (exceptionalIdealIso_ι (I.ideal U))

private abbrev restrictedIso (U : X.affineOpens) := (chartComparison I U).iso
private theorem restrictedIso_inc (U : X.affineOpens) :
    (restrictedIso I U).hom ≫ positiveTwistToStructure (I.ideal U) =
      restrictedIdealι (K I) (reesChartIn I U) := (chartComparison I U).over

/-- The local comparison is adjoint to restricting the actual ambient ideal. -/
def exceptionalIdealChartComponent (U : X.affineOpens) : ambientIdealModule (divisorInBlowup I).ker ⟶ (reesTwistDiagram I 1).obj (op U) :=
  (Scheme.Modules.restrictAdjunction (reesChartIn I U)).unit.app _ ≫
    (Scheme.Modules.pushforward (reesChartIn I U)).map (restrictedIso I U).hom

private theorem restrictUnit_ring {Y T : Scheme.{u}} (j : T ⟶ Y) [IsOpenImmersion j] :
    (Scheme.Modules.restrictAdjunction j).unit.app (SheafOfModules.unit Y.ringCatSheaf) ≫
      (Scheme.Modules.pushforward j).map (Scheme.Modules.restrictUnitIso j).hom =
        idealRestriction j := by
  apply Scheme.Modules.hom_ext
  intro W
  ext t
  change (j.appIso (j ⁻¹ᵁ W)).hom ((Y.presheaf.map (homOfLE (j.image_preimage_le W)).op) t) = j.app W t
  let iso := j.appIso (j ⁻¹ᵁ W)
  have hh : Y.presheaf.map (homOfLE (j.image_preimage_le W)).op ≫ iso.hom = j.app W :=
    (congrArg (fun k ↦ k ≫ iso.hom) (j.app_appIso_inv W).symm).trans
      (by simp only [iso,Category.assoc,Iso.inv_hom_id,Category.comp_id])
  exact congr($hh (show Γ(Y,W) from t))

/-- Over the structure sheaf the comparison is precisely restriction. -/
theorem exceptionalIdealChartComponent_inc (U : X.affineOpens) :
    exceptionalIdealChartComponent I U ≫ (Scheme.Modules.pushforward (reesChartIn I U)).map (positiveTwistToStructure (I.ideal U)) =
      kernel.ι (SheafOfModules.unitToPushforwardObjUnit (divisorInBlowup I).ker.subschemeι.toRingCatSheafHom) ≫ idealRestriction (reesChartIn I U) := by
  let j := reesChartIn I U
  unfold exceptionalIdealChartComponent
  rw [Category.assoc,←Functor.map_comp,restrictedIso_inc]
  change (Scheme.Modules.restrictAdjunction j).unit.app _ ≫ (Scheme.Modules.pushforward j).map
    ((Scheme.Modules.restrictFunctor j).map (inc (K I)) ≫ (Scheme.Modules.restrictUnitIso j).hom) = _
  rw [Functor.map_comp,←Category.assoc]
  have h := (Scheme.Modules.restrictAdjunction j).unit.naturality (inc (K I))
  change inc (K I) ≫ _ = _ ≫ (Scheme.Modules.pushforward j).map ((Scheme.Modules.restrictFunctor j).map _) at h
  rw [←h,Category.assoc,restrictUnit_ring]


private theorem restrictAdjoint_bijective {Y T : Scheme.{u}} (j : T ⟶ Y) [IsOpenImmersion j]
    (M : Y.Modules) {F : T.Modules} (e : (Scheme.Modules.restrictFunctor j).obj M ≅ F)
    (W : Y.Opens) (hw : W ≤ j.opensRange) :
    Function.Bijective (((Scheme.Modules.restrictAdjunction j).unit.app M ≫
      (Scheme.Modules.pushforward j).map e.hom).app W) := by
  have eq : j ''ᵁ (j ⁻¹ᵁ W) = W := by rw [Scheme.Hom.image_preimage_eq_opensRange_inf,inf_eq_right.mpr hw]
  have eq' : homOfLE (j.image_preimage_le W) = eqToHom eq := Subsingleton.elim _ _
  have hu : IsIso (((Scheme.Modules.restrictAdjunction j).unit.app M).app W) := by
    rw [Scheme.Modules.restrictAdjunction_unit_app_app,eq',eqToHom_op,eqToHom_map]
    infer_instance
  have hv : Function.Bijective (e.hom.app (j ⁻¹ᵁ W)) := ConcreteCategory.bijective_of_isIso _
  exact hv.comp ((ConcreteCategory.isIso_iff_bijective _).mp hu)

/-- On subopens inside the affine chart the comparison is bijective on sections. -/
theorem exceptionalIdealChartComponent_bijective (U : X.affineOpens) (W : (scheme I).Opens)
    (hw : W ≤ (reesChartIn I U).opensRange) :
    Function.Bijective ((exceptionalIdealChartComponent I U).app W) :=
  restrictAdjoint_bijective (reesChartIn I U) _ (restrictedIso I U) W hw

end TruthMines.Core.AlgebraicGeometry.Blowup
