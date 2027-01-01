/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.ExceptionalTwistNaturality
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.OpenSectionAdjunction

/-! # The exceptional ideal inclusion on each affine base chart -/
public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open TruthMines.Core.AlgebraicGeometry.EtaleMotives TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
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

private def restrictedIso (U : X.affineOpens) :
    (Scheme.Modules.restrictFunctor (reesChartIn I U)).obj (ambientIdealModule (K I)) ≅
      ProjTwist.moduleSheaf (reesPiece (I.ideal U)) 1 := (chartComparison I U).iso
private theorem restrictedIso_inc (U : X.affineOpens) :
    (restrictedIso I U).hom ≫ positiveTwistToStructure (I.ideal U) =
      restrictedIdealι (K I) (reesChartIn I U) := (chartComparison I U).over

private def openAdjoint {Y T : Scheme.{u}} (j : T ⟶ Y) [IsOpenImmersion j]
    (M : Y.Modules) {N : T.Modules} (e : (Scheme.Modules.restrictFunctor j).obj M ≅ N) :
    M ⟶ (Scheme.Modules.pushforward j).obj N :=
  (Scheme.Modules.restrictAdjunction j).unit.app M ≫ (Scheme.Modules.pushforward j).map e.hom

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

private theorem openAdjoint_over {Y T : Scheme.{u}} (j : T ⟶ Y) [IsOpenImmersion j]
    {M : Y.Modules} {N : T.Modules}
    (e : (Scheme.Modules.restrictFunctor j).obj M ≅ N)
    (a : M ⟶ (SheafOfModules.unit Y.ringCatSheaf : Y.Modules))
    (b : N ⟶ (SheafOfModules.unit T.ringCatSheaf : T.Modules))
    (h : e.hom ≫ b = (Scheme.Modules.restrictFunctor j).map a ≫ (Scheme.Modules.restrictUnitIso j).hom) :
    openAdjoint j M e ≫ (Scheme.Modules.pushforward j).map b = a ≫ idealRestriction j := by
  unfold openAdjoint
  rw [Category.assoc,←Functor.map_comp,h,Functor.map_comp,←Category.assoc]
  have hn := (Scheme.Modules.restrictAdjunction j).unit.naturality a
  change a ≫ _ = _ ≫ (Scheme.Modules.pushforward j).map ((Scheme.Modules.restrictFunctor j).map a) at hn
  rw [←hn,Category.assoc,restrictUnit_ring]

private theorem restrictAdjoint_bijective {Y T : Scheme.{u}} (j : T ⟶ Y) [IsOpenImmersion j]
    (M : Y.Modules) {F : T.Modules} (e : (Scheme.Modules.restrictFunctor j).obj M ≅ F)
    (W : Y.Opens) (hw : W ≤ j.opensRange) :
    Function.Bijective ((openAdjoint j M e).app W) := by
  have hu := ChartDescent.isIso_restrictUnit_app j M W hw
  have hv : Function.Bijective (e.hom.app (j ⁻¹ᵁ W)) := ConcreteCategory.bijective_of_isIso _
  exact hv.comp ((ConcreteCategory.isIso_iff_bijective _).mp hu)

private structure OpenChartDatum {Y T : Scheme.{u}} (j : T ⟶ Y) [IsOpenImmersion j]
    {M : Y.Modules} {N : T.Modules}
    (a : M ⟶ (SheafOfModules.unit Y.ringCatSheaf : Y.Modules))
    (b : N ⟶ (SheafOfModules.unit T.ringCatSheaf : T.Modules)) where
  comparison : M ⟶ (Scheme.Modules.pushforward j).obj N
  over : comparison ≫ (Scheme.Modules.pushforward j).map b = a ≫ idealRestriction j
  bijective : ∀ W : Y.Opens, W ≤ j.opensRange → Function.Bijective (comparison.app W)

private def openChartDatum {Y T : Scheme.{u}} (j : T ⟶ Y) [IsOpenImmersion j]
    {M : Y.Modules} {N : T.Modules}
    (e : (Scheme.Modules.restrictFunctor j).obj M ≅ N)
    (a : M ⟶ (SheafOfModules.unit Y.ringCatSheaf : Y.Modules))
    (b : N ⟶ (SheafOfModules.unit T.ringCatSheaf : T.Modules))
    (h : e.hom ≫ b = (Scheme.Modules.restrictFunctor j).map a ≫ (Scheme.Modules.restrictUnitIso j).hom) :
    OpenChartDatum j a b :=
  ⟨openAdjoint j M e,openAdjoint_over j e a b h,restrictAdjoint_bijective j M e⟩

private def exceptionalChartDatum (U : X.affineOpens) : OpenChartDatum
    (reesChartIn I U) (inc (K I)) (positiveTwistToStructure (I.ideal U)) :=
  openChartDatum (reesChartIn I U) (restrictedIso I U) (inc (K I)) _ (restrictedIso_inc I U)

/-- The local comparison is adjoint to restricting the actual ambient ideal. -/
def exceptionalIdealChartComponent (U : X.affineOpens) : ambientIdealModule (divisorInBlowup I).ker ⟶
    (Scheme.Modules.pushforward (reesChartIn I U)).obj (ProjTwist.moduleSheaf (reesPiece (I.ideal U)) 1) :=
  (exceptionalChartDatum I U).comparison

/-- Over the structure sheaf the comparison is precisely restriction. -/
theorem exceptionalIdealChartComponent_inc (U : X.affineOpens) :
    exceptionalIdealChartComponent I U ≫
      (Scheme.Modules.pushforward (reesChartIn I U)).map (positiveTwistToStructure (I.ideal U)) =
      kernel.ι (SheafOfModules.unitToPushforwardObjUnit (divisorInBlowup I).ker.subschemeι.toRingCatSheafHom) ≫
        idealRestriction (reesChartIn I U) := (exceptionalChartDatum I U).over

/-- On subopens inside the affine chart the comparison is bijective on sections. -/
theorem exceptionalIdealChartComponent_bijective (U : X.affineOpens) (W : (scheme I).Opens)
    (hw : W ≤ (reesChartIn I U).opensRange) :
    Function.Bijective ((exceptionalIdealChartComponent I U).app W) :=
  (exceptionalChartDatum I U).bijective W hw

/-- On any coordinate open (not only the canonical affine cover), the
kernel comparison carries the restriction of an ideal section to its
actual restricted function. This also controls constant units in a
comparison of two marked invertible sheaves. -/
theorem idealCoordinateChart_exists {Y T C : Scheme.{u}} (A : Y.IdealSheafData)
    (j : T ⟶ Y) [IsOpenImmersion j] (g : C ⟶ T) [QuasiCompact g]
    (q : A.comap j = g.ker) {F : T.Modules}
    (e : F ≅ kernel (idealRestriction g)) (v : F ⟶ SheafOfModules.unit T.ringCatSheaf)
    (ev : e.hom ≫ kernel.ι (idealRestriction g) = v) :
    ∃ z : (Scheme.Modules.pullback j).obj (ambientIdealModule A) ≅ F,
      ∀ (x : Γ(ambientIdealModule A,⊤)), v.app ⊤ (z.hom.app ⊤
        (((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app _).app ⊤ x)) =
        j.appTop (Scheme.Modules.Hom.app (X := Y) (kernel.ι (idealRestriction A.subschemeι)) ⊤ x) := by
  let lc := localComparison A j g q e v ev
  let D := openChartDatum j lc.iso (inc A) v lc.over
  let adj := Scheme.Modules.pullbackPushforwardAdjunction j
  let b := (adj.homEquiv _ _).symm D.comparison
  have hb : IsIso b := (ChartDescent.isIso_chartAdjoint_iff j D.comparison).mpr
    (fun W hw ↦ (ConcreteCategory.isIso_iff_bijective _).mpr (D.bijective W hw))
  refine ⟨@asIso T.Modules _ _ _ b hb, ?_⟩
  intro x
  have hu : adj.unit.app _ ≫ (Scheme.Modules.pushforward j).map b = D.comparison :=
    (adj.homEquiv_unit _ _ b).symm.trans ((adj.homEquiv _ _).apply_symm_apply D.comparison)
  have tr := congrArg (fun m ↦ Scheme.Modules.Hom.app (X := Y) m ⊤) D.over
  have p₀ := congrArg (fun m ↦ Scheme.Modules.Hom.app (X := Y) m ⊤) hu
  exact (congrArg (v.app ⊤) (congr($(p₀) x))).trans (congr($(tr) x))

end TruthMines.Core.AlgebraicGeometry.Blowup
