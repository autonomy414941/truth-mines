/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.ExceptionalChartComparison

/-! # Compatibility of the exceptional ideal comparison along affine refinements -/
public noncomputable section
open TruthMines.Core.AlgebraicGeometry.AffineOpenRestriction (affineRestriction)
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open TruthMines.Core.AlgebraicGeometry.EtaleMotives TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
namespace TruthMines.Core.AlgebraicGeometry.Blowup
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X : Scheme.{u}} (I : X.IdealSheafData)
private theorem component_value (U : X.affineOpens) (W : (scheme I).Opens) (t : Γ(ambientIdealModule (divisorInBlowup I).ker,W)) :
    (positiveTwistToStructure (I.ideal U)).app ((reesChartIn I U) ⁻¹ᵁ W) ((exceptionalIdealChartComponent I U).app W t) =
      (reesChartIn I U).app W (Scheme.Modules.Hom.app (X := scheme I) (kernel.ι (SheafOfModules.unitToPushforwardObjUnit (divisorInBlowup I).ker.subschemeι.toRingCatSheafHom)) W t) :=
  congr($(congrArg (fun f ↦ Scheme.Modules.Hom.app (X := scheme I) f W) (exceptionalIdealChartComponent_inc I U)) t)

private theorem pushed_value_eq {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) (A : Ideal R) (B : Ideal S) (e : A.map f = B)
    {Y : Scheme.{u}} (i : overAffine A ⟶ Y) (j : overAffine B ⟶ Y)
    (over : Proj.map (mapReesPieces f A B e.le) (mapReesPieces_irrelevant _ _ _ e) ≫ i = j)
    (W : Y.Opens) (z : Γ((Scheme.Modules.pushforward i).obj (ProjTwist.moduleSheaf (reesPiece A) 1),W))
    (g : Γ(Y,W)) (hg : (positiveTwistToStructure A).app (i ⁻¹ᵁ W) z = i.app W g) :
    (positiveTwistToStructure B).app (j ⁻¹ᵁ W)
      ((ProjTwist.pushedMap (mapReesPieces f A B e.le) (mapReesPieces_irrelevant _ _ _ e) 1 i j over).app W z) =
      j.app W g := by
  subst j
  let p := Proj.map (mapReesPieces f A B e.le) (mapReesPieces_irrelevant _ _ _ e)
  exact (positiveTwistToStructure_map f A B e (i ⁻¹ᵁ W) z).symm.trans (congrArg (p.app (i ⁻¹ᵁ W)) hg)

private theorem pos_inj {R : Type u} [CommRing R] (A : Ideal R) (V : (overAffine A).Opens) :
    Function.Injective ((positiveTwistToStructure A).app V) := by
  let Q := exceptionalQuotient A
  let e := TruthMines.Core.AlgebraicGeometry.SchemeModuleSections.moduleKernelSections Q V
  have hk : Function.Injective ((TruthMines.Core.AlgebraicGeometry.SchemeModuleSections.sectionEval (overAffine A) V).map (kernel.ι Q)) := by
    intro x y h
    apply e.toLinearEquiv.injective
    apply Subtype.ext
    have q := TruthMines.Core.AlgebraicGeometry.SchemeModuleSections.moduleKernelSections_ι Q V
    exact (congr($(q).hom x)).trans (h.trans (congr($(q).hom y)).symm)
  intro z w h
  apply (ConcreteCategory.bijective_of_isIso ((exceptionalIdealIso A).hom.app V)).injective
  apply hk
  have ev (x : Γ(ProjTwist.moduleSheaf (reesPiece A) 1,V)) :=
    congr($(congrArg (fun f ↦ Scheme.Modules.Hom.app (X := overAffine A) f V) (exceptionalIdealIso_ι A)) x)
  exact (ev z).trans (h.trans (ev w).symm)

/-- The chartwise comparison is natural under all affine refinements of the base. -/
def exceptionalIdealChartMaps : (Functor.const X.affineOpensᵒᵖ).obj
    (ambientIdealModule (divisorInBlowup I).ker) ⟶ reesTwistDiagram I 1 :=
  { app := fun j ↦ exceptionalIdealChartComponent I j.unop
    naturality := by
      intro a b e
      change 𝟙 _ ≫ exceptionalIdealChartComponent I b.unop = exceptionalIdealChartComponent I a.unop ≫ _
      rw [Category.id_comp]
      apply Scheme.Modules.hom_ext; intro W
      apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro t
      apply pos_inj (I.ideal b.unop)
      exact (component_value I b.unop W t).trans ((pushed_value_eq (affineRestriction (leOfHom e.unop)).hom
        (I.ideal a.unop) (I.ideal b.unop) (I.map_ideal (leOfHom e.unop))
        _ _ (reesRestrict_over I (leOfHom e.unop)) W _ _ (component_value I a.unop W t)).symm) }

@[simp] theorem exceptionalIdealChartMaps_app (U : X.affineOpens) :
    (exceptionalIdealChartMaps I).app (op U) = exceptionalIdealChartComponent I U := (rfl)

end TruthMines.Core.AlgebraicGeometry.Blowup
