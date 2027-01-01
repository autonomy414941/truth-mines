/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre.RegularMarkedLineDescent
public import TruthMines.Core.AlgebraicGeometry.SchemeModuleKernelSections
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.OpenSectionAdjunction
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ComposedModuleSectionPullback
/-! # Recovering ambient linear maps from an isomorphism on an open chart -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open TruthMines.Core.AlgebraicGeometry.SchemeModuleSections
open TruthMines.Core.AlgebraicGeometry.EtaleMotives
namespace TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre
universe u
variable {X Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j]
  {M N : X.Modules} (z : (Scheme.Modules.pullback j).obj M ≅ (Scheme.Modules.pullback j).obj N)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
abbrev openPullAdjunction := Scheme.Modules.pullbackPushforwardAdjunction j
def unitSectionsIso (A : X.Modules) (W : X.Opens) (hw : W ≤ j.opensRange) :
    (sectionEval X W).obj A ≅ (sectionEval X W).obj ((Scheme.Modules.pushforward j).obj ((Scheme.Modules.pullback j).obj A)) := by
  let u := (sectionEval X W).map ((openPullAdjunction j).unit.app A)
  let h : IsIso (((openPullAdjunction j).unit.app A).app W) := ChartDescent.isIso_pullbackUnit_app j A W hw
  let hu : IsIso u := (ConcreteCategory.isIso_iff_bijective _).mpr
    (ConcreteCategory.bijective_of_isIso (((openPullAdjunction j).unit.app A).app W))
  exact @asIso _ _ _ _ u hu

def chartSectionsIso (W : X.Opens) (hw : W ≤ j.opensRange) :
    Γ(M,W) ≃ₗ[Γ(X,W)] Γ(N,W) :=
  ((unitSectionsIso j M W hw) ≪≫ (sectionEval X W).mapIso ((Scheme.Modules.pushforward j).mapIso z)
    ≪≫ (unitSectionsIso j N W hw).symm).toLinearEquiv

theorem chartSections_characterization (W : X.Opens) (hw : W ≤ j.opensRange) (x : Γ(M,W)) :
    pullModuleSection j N W (chartSectionsIso j z W hw x) =
      z.hom.app (j ⁻¹ᵁ W) (pullModuleSection j M W x) := by
  let a := unitSectionsIso j M W hw
  let b := unitSectionsIso j N W hw
  let t := (sectionEval X W).mapIso ((Scheme.Modules.pushforward j).mapIso z)
  exact b.inv_hom_id_apply (t.hom (a.hom x))

theorem chartSections_restrict {W V : X.Opens} (hw : W ≤ j.opensRange) (i : V ≤ W) (x : Γ(M,W)) :
    N.presheaf.map (homOfLE i).op (chartSectionsIso j z W hw x) =
      chartSectionsIso j z V (i.trans hw) (M.presheaf.map (homOfLE i).op x) := by
  have hu : IsIso (((openPullAdjunction j).unit.app N).app V) :=
    ChartDescent.isIso_pullbackUnit_app j N V (i.trans hw)
  apply (ConcreteCategory.bijective_of_isIso (((openPullAdjunction j).unit.app N).app V)).injective
  change pullModuleSection j N V (N.presheaf.map (homOfLE i).op _) =
    pullModuleSection j N V (chartSectionsIso _ _ _ _ _)
  rw [pullModuleSection_restrict,chartSections_characterization,chartSections_characterization,pullModuleSection_restrict]
  exact (Projectivization.hom_on_restricted_section z.hom
    ((TopologicalSpace.Opens.map j.base).monotone i) (pullModuleSection j M W x)).symm

end TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre
end
