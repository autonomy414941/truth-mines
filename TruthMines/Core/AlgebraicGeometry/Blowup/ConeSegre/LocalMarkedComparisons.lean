/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre.ChartComparisonSections
public import TruthMines.Core.Geometry.EtaleMotives.ComposedModuleSectionPullback
/-! # Marked comparisons and regularity descend through open chart maps -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory Opposite
open TruthMines.Core.Geometry.EtaleMotives Projectivization
namespace TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre
universe u
variable {X Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j] {M N : X.Modules}
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem restrictPullMark (A : X.Modules) (s : Γ(A,⊤)) (V : X.Opens) :
    pullModuleSection j A V (VectorSection.sectionValue s V) =
      VectorSection.sectionValue (pullModuleSection j A ⊤ s) (j ⁻¹ᵁ V) :=
  pullModuleSection_restrict j (show V ≤ ⊤ from le_top) s

private theorem restrictChartMark {A P : Y.Modules} (e : A ≅ P) (v : Γ(A,⊤))
    (m : Γ(P,⊤)) (hm : e.hom.app ⊤ v = m) (V : Y.Opens) :
    e.hom.app V (VectorSection.sectionValue v V) = VectorSection.sectionValue m V :=
  (hom_on_restricted_section e.hom (show V ≤ ⊤ from le_top) v).trans
    (congrArg (P.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op) hm)

def markedComparisonOnChart (s : Γ(M,⊤)) (a : Γ(N,⊤))
    (z : (Scheme.Modules.pullback j).obj M ≅ (Scheme.Modules.pullback j).obj N)
    (hz : z.hom.app ⊤ (pullModuleSection j M ⊤ s) = pullModuleSection j N ⊤ a) :
    MarkedOpenComparison s a j.opensRange where
  iso := fun V hv ↦ chartSectionsIso j z V hv
  natural := fun hv q x ↦ chartSections_restrict j z hv q x
  mark := by
    intro V hv
    let η := (Scheme.Modules.pullbackPushforwardAdjunction j).unit.app N
    have hη : IsIso (η.app V) := ChartDescent.isIso_pullbackUnit_app j N V hv
    apply (ConcreteCategory.bijective_of_isIso (η.app V)).injective
    change pullModuleSection j N V (chartSectionsIso j z V hv (VectorSection.sectionValue s V)) = pullModuleSection j N V (VectorSection.sectionValue a V)
    rw [chartSections_characterization]
    change z.hom.app _ (pullModuleSection j M V _) = pullModuleSection j N V _
    rw [restrictPullMark,restrictPullMark]
    exact restrictChartMark z _ _ hz _

theorem regularOnChart {P : Y.Modules} (s : Γ(M,⊤)) (m : Γ(P,⊤))
    (z : (Scheme.Modules.pullback j).obj M ≅ P)
    (hz : z.hom.app ⊤ (pullModuleSection j M ⊤ s) = m)
    (reg : ∀ (W : Y.Opens) (t : Γ(Y,W)), t • VectorSection.sectionValue m W = 0 → t = 0)
    (V : X.Opens) (hv : V ≤ j.opensRange) (r : Γ(X,V)) (zero : r • VectorSection.sectionValue s V = 0) :
    r = 0 := by
  have h := congrArg (fun x : Γ(M,V) ↦ z.hom.app (j ⁻¹ᵁ V) (pullModuleSection j M V x)) zero
  rw [pullModuleSection_smul,restrictPullMark,z.hom.app_smul,restrictChartMark z _ m hz] at h
  have hz0 : z.hom.app (j ⁻¹ᵁ V) (pullModuleSection j M V 0) = 0 := by
    change z.hom.app _ (((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app M).app V 0) = 0
    rw [map_zero,map_zero]
  have hh := reg _ (j.app V r) (h.trans hz0)
  have : IsIso (j.app V) := j.isIso_app V hv
  apply (ConcreteCategory.bijective_of_isIso (j.app V)).injective
  exact hh.trans (map_zero (j.app V).hom).symm
end TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre
end
