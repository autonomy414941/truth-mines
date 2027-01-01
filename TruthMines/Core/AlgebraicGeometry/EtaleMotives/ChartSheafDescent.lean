/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChartDescentLimit
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.OpenSectionAdjunction
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Mathlib.Algebra.Category.ModuleCat.Limits

/-! # Effective gluing from a diagram of direct images

The global sheaf is the limit in the existing category of scheme modules.
On an open chart, the intersection maps that cover this chart become
isomorphisms on sections. The local adjoint of the limit projection is
therefore an isomorphism; it is not additional structure in the input. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry Opposite
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChartDescent
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {J : Type u} [SemilatticeInf J] {Y : Scheme.{u}}
  (D : Jᵒᵖ ⥤ Y.Modules)

/-- Taking a limit of chart sheaves recovers the local sections at a fixed
chart, provided its intersections do not change those sections. -/
theorem isIso_limit_sections (i : J) (W : Y.Opens)
    (h : ∀ j : J, IsIso ((D.map (homOfLE (inf_le_right : i ⊓ j ≤ j)).op).app W)) :
    IsIso ((limit.π D (op i)).app W) := by
  let ev := SheafOfModules.evaluation (R := Y.ringCatSheaf) (op W)
  let G := ev ⋙ forget₂ _ Ab
  have hs : PreservesLimitsOfShape Jᵒᵖ ev := SheafOfModules.evaluationPreservesLimitsOfShape _ _ _
  have hv : PreservesLimit D ev := hs.preservesLimit
  have hc : PreservesLimit D G := comp_preservesLimit (K := D) ev _
  exact isIso_projection (D ⋙ G) i h (G.mapCone (limit.cone D)) (hc.preserves (limit.isLimit D)).some

/-- If the ith component is a chart direct image, its sheaf is recovered by
restriction of the global limit, not merely at closed points or on stalks. -/
def chartPullbackIso (i : J) {A : Scheme.{u}} (j : A ⟶ Y) [IsOpenImmersion j]
    (L : A.Modules) (e : D.obj (op i) ≅ (Scheme.Modules.pushforward j).obj L)
    (h : ∀ W : Y.Opens, W ≤ j.opensRange →
      ∀ t : J, IsIso ((D.map (homOfLE (inf_le_right : i ⊓ t ≤ t)).op).app W)) :
    (Scheme.Modules.pullback j).obj (limit D) ≅ L := by
  let f := limit.π D (op i) ≫ e.hom
  have : IsIso (((Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv _ _).symm f) := by
    apply (isIso_chartAdjoint_iff j f).mpr
    intro W hW
    have := isIso_limit_sections D i W (h W hW)
    change IsIso ((limit.π D (op i)).app W ≫ e.hom.app W)
    infer_instance
  exact asIso (((Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv _ _).symm f)

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChartDescent
