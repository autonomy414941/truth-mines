/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.MarkedFrameChartPath
public import TruthMines.Core.AlgebraicGeometry.SchemeModuleKernelSections
/-! # Scheme module isomorphisms respecting a global section
Elementary bookkeeping for the successive graded, open, and closed chart
maps below.  The mark need not generate the module. -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TruthMines.Core.AlgebraicGeometry.EtaleMotives Projectivization
namespace TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
structure MarkIso {X : Scheme.{u}} {M N : X.Modules} (m : Γ(M,⊤)) (n : Γ(N,⊤)) where
  iso : M ≅ N
  marked : iso.hom.app ⊤ m = n
namespace MarkIso
variable {X Y : Scheme.{u}} {M N P : X.Modules} {m : Γ(M,⊤)} {n : Γ(N,⊤)} {p : Γ(P,⊤)}
def trans (a : MarkIso m n) (b : MarkIso n p) : MarkIso m p :=
  ⟨a.iso ≪≫ b.iso,(congrArg (b.iso.hom.app ⊤) a.marked).trans b.marked⟩
def symm (a : MarkIso m n) : MarkIso n m := by
  refine ⟨a.iso.symm,?_⟩
  exact (congrArg (a.iso.inv.app ⊤) a.marked.symm).trans
    (((SchemeModuleSections.sectionEval X ⊤).mapIso a.iso).hom_inv_id_apply m)
def pull (j : Y ⟶ X) (a : MarkIso m n) :
    MarkIso (pullModuleSection j M ⊤ m) (pullModuleSection j N ⊤ n) :=
  ⟨(Scheme.Modules.pullback j).mapIso a.iso,(pullModuleSection_natural j a.iso.hom ⊤ m).symm.trans
    (congrArg (pullModuleSection j N ⊤) a.marked)⟩
theorem pull_global_top (j : Y ⟶ X) (M : X.Modules) (m : Γ(M,⊤)) :
    pullSections j ⊤ ⊤ le_rfl m = pullModuleSection j M ⊤ m := pullSections_full j M ⊤ m
def comp {Z : Scheme.{u}} (f : Z ⟶ Y) (g : Y ⟶ X) (M : X.Modules) (m : Γ(M,⊤)) :
    MarkIso (pullModuleSection f _ ⊤ (pullModuleSection g M ⊤ m))
      (pullModuleSection (f ≫ g) M ⊤ m) := by
  refine ⟨(Scheme.Modules.pullbackComp f g).app M,?_⟩
  change ((Scheme.Modules.pullbackComp f g).hom.app M).app ⊤ _ = _
  simpa only [pull_global_top] using
    (pullSections_comp_hom f g M ⊤ ⊤ ⊤ le_rfl le_rfl m)
def cong {f g : Y ⟶ X} (e : f = g) (M : X.Modules) (m : Γ(M,⊤)) :
    MarkIso (pullModuleSection f M ⊤ m) (pullModuleSection g M ⊤ m) := by
  refine ⟨(Scheme.Modules.pullbackCongr e).app M,?_⟩
  subst g
  rfl
def path {Z W : Scheme.{u}} (j : Z ⟶ Y) (k : Y ⟶ X) (a : Z ⟶ W) (b : W ⟶ X)
    (h : j ≫ k = a ≫ b) (M : X.Modules) (m : Γ(M,⊤)) :
    MarkIso (pullModuleSection j _ ⊤ (pullModuleSection k M ⊤ m))
      (pullModuleSection a _ ⊤ (pullModuleSection b M ⊤ m)) :=
  ((comp j k M m).trans (cong h M m)).trans (comp a b M m).symm
end MarkIso
end TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre
end
