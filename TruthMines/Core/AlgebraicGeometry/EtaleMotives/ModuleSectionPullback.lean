/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-! # Pullback of actual sections of a sheaf of modules
The unit of the scheme-module adjunction induces the semilinear section
map on every inverse-image open, with restriction and naturality. -/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
universe u
variable {X Y : Scheme.{u}} {M N : Y.Modules}

def pullModuleSection (f : X ⟶ Y) (M : Y.Modules) (U : Y.Opens) (m : Γ(M,U)) :
    Γ((Scheme.Modules.pullback f).obj M, f ⁻¹ᵁ U) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).app U m

theorem pullModuleSection_smul (f : X ⟶ Y) (U : Y.Opens) (a : Γ(Y,U)) (m : Γ(M,U)) :
    pullModuleSection f M U (a • m) = f.app U a • pullModuleSection f M U m :=
  ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).app_smul a m

theorem pullModuleSection_restrict (f : X ⟶ Y) {U V : Y.Opens} (h : V ≤ U) (m : Γ(M,U)) :
    pullModuleSection f M V (M.presheaf.map (homOfLE h).op m) =
      ((Scheme.Modules.pullback f).obj M).presheaf.map ((Opens.map f.base).map (homOfLE h)).op (pullModuleSection f M U m) := by
  let t := (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M
  have ht := t.mapPresheaf.naturality (homOfLE h).op
  exact congrArg (fun k : Γ(M,U) ⟶ Γ((Scheme.Modules.pushforward f).obj ((Scheme.Modules.pullback f).obj M),V) ↦ k m) ht

theorem pullModuleSection_natural (f : X ⟶ Y) (b : M ⟶ N) (U : Y.Opens) (m : Γ(M,U)) :
    pullModuleSection f N U (b.app U m) =
      ((Scheme.Modules.pullback f).map b).app (f ⁻¹ᵁ U) (pullModuleSection f M U m) := by
  have h := (Scheme.Modules.pullbackPushforwardAdjunction f).unit.naturality b
  exact congrArg (fun k : M ⟶ (Scheme.Modules.pushforward f).obj ((Scheme.Modules.pullback f).obj N) ↦ k.app U m) h

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
