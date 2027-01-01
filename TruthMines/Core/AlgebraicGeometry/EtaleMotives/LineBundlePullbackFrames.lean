/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.TensorModuleFrames
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree

/-! # Pullback of invertible scheme modules on actual trivializing opens
The slice-site frame is moved to the genuine open subscheme, pulled back by
the restricted scheme morphism and transported through the Cartesian
restriction square. This constructs a frame on the entire preimage open
for the actual sheaf pullback, not a replacement cocycle. -/

@[expose] public section

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Scheme.Modules
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
noncomputable section
universe u
variable {X Y : Scheme.{u}} {M : Y.Modules}

/-- The over-site frame is equivalently a frame on the actual open subscheme
written using pullbacks of both scheme modules. -/
def openModuleFrameEquiv (U : Y.Opens) (M : Y.Modules) :
    OpenModuleFrame M U ≃ ((Scheme.Modules.pullback U.ι).obj (SheafOfModules.unit Y.ringCatSheaf) ≅
        (Scheme.Modules.pullback U.ι).obj M) := by
  let G := (overEquiv U).functor
  let s := (overFunctorEquiv U ≪≫ restrictFunctorIsoPullback U.ι)
  let R : Y.Modules := SheafOfModules.unit Y.ringCatSheaf
  let I : (G.obj (SheafOfModules.unit (Y.ringCatSheaf.over U))) ≅ (Scheme.Modules.pullback U.ι).obj R := s.app R
  let J : G.obj (M.over U) ≅ (Scheme.Modules.pullback U.ι).obj M := s.app M
  refine { toFun := fun e ↦ I.symm ≪≫ G.mapIso e ≪≫ J
           invFun := fun e ↦ G.preimageIso (I ≪≫ e ≪≫ J.symm)
           left_inv := ?_, right_inv := ?_ }
  · intro e
    apply Iso.ext
    apply G.map_injective
    simp
  · intro e
    apply Iso.ext
    simp [Category.assoc]

def schemeModulePullbackOverIso (f : X ⟶ Y) (U : Y.Opens) (M : Y.Modules) :
    (Scheme.Modules.pullback (f ∣_ U)).obj ((Scheme.Modules.pullback U.ι).obj M) ≅
      (Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).obj ((Scheme.Modules.pullback f).obj M) :=
  (pullbackComp (f ∣_ U) U.ι).app M ≪≫ (pullbackCongr (morphismRestrict_ι f U)).app M ≪≫
    ((pullbackComp (f ⁻¹ᵁ U).ι f).app M).symm

def schemeUnitPullback (f : X ⟶ Y) :
    (Scheme.Modules.pullback f).obj (SheafOfModules.unit Y.ringCatSheaf) ≅ SheafOfModules.unit X.ringCatSheaf := by
  letI : (SheafOfModules.pushforward.{u} f.toRingCatSheafHom).IsRightAdjoint := (pullbackPushforwardAdjunction f).isRightAdjoint
  let F := Opens.map f.base
  letI : PreservesLimit (Functor.empty.{0} Y.Opens) F :=
    preservesLimit_of_preserves_limit_cone (isTerminalTop (α := Y.Opens))
      (isLimitMapConeEmptyConeEquiv _ _ |>.symm (isTerminalTop (α := X.Opens)))
  letI : (Opens.map f.base).Final := inferInstanceAs F.Final
  let φ := SheafOfModules.pullbackObjUnitToUnit (F := Opens.map f.base) f.toRingCatSheafHom
  let hφ : IsIso φ := SheafOfModules.instIsIsoPullbackObjUnitToUnitOfFinal (F := Opens.map f.base) f.toRingCatSheafHom
  exact @asIso (SheafOfModules X.ringCatSheaf) _ _ _ φ hφ

def pullbackOpenModuleFrame (f : X ⟶ Y) {U : Y.Opens} (e : OpenModuleFrame M U) :
    OpenModuleFrame ((Scheme.Modules.pullback f).obj M) (f ⁻¹ᵁ U) :=
  (openModuleFrameEquiv _ _).symm <|
    (Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).mapIso (schemeUnitPullback f).symm ≪≫
      (schemeModulePullbackOverIso f U _).symm ≪≫
      (Scheme.Modules.pullback (f ∣_ U)).mapIso (openModuleFrameEquiv U M e) ≪≫
      schemeModulePullbackOverIso f U M

theorem isRankOneSchemeModule_pullback (f : X ⟶ Y) (hM : IsRankOneSchemeModule M) :
    IsRankOneSchemeModule ((Scheme.Modules.pullback f).obj M) := by
  intro x
  obtain ⟨U,hx,⟨e⟩⟩ := hM (f x)
  exact ⟨f ⁻¹ᵁ U,hx,⟨pullbackOpenModuleFrame f e⟩⟩

end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives
