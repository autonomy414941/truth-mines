/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.NativeVectorFrames
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.LineBundlePullbackFrames

/-! # Pullback of Zariski frames in fixed finite rank

A frame on an open of the target transports to a frame of the actual
pullback sheaf on the whole inverse image, without assumptions on the
morphism. All the identifications use the sheaf pullback, not a transition
matrix standing in for it. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry Scheme.Modules
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization
universe u
variable {X Y : Scheme.{u}} {E : Y.Modules} {d : ℕ}
attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts
  preservesBinaryBiproducts_of_preservesBinaryCoproducts
set_option backward.isDefEq.respectTransparency false

abbrev finiteFreeModule (X : Scheme.{u}) (d : ℕ) : X.Modules :=
  ⨁ fun _ : Fin d ↦ SheafOfModules.unit X.ringCatSheaf

def pullbackFiniteFree (f : X ⟶ Y) (d : ℕ) :
    (Scheme.Modules.pullback f).obj (finiteFreeModule Y d) ≅ finiteFreeModule X d :=
  Functor.mapBiproduct (Scheme.Modules.pullback f) _ ≪≫
    biproduct.mapIso (fun _ ↦ schemeUnitPullback f)

def sliceFiniteFree (U : Y.Opens) (d : ℕ) :
    (overEquiv U).functor.obj (⨁ (fun _ : Fin d ↦ SheafOfModules.unit (Y.ringCatSheaf.over U))) ≅
      (Scheme.Modules.pullback U.ι).obj (finiteFreeModule Y d) := by
  let G := (overEquiv U).functor
  let R : Y.Modules := SheafOfModules.unit Y.ringCatSheaf
  let t := overFunctorEquiv U ≪≫ restrictFunctorIsoPullback U.ι
  have : G.Additive := Functor.additive_of_preservesBinaryBiproducts _
  exact Functor.mapBiproduct G _ ≪≫ biproduct.mapIso (fun _ ↦ t.app R) ≪≫
    (Functor.mapBiproduct (Scheme.Modules.pullback U.ι) _).symm

/-- Frames on the slice site and frames on the actual open subscheme agree. -/
def openVectorFrameOverEquiv (U : Y.Opens) (E : Y.Modules) (d : ℕ) :
    OpenVectorFrame E U d ≃
      ((Scheme.Modules.pullback U.ι).obj (finiteFreeModule Y d) ≅ (Scheme.Modules.pullback U.ι).obj E) := by
  let G := (overEquiv U).functor
  let I := sliceFiniteFree U d
  let J := (overFunctorEquiv U ≪≫ restrictFunctorIsoPullback U.ι).app E
  refine { toFun := fun e ↦ I.symm ≪≫ G.mapIso e ≪≫ J
           invFun := fun e ↦ G.preimageIso (I ≪≫ e ≪≫ J.symm)
           left_inv := ?_, right_inv := ?_ }
  · intro e; apply Iso.ext; apply G.map_injective; simp
  · intro e; apply Iso.ext; simp

/-- Pull a frame back along any scheme morphism on its entire inverse-image open. -/
def pullbackFrame (f : X ⟶ Y) {U : Y.Opens} (e : OpenVectorFrame E U d) :
    OpenVectorFrame ((Scheme.Modules.pullback f).obj E) (f ⁻¹ᵁ U) d :=
  (openVectorFrameOverEquiv _ _ _).symm <|
    (Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).mapIso (pullbackFiniteFree f d).symm ≪≫
      (schemeModulePullbackOverIso f U _).symm ≪≫
      (Scheme.Modules.pullback (f ∣_ U)).mapIso (openVectorFrameOverEquiv U E d e) ≪≫
      schemeModulePullbackOverIso f U E

theorem HasLocalFrames.pullback (f : X ⟶ Y) (h : HasLocalFrames E d) :
    HasLocalFrames ((Scheme.Modules.pullback f).obj E) d := by
  intro x
  obtain ⟨U,hx,⟨e⟩⟩ := h (f x)
  exact ⟨f ⁻¹ᵁ U,hx,⟨pullbackFrame f e⟩⟩

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization
