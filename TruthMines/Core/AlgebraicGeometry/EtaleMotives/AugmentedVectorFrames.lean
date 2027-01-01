/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.NativeVectorFrames
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free

/-! # Adjoining the scalar summand to a locally free sheaf

The projective completion of its total space uses the actual module sheaf
E ⊕ O. Frames of E extend to frames of the completion and the scalar summand
is visible as a genuine regular section, not an extra coordinate assumption. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite _root_.AlgebraicGeometry
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorTotalSpace
universe u
variable {X : Scheme.{u}} (E : X.Modules) (d : ℕ)
attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts preservesBinaryBiproduct_of_preservesBiproduct
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

abbrev augmented := E ⊞ SheafOfModules.unit X.ringCatSheaf

def scalarSummandFrame (U : X.Opens) :
    SheafOfModules.free (R := X.ringCatSheaf.over U) (ULift.{u} (Fin 1)) ≅
      (SheafOfModules.unit X.ringCatSheaf).over U :=
  nativeFrameIso U 1 ≪≫ biproductUniqueIso _

/-- An adapted frame on E ⊕ O on the same open as any prescribed frame of E. -/
def augmentFrame {U : X.Opens} (b : OpenVectorFrame E U d) :
    OpenVectorFrame (augmented E) U (d+1) := by
  let F := SheafOfModules.overFunctor X.ringCatSheaf U
  let I := ULift.{u} (Fin d)
  let J := ULift.{u} (Fin 1)
  let H := X.ringCatSheaf.over U
  let c : ULift.{u} (Fin (d+1)) ≃ I ⊕ J := Fintype.equivOfCardEq (by simp [I,J])
  have : F.Additive := { map_add := rfl }
  exact (nativeFrameIso U (d+1)).symm ≪≫
    (SheafOfModules.freeFunctor (R := H)).mapIso c.toIso ≪≫
    (SheafOfModules.freeSumIso I J).symm ≪≫ (biprod.isoCoprod _ _).symm ≪≫
    biprod.mapIso (toNativeFreeFrame E U d b) (scalarSummandFrame U) ≪≫
    (F.mapBiprod E (SheafOfModules.unit X.ringCatSheaf)).symm

theorem augmented_hasLocalFrames (he : HasLocalFrames E d) :
    HasLocalFrames (augmented E) (d+1) := by
  intro x
  obtain ⟨U,hx,⟨b⟩⟩ := he x
  exact ⟨U,hx,⟨augmentFrame E d b⟩⟩

/-- Framed affine opens of E form a common basis for E and E ⊕ O. -/
abbrev augmentOpen (U : FramedAffine E d) : FramedAffine (augmented E) (d+1) :=
  ⟨U.val,by obtain ⟨W,h,⟨e⟩⟩ := U.property; exact ⟨W,h,⟨augmentFrame E d e⟩⟩⟩

/-- The sections of the actual augmented sheaf split as vectors and scalars. -/
def augmentedSections (U : X.Opens) : Γ(augmented E,U) ≃ₗ[Γ(X,U)] Γ(E,U) × Γ(X,U) where
  toFun z := ⟨(biprod.fst : augmented E ⟶ E).val.app (op U) z,
    (biprod.snd : augmented E ⟶ _).val.app (op U) z⟩
  invFun z := (biprod.inl : E ⟶ augmented E).val.app (op U) z.1 +
    (biprod.inr : _ ⟶ augmented E).val.app (op U) z.2
  map_add' x y := Prod.ext (map_add _ x y) (map_add _ x y)
  map_smul' a x := Prod.ext (map_smul _ a x) (map_smul _ a x)
  left_inv z := congrArg (fun f : augmented E ⟶ augmented E ↦ f.val.app (op U) z)
    (biprod.total (X := E) (Y := SheafOfModules.unit X.ringCatSheaf))
  right_inv z := by
    obtain ⟨x,y⟩ := z
    let V := SheafOfModules.unit X.ringCatSheaf
    ext
    · change (biprod.fst : augmented E ⟶ E).val.app (op U) _ = x
      rw [map_add]
      change ((biprod.inl : E ⟶ augmented E) ≫ biprod.fst).val.app (op U) x +
        ((biprod.inr : V ⟶ augmented E) ≫ biprod.fst).val.app (op U) y = x
      rw [biprod.inl_fst,biprod.inr_fst]
      exact add_zero x
    · change (biprod.snd : augmented E ⟶ V).val.app (op U) _ = y
      rw [map_add]
      change ((biprod.inl : E ⟶ augmented E) ≫ biprod.snd).val.app (op U) x +
        ((biprod.inr : V ⟶ augmented E) ≫ biprod.snd).val.app (op U) y = y
      rw [biprod.inl_snd,biprod.inr_snd]
      exact zero_add y

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorTotalSpace
