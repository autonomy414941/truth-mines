/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.EtaleMotives.Deformation.ConormalOpen
public import TruthMines.Core.Geometry.EtaleMotives.ModuleSectionPullback

/-! # The functorial map of conormal sheaves
For the scheme-theoretic inverse image of a closed centre, pullback of
functions in its ideal restricts to a map from the pullback ideal to the
inverse-image ideal. Restricting this map to the closed fibre gives the
canonical conormal comparison without a flatness assumption. -/
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace TruthMines.Core.Geometry.EtaleMotives.NormalDeformation
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
namespace ChangeAmbient
variable {X Y : Scheme.{u}} (f : Y ⟶ X) (I : X.IdealSheafData)

abbrev idealEquation {W : Scheme.{u}} (K : W.IdealSheafData) :=
  SheafOfModules.unitToPushforwardObjUnit K.subschemeι.toRingCatSheafHom

abbrev pullFunctions := SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom

private theorem transport_vanish {B A : Scheme.{u}} {a b : B ⟶ A} (h : a = b)
    (U : A.Opens) (x : Γ(A,U)) (hz : a.app U x = 0) : b.app U x = 0 := by
  subst b
  exact hz

theorem idealAdjoint_vanish :
    (kernel.ι (idealEquation I) ≫ pullFunctions f) ≫
      (Scheme.Modules.pushforward f).map (idealEquation (I.comap f)) = 0 := by
  apply SheafOfModules.Hom.ext
  ext U x
  let A := U.unop
  let y : Γ(X,A) := (kernel.ι (idealEquation I)).val.app U x
  have hz : I.subschemeι.app A y = 0 :=
    congrArg (fun k ↦ k.val.app U x) (kernel.condition (idealEquation I))
  change (I.comap f).subschemeι.app (f ⁻¹ᵁ A) (f.app A y) = 0
  have ht : (centerMap f I ≫ I.subschemeι).app A y = 0 := by
    rw [Scheme.Hom.comp_app, CommRingCat.comp_apply, hz, map_zero]
  exact transport_vanish (centerCartesian f I).w.symm A y ht

instance push_zero : (Scheme.Modules.pushforward f).PreservesZeroMorphisms where
  map_zero _ _ := rfl

/-- Pullback of ambient functions carries ideal sections into the
scheme-theoretic inverse-image ideal. -/
def idealAdjoint :
    ambientIdealModule I ⟶ (Scheme.Modules.pushforward f).obj (ambientIdealModule (I.comap f)) :=
  kernel.lift _ (kernel.ι (idealEquation I) ≫ pullFunctions f) (idealAdjoint_vanish f I) ≫
    (PreservesKernel.iso (Scheme.Modules.pushforward f) (idealEquation (I.comap f))).inv

@[reassoc] theorem idealAdjoint_inclusion :
    idealAdjoint f I ≫ (Scheme.Modules.pushforward f).map (kernel.ι (idealEquation (I.comap f))) =
      kernel.ι (idealEquation I) ≫ pullFunctions f := by
  rw [idealAdjoint,Category.assoc,PreservesKernel.iso_inv_ι,kernel.lift_ι]

/-- Multiplication of locally pulled functions into the inverse-image ideal. -/
def pullAmbientIdeal :
    (Scheme.Modules.pullback f).obj (ambientIdealModule I) ⟶ ambientIdealModule (I.comap f) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).symm (idealAdjoint f I)

theorem pullAmbientIdeal_unit (U : X.Opens) (x : Γ(ambientIdealModule I,U)) :
    (pullAmbientIdeal f I).app (f ⁻¹ᵁ U) (pullModuleSection f _ U x) = (idealAdjoint f I).app U x := by
  have e := ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).apply_symm_apply (idealAdjoint f I)
  change _ = _ at e
  exact congrArg (fun k ↦ k.app U x) e

/-- The canonical map on the two actual conormal modules in a Cartesian
square of a closed immersion. -/
def pullConormal :
    (Scheme.Modules.pullback (centerMap f I)).obj (conormalModule I) ⟶ conormalModule (I.comap f) :=
  ((Scheme.Modules.pullbackComp (centerMap f I) I.subschemeι).app _).hom ≫
    ((Scheme.Modules.pullbackCongr (centerCartesian f I).w.symm).app _).hom ≫
    ((Scheme.Modules.pullbackComp (I.comap f).subschemeι f).app _).inv ≫
    (Scheme.Modules.pullback (I.comap f).subschemeι).map (pullAmbientIdeal f I)

end ChangeAmbient
end
end TruthMines.Core.Geometry.EtaleMotives.NormalDeformation
