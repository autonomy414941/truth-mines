/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre.ConeCompletionFunctor

/-! # The compactified intrinsic cone is a closed subscheme of the pulled completion
For a morphism over a field factor it through its graph. The first step
gives a closed comparison, and the flat projection gives a Cartesian
comparison. This does not identify the cone of a nonflat pullback with
the pullback of a cone. -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TruthMines.Core.Geometry.EtaleMotives Projectivization NormalDeformation
namespace TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X Y Z : Scheme.{u}} (f : Y ⟶ X) (I : X.IdealSheafData) (c : ℕ)
    (h : LocallyRegularSequence I c)
local notation "J" => I.comap f
local notation "g" => ChangeAmbient.centerMap f I
local notation "E" => conormalModule I
local notation "hE" => he I c h
local notation "F" => pulledConormal f I
local notation "hF" => pulledFrames f I c h
local notation "m" => completionBaseMap g E c hE
local notation "πF" => VectorTotalSpace.completionProjection F c hF
local notation "π" => VectorTotalSpace.completionProjection E c hE
local notation "γ" => completedRefinedCone f I c h
local notation "eR" => ConeSegre.regularCompletedBundleIso I c h

private def namedCenter {B T : Scheme.{u}} (D : B.IdealSheafData) (a : T ⟶ B)
    (D' : T.IdealSheafData) (eq : D'=D.comap a) :
    D'.subscheme ⟶ D.subscheme := (eqToIso (congrArg Scheme.IdealSheafData.subscheme eq)).hom ≫ ChangeAmbient.centerMap a D

@[reassoc] private theorem namedCenter_base {B T : Scheme.{u}} (D : B.IdealSheafData) (a : T ⟶ B)
    (D' : T.IdealSheafData) (eq : D'=D.comap a) :
    namedCenter D a D' eq ≫ D.subschemeι = D'.subschemeι ≫ a := by
  subst D'
  simpa [namedCenter] using (ChangeAmbient.centerCartesian a D).w.symm

@[reassoc] private theorem namedCompletion_center {B T : Scheme.{u}} (D : B.IdealSheafData) (a : T ⟶ B)
    (D' : T.IdealSheafData) (eq : D'=D.comap a) :
    namedCompletionMap D a D' eq ≫ exceptionalToOldCenter D =
      exceptionalToOldCenter D' ≫ namedCenter D a D' eq := by
  subst D'
  simpa [namedCompletionMap,namedCenter] using segreCompletionMap_over D a

/-- Scheme-theoretic closedness for every test morphism over a field,
including nonflat tests and generically nonreduced schemes. -/
theorem completedRefinedCone_closed_overField {k : Type u} [Field k] (s : Y ⟶ Spec (.of k)) (t : X ⟶ Spec (.of k))
    [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s] [IsSeparated t] (et : f ≫ t=s) :
    IsClosedImmersion γ := by
  let u := pullback.snd s t
  let b := pullback.lift (𝟙 Y) f (by simp [et] : (𝟙 Y) ≫ s=f ≫ t)
  have bu : b ≫ u=f := pullback.lift_snd ..
  let D := I.comap u
  have ec : J=D.comap b := by rw [←Scheme.IdealSheafData.comap_comp,bu]
  let p := pullback.fst s t
  have : IsClosedImmersion (b ≫ p) := by rw [show b ≫ p=𝟙 Y from pullback.lift_fst ..]; infer_instance
  let : IsClosedImmersion b := IsClosedImmersion.of_comp b p
  let L := namedCompletionMap D b J ec
  let : IsClosedImmersion L := namedCompletionMap_closed D b J ec
  let v := namedCenter D b J ec
  let w := ChangeAmbient.centerMap u I
  have vw : v ≫ w=g := by
    apply (cancel_mono I.subschemeι).mp
    rw [Category.assoc,←(ChangeAmbient.centerCartesian u I).w,←Category.assoc,namedCenter_base,Category.assoc,bu]
    exact (ChangeAmbient.centerCartesian f I).w
  let sq := segreCompletionMap_cartesian I u
  have er : eR.inv ≫ exceptionalToOldCenter I=π := by
    rw [←ConeSegre.regularCompletedBundleIso_over I c h,Iso.inv_hom_id_assoc]
  have ht : (m ≫ eR.inv) ≫ exceptionalToOldCenter I = (πF ≫ v) ≫ w := by
    rw [Category.assoc,er,completionBaseMap_over,Category.assoc,vw]
  let k₀ := sq.lift (m ≫ eR.inv) (πF ≫ v) ht
  have eq : γ ≫ k₀ = L := by
    apply sq.hom_ext
    · rw [Category.assoc,sq.lift_fst,←Category.assoc,completedRefinedCone_toOriginal,Category.assoc,
        Iso.hom_inv_id,Category.comp_id]
      have hh := namedCompletionMap_comp I u D rfl b J ec f bu rfl
      simpa [L,namedCompletionMap] using hh.symm
    · rw [Category.assoc,sq.lift_snd,←Category.assoc,completedRefinedCone_toCenter,namedCompletion_center]
  let := noetherianOverField s
  let sZ := (J).subschemeι ≫ s
  let := noetherianOverField sZ
  let : (J).subscheme.IsSeparated := ⟨by rw [←terminal.comp_from sZ]; infer_instance⟩
  let A := VectorTotalSpace.augmented F
  let ha := VectorTotalSpace.augmented_hasLocalFrames F c hF
  let : IsProper πF := ((Relative.isPolarizedBundle A c ha sZ).proper_flat _ _ _ _ _).1
  let : (VectorTotalSpace.completion F c hF).IsSeparated := ⟨by rw [←terminal.comp_from πF]; infer_instance⟩
  let : IsClosedImmersion (γ ≫ k₀) := eq.symm ▸ inferInstanceAs (IsClosedImmersion L)
  exact IsClosedImmersion.of_comp γ k₀
end TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
end
