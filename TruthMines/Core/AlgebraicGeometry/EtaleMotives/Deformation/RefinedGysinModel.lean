/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.ExcessConeEmbedding
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.ProperRefinedGysin

/-! # Refined Gysin in any Cartesian model of the pulled normal bundle
A representation-independent characterization allows the two regular
immersions of an excess square to be tested on a common deformation and
the same centre, without requiring flatness of the further test. -/
open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry Opposite TopologicalSpace
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation.ChangeAmbient
open Projectivization VectorTotalSpace ChowPush
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {K : Type u} [Field K]
attribute [local instance] NormalDeformation.centerNoetherian NormalDeformation.bundleNoetherian

theorem cone_field_of_over {Y : Scheme.{u}} (J : Y.IdealSheafData) (s : Y ⟶ Spec (.of K)) {B : Scheme.{u}} (π : B ⟶ J.subscheme) (j : globalNormalCone J ⟶ B)
    (w : j ≫ π = normalConeToCenter J) :
    j ≫ π ≫ J.subschemeι ≫ s = (globalConeInclusion J ≫ globalToOriginal J) ≫ s := by
  calc
    _ = (j ≫ π) ≫ J.subschemeι ≫ s := (Category.assoc ..).symm
    _ = (normalConeToCenter J ≫ J.subschemeι) ≫ s := by rw [w,Category.assoc]
    _ = _ := congrArg (· ≫ s) (normalConeToCenter_ambient J)


section
variable {X Y : Scheme.{u}} (f : Y ⟶ X) (I : X.IdealSheafData) (r : ℕ) (h : LocallyRegularSequence I r)
local notation "J" => I.comap f
local notation "piN" => pulledNormalProjection f I r h
local notation "cen" => centerMap f I
local notation "eC" => refinedConeEmbedding f I r h
local notation "sC" => globalConeInclusion (J) ≫ globalToOriginal (J)
local notation "bc" => VectorTotalSpace.ChangeBase.baseChangeMap (f:=cen) (he I r h)
variable (s : Y ⟶ Spec (.of K)) [_root_.AlgebraicGeometry.IsNoetherian Y]
  [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
local notation "sc" => Scheme.IdealSheafData.subschemeι (J) ≫ s
variable (B : (I.comap f).subscheme.Modules) (hb : HasLocalFrames B r)
local notation "π" => VectorTotalSpace.projection B r hb
local notation "V" => VectorTotalSpace.total B r hb
variable (b : VectorTotalSpace.total B r hb ⟶ VectorTotalSpace.total (conormalModule I) r (he I r h))
  (cart : IsPullback b (VectorTotalSpace.projection B r hb) (bundleProjection I r h) (centerMap f I))
  (e : globalNormalCone (I.comap f) ⟶ VectorTotalSpace.total B r hb) [IsProper e]
  (toBase : e ≫ VectorTotalSpace.projection B r hb = normalConeToCenter (I.comap f))
  (toOriginal : e ≫ b = coneMap f I ≫ regularConeMap I r h)

include cart toOriginal in
set_option maxHeartbeats 560000 in
/-- Pulling Gysin into any honest Cartesian vector-bundle model recovers
the closed push of the same specialization on the normal cone. -/
theorem flatPull_refinedGysin_model (p : ℤ) (a : ChowGroup (.ofField s) (p+r)) :
    chowFlatPull (π) (sc) (pureFibers B r hb) p (refinedGysin f I r h s p a) =
      properChowPushOver e ((π) ≫ sc) ((sC) ≫ s) (cone_field_of_over (J) s (π) e toBase) (p+r)
        (specializationToNormalCone s (J) (p+r) a) := by
  let H := VectorTotalSpace.ChangeBase.isPullback (f:=cen) (he I r h)
  let m := (H.isoIsPullback _ _ cart).hom
  let : IsIso m := inferInstanceAs (IsIso (H.isoIsPullback _ _ cart).hom)
  have mp : m ≫ π = piN := H.isoIsPullback_hom_snd _ _ cart
  have mb : m ≫ b = bc := H.isoIsPullback_hom_fst _ _ cart
  have me : eC ≫ m = e := by
    apply cart.hom_ext
    · rw [Category.assoc,mb,refinedConeEmbedding_original,toOriginal]
    · rw [Category.assoc,mp,refinedConeEmbedding_over,toBase]
  have mf : m ≫ (π) ≫ sc = (piN) ≫ sc := (Category.assoc ..).symm.trans (congrArg (· ≫ sc) mp)
  have sq : IsPullback m (piN) (π) (𝟙 _) := IsPullback.of_horiz_isIso ⟨mp.trans (Category.comp_id _).symm⟩
  let w := refinedGysin f I r h s p a
  have F := DFunLike.congr_fun (properFlatOver m (piN) (π) (𝟙 _) sq (sc) (sc) (Category.id_comp _) mf
    (pureFibers _ _ (pulledFrames f I r h)) (pureFibers B r hb) p) w
  simp only [AddMonoidHom.comp_apply,properChowPush_id,AddMonoidHom.id_apply] at F
  rw [←F]
  change properChowPushOver m ((π) ≫ sc) ((piN) ≫ sc) mf (p+r)
    (chowFlatPull (piN) (sc) _ p (refinedGysin f I r h s p a)) = _
  rw [flatPull_refinedGysin]
  let z := specializationToNormalCone s (J) (p+r) a
  have cq : (eC ≫ m) ≫ (π) ≫ sc = (sC) ≫ s := (congrArg (· ≫ (π) ≫ sc) me).trans (cone_field_of_over (J) s (π) e toBase)
  have C := DFunLike.congr_fun (properComp (eC) m ((sC) ≫ s) ((piN) ≫ sc) ((π) ≫ sc)
    (refinedConeEmbedding_over_field f I r h s) mf cq (p+r)) z
  refine C.trans ?_
  exact DFunLike.congr_fun (properPushOver_congr me ((π) ≫ sc) ((sC) ≫ s) cq (cone_field_of_over (J) s (π) e toBase) (p+r)) z


end
end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation.ChangeAmbient
