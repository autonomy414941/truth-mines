/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.RefinedPairTower
/-! # Injective flat pullback to the common pair of normal bundles -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.Geometry.EtaleMotives.NormalDeformation
open ChangeAmbient ChowPush
@[expose] public noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {k : Type u} [Field k] {X Y S : Scheme.{u}} (f : S ⟶ X) (I : X.IdealSheafData)
  (r : ℕ) (hr : LocallyRegularSequence I r) (g : S ⟶ Y) (J : Y.IdealSheafData)
  (d : ℕ) (hd : LocallyRegularSequence J d)
local notation "iA" => (I.comap f).subschemeι
local notation "iB" => (J.comap g).subschemeι
local notation "pB" => pulledNormalProjection g J d hd
local notation "nB" => refinedNormalOver g J d hd
local notation "j" => (I.comap (nB ≫ f)).subschemeι
local notation "v" => firstNormalCenterProjection f I g J d hd
local notation "pA" => pulledNormalProjection (nB ≫ f) I r hr
local notation "e" => testBundleOverIso nB f I r hr
local notation "P" => refinedBundlePair f I r hr g J d hd
local notation "Q" => refinedPairProjection f I r hr g J d hd
theorem refinedPair_as_tower : Q = (e).inv ≫ pA ≫ v := by
  apply (cancel_epi (e).hom).mp
  simp only [Iso.hom_inv_id_assoc,secondBundle_comp_toCommon]
instance refinedPairProjection_flat : Flat Q := by rw [refinedPair_as_tower]; infer_instance
instance refinedPairProjection_lft : LocallyOfFiniteType Q := by rw [refinedPair_as_tower]; infer_instance
instance refinedPairProjection_qc : QuasiCompact Q := by rw [refinedPair_as_tower]; infer_instance
variable (s : S ⟶ Spec (.of k)) [AlgebraicGeometry.IsNoetherian S]
  [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
attribute [local instance] NormalDeformation.centerNoetherian NormalDeformation.bundleNoetherian
local notation "sW" => pullback.snd iA iB ≫ iB ≫ s
local notation "ha" => VectorTotalSpace.pureFibers _ r (pulledFrames (nB ≫ f) I r hr)
local notation "hb" => pureDimension_of_cartesian (firstNormalCenter_cartesian f I g J d hd)
  (VectorTotalSpace.pureFibers _ d (pulledFrames g J d hd))
local instance : AlgebraicGeometry.IsNoetherian (pullback iA iB) := noetherian_of_immersion (pullback.snd iA iB)
include s in
theorem refinedPair_pure : FibersOfPureDimension Q (d+r) := by
  have transport (a b : P ⟶ pullback iA iB) [LocallyOfFiniteType a] [LocallyOfFiniteType b] (w : a=b) :
      FibersOfPureDimension b (d+r) → FibersOfPureDimension a (d+r) := by subst b; exact id
  apply transport Q ((e).inv ≫ pA ≫ v) (refinedPair_as_tower f I r hr g J d hd)
  simpa only [Nat.add_zero] using FibersOfPureDimension.comp (e).inv (pA ≫ v)
    (FibersOfPureDimension.comp pA v hb ha) (pureDimension_openOverField (e).inv (pA ≫ v ≫ sW))
/-- Both relative dimensions are geometric and the bundle pullback is actually
injective; no independence, expected codimension, or purity of the base is assumed. -/
theorem refinedPair_flat_injective (p t : ℤ) (ht : t=p+(d+r : ℕ)) :
    Function.Injective (fieldFlatChowPull Q sW _ rfl
      (refinedPair_pure f I r hr g J d hd s) p t ht) := by
  let U := fieldFlatChowPull v sW _ rfl hb p (p+d) rfl
  let V := fieldFlatChowPull pA (v ≫ sW) _ rfl ha (p+d) t (by push_cast at ht; omega)
  let E := fieldFlatChowPull (e).hom (Q ≫ sW) (pA ≫ v ≫ sW)
    (secondBundle_comp_toCommon_assoc f I r hr g J d hd sW)
    (pureDimension_openOverField (e).hom (Q ≫ sW)) t t (by simp)
  have H : E.comp (fieldFlatChowPull Q sW _ rfl (refinedPair_pure f I r hr g J d hd s) p t ht)
        = V.comp U := by
    apply ChowGroup.hom_ext
    intro z
    apply congrArg (QuotientAddGroup.mk' _)
    apply Subtype.ext
    change fiberPullCycle (e).hom (fiberPullCycle Q z.val) = fiberPullCycle pA (fiberPullCycle v z.val)
    exact fiberPullCycle_comp_of_square (e).hom Q pA v (secondBundle_comp_toCommon f I r hr g J d hd) z.val
  intro a b h
  apply firstNormalCenter_pull_injective f I g J d hd s p
  apply fieldFlat_bundle_injective (s:=v ≫ sW) (d:=r) _ (pulledFrames (nB ≫ f) I r hr)
    (p+d) t (by push_cast at ht; omega)
  exact (DFunLike.congr_fun H a).symm.trans ((congrArg E h).trans (DFunLike.congr_fun H b))
end
end TruthMines.Core.Geometry.EtaleMotives.NormalDeformation
