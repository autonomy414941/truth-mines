/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.GradedRefinedGysin
public import TruthMines.Core.Geometry.EtaleMotives.VectorTotalSpaceBaseChange
/-! # Injectivity of pullback in arbitrary Cartesian models of a vector bundle -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.Geometry.EtaleMotives.NormalDeformation
open ChangeAmbient VectorTotalSpace Projectivization ChowPush
@[expose] public noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {k : Type u} [Field k] {T P X : Scheme.{u}}
  (E : X.Modules) (d : ℕ) (he : HasLocalFrames E d) (f : T ⟶ X)
  (u : P ⟶ VectorTotalSpace.total E d he) (q : P ⟶ T)
  (sq : IsPullback u q (VectorTotalSpace.projection E d he) f)
local notation "eT" => (Scheme.Modules.pullback f).obj E
local notation "hT" => HasLocalFrames.pullback f he
local notation "proj" => VectorTotalSpace.projection eT d hT
def vectorBaseChangeModel : VectorTotalSpace.total eT d hT ≅ P :=
  (VectorTotalSpace.ChangeBase.isPullback (f:=f) he).isoPullback ≪≫ sq.isoPullback.symm
@[reassoc] theorem vectorBaseChangeModel_over : (vectorBaseChangeModel E d he f u q sq).hom ≫ q = proj := by
  unfold vectorBaseChangeModel
  rw [Iso.trans_hom,Iso.symm_hom,Category.assoc,sq.isoPullback_inv_snd,
    (VectorTotalSpace.ChangeBase.isPullback (f:=f) he).isoPullback_hom_snd]
attribute [local instance] NormalDeformation.bundleNoetherian
variable [AlgebraicGeometry.IsNoetherian T] [AlgebraicGeometry.IsNoetherian P]
  (s : T ⟶ Spec (.of k)) [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
  [LocallyOfFiniteType q] [QuasiCompact q] [Flat q]
theorem cartesianBundle_fieldFlat_injective (p t : ℤ) (ht : t=p+d) :
    Function.Injective (fieldFlatChowPull q s (q ≫ s) rfl (pureDimension_of_cartesian sq (VectorTotalSpace.pureFibers E d he)) p t ht) := by
  let e := vectorBaseChangeModel E d he f u q sq
  have w : e.hom ≫ q = proj := vectorBaseChangeModel_over E d he f u q sq
  let v := fieldFlatChowPull e.hom (q ≫ s) (proj ≫ s) (by rw [←Category.assoc,w])
      (pureDimension_openOverField e.hom (q ≫ s)) t t (by simp)
  have H : v.comp (fieldFlatChowPull q s (q ≫ s) rfl (pureDimension_of_cartesian sq (VectorTotalSpace.pureFibers E d he)) p t ht) =
     fieldFlatChowPull proj s (proj ≫ s) rfl (VectorTotalSpace.pureFibers eT d hT) p t ht := by
    apply ChowGroup.hom_ext
    intro z
    apply congrArg (QuotientAddGroup.mk' _)
    apply Subtype.ext
    change fiberPullCycle e.hom (fiberPullCycle q z.val) = fiberPullCycle proj z.val
    rw [←fiberPullCycle_comp]
    have eqf (a b : VectorTotalSpace.total eT d hT ⟶ T) [LocallyOfFiniteType a] [QuasiCompact a]
        [LocallyOfFiniteType b] [QuasiCompact b] (h : a=b) : fiberPullCycle a z.val = fiberPullCycle b z.val := by
      subst b; rfl
    exact eqf _ _ w
  intro a b h
  apply fieldFlat_bundle_injective (d:=d) (s:=s) eT hT p t ht
  exact (DFunLike.congr_fun H a).symm.trans ((congrArg v h).trans (DFunLike.congr_fun H b))
end
end TruthMines.Core.Geometry.EtaleMotives.NormalDeformation
