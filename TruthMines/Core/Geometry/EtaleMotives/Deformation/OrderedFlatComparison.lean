/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.OrderedBundleModel
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.RefinedPairInjective
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.RefinedFirstCone
/-! # The common flat pull is the ordered double flat pull along the actual tower -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.Geometry.EtaleMotives.NormalDeformation
open ChangeAmbient ChowPush
@[expose] public noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {k : Type u} [Field k]

private theorem flatSquareAt {P T Y X : Scheme.{u}} [AlgebraicGeometry.IsNoetherian P]
    [AlgebraicGeometry.IsNoetherian T] [AlgebraicGeometry.IsNoetherian Y] [AlgebraicGeometry.IsNoetherian X]
    (l : P ⟶ T) (q : P ⟶ Y) (j : T ⟶ X) (i : Y ⟶ X)
    [IsProper i] [IsProper l] [Flat j] [Flat q] [LocallyOfFiniteType j] [QuasiCompact j]
    [LocallyOfFiniteType q] [QuasiCompact q] (sq : IsPullback l q j i)
    (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] (v : Y ⟶ Spec (.of k)) [LocallyOfFiniteType v]
    (z : P ⟶ Spec (.of k)) [LocallyOfFiniteType z] (hi : i ≫ s=v)
    (hl : l ≫ j ≫ s=z) (hq : q ≫ v=z) {r : ℕ}
    (dq : FibersOfPureDimension q r) (dj : FibersOfPureDimension j r)
    (p t : ℤ) (w : t=p+r) (a : ChowGroup (.ofField v) p) :
    properChowPushOver l (j ≫ s) z hl t (fieldFlatChowPull q v z hq dq p t w a) =
      fieldFlatChowPull j s _ rfl dj p t w (properChowPushOver i s v hi p a) := by
  subst t; subst v; subst z
  exact DFunLike.congr_fun (properFlat_chow_square sq s dj p) a

variable {X Y S : Scheme.{u}} [AlgebraicGeometry.IsNoetherian S]
  (s : S ⟶ Spec (.of k)) [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
  (f : S ⟶ X) (I : X.IdealSheafData) (r : ℕ) (hr : LocallyRegularSequence I r)
  (g : S ⟶ Y) (J : Y.IdealSheafData) (d : ℕ) (hd : LocallyRegularSequence J d)
attribute [local instance] NormalDeformation.centerNoetherian NormalDeformation.bundleNoetherian
  testCenter_flat testCenter_lft testCenter_qc
local notation "iA" => (I.comap f).subschemeι
local notation "iB" => (J.comap g).subschemeι
local notation "pB" => pulledNormalProjection g J d hd
local notation "nB" => refinedNormalOver g J d hd
local notation "fB" => iB ≫ f
local notation "fN" => pB ≫ fB
local notation "jB" => (I.comap fB).subschemeι
local notation "j" => (I.comap fN).subschemeι
local notation "π" => pulledNormalProjection fN I r hr
local notation "w" => testCenterMap pB fB I
local notation "o" => orderedCenterToCommon f I g J
local notation "e" => orderedBundleModel f I r hr g J d hd
local notation "P" => refinedPairProjection f I r hr g J d hd
local notation "sR" => pullback.fst iA iB ≫ iA ≫ s
local notation "sO" => jB ≫ iB ≫ s
local notation "sO'" => j ≫ pB ≫ iB ≫ s
local notation "hq" => VectorTotalSpace.pureFibers _ r (pulledFrames fN I r hr)
local notation "hw" => testCenter_pure pB fB I (VectorTotalSpace.pureFibers _ d (pulledFrames g J d hd))
local notation "hP" => refinedPair_pure f I r hr g J d hd s
local instance : AlgebraicGeometry.IsNoetherian (pullback iA iB) := noetherian_of_immersion (pullback.fst iA iB)
theorem orderedBundle_field : (e).hom ≫ P ≫ sR = π ≫ sO' := by
  calc
    _ = (π ≫ w) ≫ (o).hom ≫ sR := (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ sR) (orderedBundle_center_square f I r hr g J d hd).w) |>.trans (Category.assoc _ _ _)
    _ = (π ≫ w) ≫ sO := congrArg ((π ≫ w) ≫ ·) (orderedCenterToCommon_field f I g J s)
    _ = _ := (Category.assoc _ _ _).trans (congrArg (π ≫ ·) (testCenter_field pB fB I (iB ≫ s)))
theorem orderedBundle_flatComparison (p t : ℤ) (et : t=(p+d)+r)
    (x : ChowGroup (.ofField sO) p) :
    fieldFlatChowPull P sR _ rfl hP p t (by push_cast; omega)
      (properChowPushOver (o).hom sR sO (orderedCenterToCommon_field f I g J s) p x) =
    properChowPushOver (e).hom (P ≫ sR) (π ≫ sO') (orderedBundle_field s f I r hr g J d hd) t
      (fieldFlatChowPull π sO' _ rfl hq (p+d) t et
        (fieldFlatChowPull w sO sO' (testCenter_field pB fB I (iB≫s)) hw p (p+d) rfl x)) := by
  have sq := orderedBundle_center_square f I r hr g J d hd
  have ho : (o).hom ≫ sR = sO := orderedCenterToCommon_field f I g J s
  have hFull : (π ≫ w) ≫ sO = π ≫ sO' := by rw [Category.assoc,testCenter_field]
  have ht : t=p+(d+r:ℕ) := by push_cast; omega
  have H := flatSquareAt (e).hom (π≫w) P (o).hom sq sR sO (π≫sO') ho
    (orderedBundle_field s f I r hr g J d hd) hFull
    (FibersOfPureDimension.comp π w hw hq) hP p t ht x
  refine H.symm.trans (congrArg _ ?_)
  obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
  apply congrArg (QuotientAddGroup.mk' _)
  exact Subtype.ext (fiberPullCycle_comp π w a.val)
end
end TruthMines.Core.Geometry.EtaleMotives.NormalDeformation
