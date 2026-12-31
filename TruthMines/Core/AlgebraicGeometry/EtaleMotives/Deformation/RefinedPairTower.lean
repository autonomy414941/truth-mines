/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.GradedRefinedGysin
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.FlatRefinedGysin
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.VistoliInterchange
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorTotalSpaceBaseChange

/-! # Genuine common support for two ordered refined Gysin operations -/
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
open ChangeAmbient ChowPush
@[expose] public noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {k : Type u} [Field k] {S X Y : Scheme.{u}}
variable (f : S ⟶ X) (I : X.IdealSheafData) (g : S ⟶ Y) (J : Y.IdealSheafData)
local notation "a" => I.comap f
local notation "b" => J.comap g
local notation "iA" => (I.comap f).subschemeι
local notation "iB" => (J.comap g).subschemeι
local notation "v" => (I.comap (iB ≫ f)).subschemeι
/-- Both orders are transported to a single scheme-theoretic intersection;
using only its set-theoretic support here would lose multiplicities. -/
def orderedCenterToCommon :
    (I.comap (iB ≫ f)).subscheme ≅ pullback iA iB :=
  (testCenter_cartesian iB f I).flip.isoPullback
@[reassoc (attr := simp)] theorem orderedCenterToCommon_fst :
    (orderedCenterToCommon f I g J).hom ≫ pullback.fst iA iB = testCenterMap iB f I :=
  (testCenter_cartesian iB f I).flip.isoPullback_hom_fst
@[reassoc (attr := simp)] theorem orderedCenterToCommon_snd :
    (orderedCenterToCommon f I g J).hom ≫ pullback.snd iA iB = v :=
  (testCenter_cartesian iB f I).flip.isoPullback_hom_snd
@[reassoc] theorem orderedCenterToCommon_over :
    (orderedCenterToCommon f I g J).hom ≫ pullback.fst iA iB ≫ iA = v ≫ iB := by
  rw [orderedCenterToCommon_fst_assoc,testCenter_ambient]

attribute [local instance] NormalDeformation.centerNoetherian NormalDeformation.bundleNoetherian
variable (s : S ⟶ Spec (.of k)) [_root_.AlgebraicGeometry.IsNoetherian S]
  [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
local instance : _root_.AlgebraicGeometry.IsNoetherian (pullback iA iB) :=
  noetherian_of_immersion (pullback.fst iA iB)
local notation "sO" => (v) ≫ iB ≫ s
local notation "sT" => pullback.fst iA iB ≫ iA ≫ s
theorem orderedCenterToCommon_field :
    (orderedCenterToCommon f I g J).hom ≫ (sT) = (sO) := by
  rw [orderedCenterToCommon_over_assoc]

/-- Apply the two genuine Gysin operations and express the result on their
common fibre product over the arbitrary test scheme S (Fulton, Thm. 6.4). -/
def orderedRefinedIntersection (r : ℕ) (hr : LocallyRegularSequence I r)
    (d : ℕ) (hd : LocallyRegularSequence J d) (p n : ℤ) (hn : n=p+r+d) :
    ChowGroup (.ofField s) n →+ ChowGroup (.ofField (sT)) p :=
  (properChowPushOver (orderedCenterToCommon f I g J).hom (sT) (sO)
      (orderedCenterToCommon_field f I g J s) p).comp
    ((refinedGysin (iB ≫ f) I r hr (iB ≫ s) p).comp
      (gysinOnAt g J _ rfl d hd s (p+r) n hn))

end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation

/-! ## The closed map of the Vistoli corner into both pulled normal bundles -/
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
open Vistoli ChangeAmbient
@[expose] public noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {S X Y : Scheme.{u}} (f : S ⟶ X) (I : X.IdealSheafData)
  (r : ℕ) (hi : LocallyRegularSequence I r)
  (g : S ⟶ Y) (J : Y.IdealSheafData) (d : ℕ) (hj : LocallyRegularSequence J d)
abbrev refinedNormalOver := pulledNormalProjection f I r hi ≫ (I.comap f).subschemeι
@[reassoc] theorem refinedConeEmbedding_ambient :
    refinedConeEmbedding f I r hi ≫ refinedNormalOver f I r hi =
      globalConeInclusion (I.comap f) ≫ globalToOriginal (I.comap f) := by
  rw [refinedNormalOver,refinedConeEmbedding_over_assoc,normalConeToCenter_ambient]

local notation "a" => I.comap f
local notation "b" => J.comap g
local notation "qA" => globalConeInclusion (a) ≫ globalToOriginal (a)
local notation "qB" => globalConeInclusion (b) ≫ globalToOriginal (b)
local notation "nA" => refinedNormalOver f I r hi
local notation "nB" => refinedNormalOver g J d hj
local notation "eA" => refinedConeEmbedding f I r hi
local notation "eB" => refinedConeEmbedding g J d hj
/-- The common support for two refined intersections: over the intersection
of the two inverse-image centres it is the product of their pulled normal bundles. -/
abbrev refinedBundlePair := pullback nA nB

instance refinedBundlePair_noetherian [_root_.AlgebraicGeometry.IsNoetherian S] :
    _root_.AlgebraicGeometry.IsNoetherian (refinedBundlePair f I r hi g J d hj) := by
  let t : refinedBundlePair f I r hi g J d hj ⟶ S := pullback.fst nA nB ≫ nA
  have := LocallyOfFiniteType.isLocallyNoetherian t
  have : CompactSpace (refinedBundlePair f I r hi g J d hj : Scheme.{u}) :=
    (quasiCompact_iff_compactSpace t).mp inferInstance
  exact {}

/-- The scheme map is a closed immersion even when the original test scheme
is not transverse to either centre. -/
def refinedCornerEmbedding : vistoliCorner a b ⟶ refinedBundlePair f I r hi g J d hj :=
  (pullback.congrHom (refinedConeEmbedding_ambient f I r hi).symm
      (refinedConeEmbedding_ambient g J d hj).symm).hom ≫ fromBoth nA nB eA eB
instance : IsClosedImmersion (refinedCornerEmbedding f I r hi g J d hj) := by
  unfold refinedCornerEmbedding
  infer_instance
@[reassoc (attr := simp)] theorem refinedCornerEmbedding_fst :
    refinedCornerEmbedding f I r hi g J d hj ≫ pullback.fst nA nB =
      pullback.fst qA qB ≫ eA := by
  simp [refinedCornerEmbedding,fromBoth]
@[reassoc (attr := simp)] theorem refinedCornerEmbedding_snd :
    refinedCornerEmbedding f I r hi g J d hj ≫ pullback.snd nA nB =
      pullback.snd qA qB ≫ eB := by
  simp [refinedCornerEmbedding,fromBoth]
@[reassoc] theorem refinedCornerEmbedding_swap :
    refinedCornerEmbedding f I r hi g J d hj ≫ (pullbackSymmetry nA nB).hom =
      (pullbackSymmetry qA qB).hom ≫ refinedCornerEmbedding g J d hj f I r hi := by
  apply pullback.hom_ext <;> simp
end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation

/-! ## Iterated normal bundles as genuine Cartesian products over the test -/
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
open ChangeAmbient
@[expose] public noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {X S T : Scheme.{u}} (q : T ⟶ S) (f : S ⟶ X) (I : X.IdealSheafData)
  (r : ℕ) (h : LocallyRegularSequence I r)
local notation "e" => testBundleMap q f I r h
local notation "p" => pulledNormalProjection (q ≫ f) I r h
local notation "j" => (I.comap (q ≫ f)).subschemeι
/-- The model is Cartesian over the original test scheme, not only over the
inverse-image centre. No flatness of the further test is assumed. -/
theorem testBundleOver_cartesian :
    IsPullback (e) ((p) ≫ (j)) (refinedNormalOver f I r h) q :=
  (testBundle_cartesian q f I r h).paste_vert (testCenter_cartesian q f I).flip
def testBundleOverIso :
    pulledNormalBundle (q ≫ f) I r h ≅ pullback (refinedNormalOver f I r h) q :=
  (testBundleOver_cartesian q f I r h).isoPullback
@[reassoc (attr := simp)] theorem testBundleOverIso_fst :
    (testBundleOverIso q f I r h).hom ≫ pullback.fst (refinedNormalOver f I r h) q =
      testBundleMap q f I r h := (testBundleOver_cartesian q f I r h).isoPullback_hom_fst
@[reassoc (attr := simp)] theorem testBundleOverIso_snd :
    (testBundleOverIso q f I r h).hom ≫ pullback.snd (refinedNormalOver f I r h) q =
      (p) ≫ (j) := (testBundleOver_cartesian q f I r h).isoPullback_hom_snd
/-- The cone-to-bundle map on this further test, along the first projection,
is the closed cone-to-bundle map on the original test after change of cone. -/
@[reassoc] theorem testBundleOverIso_embedding_fst :
    refinedConeEmbedding (q ≫ f) I r h ≫ (testBundleOverIso q f I r h).hom ≫
      pullback.fst (refinedNormalOver f I r h) q =
    testConeMap q f I ≫ refinedConeEmbedding f I r h := by
  rw [testBundleOverIso_fst,testBundle_embedding]
@[reassoc] theorem testBundleOverIso_embedding_snd :
    refinedConeEmbedding (q ≫ f) I r h ≫ (testBundleOverIso q f I r h).hom ≫
      pullback.snd (refinedNormalOver f I r h) q =
    globalConeInclusion (I.comap (q ≫ f)) ≫ globalToOriginal (I.comap (q ≫ f)) := by
  rw [testBundleOverIso_snd,refinedConeEmbedding_over_assoc,normalConeToCenter_ambient]
end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation

/-! ## Put both normal bundles over the actual common centre -/
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
open ChangeAmbient
@[expose] public noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {X Y S : Scheme.{u}} (f : S ⟶ X) (I : X.IdealSheafData)
  (r : ℕ) (hr : LocallyRegularSequence I r) (g : S ⟶ Y) (J : Y.IdealSheafData)
  (d : ℕ) (hd : LocallyRegularSequence J d)
local notation "a" => I.comap f
local notation "b" => J.comap g
local notation "iA" => (a).subschemeι
local notation "iB" => (b).subschemeι
local notation "pB" => pulledNormalProjection g J d hd
local notation "pA" => pulledNormalProjection f I r hr
local notation "nA" => refinedNormalOver f I r hr
local notation "nB" => refinedNormalOver g J d hd
/-- Over the actual fibre product of the inverse-image centres. -/
def refinedPairProjection : refinedBundlePair f I r hr g J d hd ⟶ pullback iA iB :=
  pullback.lift (pullback.fst nA nB ≫ pA) (pullback.snd nA nB ≫ pB)
    (by simpa only [Category.assoc,refinedNormalOver] using (pullback.condition (f:=nA) (g:=nB)))
@[reassoc (attr := simp)] theorem refinedPairProjection_fst :
    refinedPairProjection f I r hr g J d hd ≫ pullback.fst iA iB = pullback.fst nA nB ≫ pA :=
  pullback.lift_fst ..
@[reassoc (attr := simp)] theorem refinedPairProjection_snd :
    refinedPairProjection f I r hr g J d hd ≫ pullback.snd iA iB = pullback.snd nA nB ≫ pB :=
  pullback.lift_snd ..
@[reassoc] theorem refinedPairProjection_swap :
    refinedPairProjection f I r hr g J d hd ≫ (pullbackSymmetry iA iB).hom =
      (pullbackSymmetry nA nB).hom ≫ refinedPairProjection g J d hd f I r hr := by
  apply pullback.hom_ext <;> simp [Category.assoc]
local notation "z" => I.comap (nB ≫ f)
local notation "j" => (z).subschemeι
local notation "π" => pulledNormalProjection (nB ≫ f) I r hr
local notation "e" => testBundleOverIso nB f I r hr
def firstNormalCenterProjection : (z).subscheme ⟶ pullback iA iB :=
  pullback.lift (testCenterMap nB f I) (j ≫ pB)
    (by rw [testCenter_ambient,Category.assoc]; rfl)
@[reassoc] theorem secondBundle_comp_toCommon :
    (e).hom ≫ refinedPairProjection f I r hr g J d hd =
    π ≫ firstNormalCenterProjection f I g J d hd := by
  apply pullback.hom_ext
  · simp only [Category.assoc,refinedPairProjection_fst,testBundleOverIso_fst_assoc,
      testBundle_projection,firstNormalCenterProjection,pullback.lift_fst]
  · simp only [Category.assoc,refinedPairProjection_snd,testBundleOverIso_snd_assoc,
      firstNormalCenterProjection,pullback.lift_snd]
end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation

/-! ## Injectivity of pullback in arbitrary Cartesian models of a vector bundle -/
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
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
variable [_root_.AlgebraicGeometry.IsNoetherian T] [_root_.AlgebraicGeometry.IsNoetherian P]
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
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation

/-! ## The first level of the pair is a Cartesian vector bundle, even over excess loci -/
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
open ChangeAmbient ChowPush
@[expose] public noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {k : Type u} [Field k] {X Y S : Scheme.{u}} (f : S ⟶ X) (I : X.IdealSheafData)
  (g : S ⟶ Y) (J : Y.IdealSheafData) (d : ℕ) (hd : LocallyRegularSequence J d)
local notation "iA" => (I.comap f).subschemeι
local notation "iB" => (J.comap g).subschemeι
local notation "pB" => pulledNormalProjection g J d hd
local notation "nB" => refinedNormalOver g J d hd
local notation "j" => (I.comap (nB ≫ f)).subschemeι
local notation "v" => firstNormalCenterProjection f I g J d hd
local notation "w" => pullback.snd iA iB
/-- Pulling the first normal bundle to the common support produces exactly
the centre encountered after the first normal-bundle projection. -/
theorem firstNormalCenter_cartesian : IsPullback (j) (v) (pB) (w) := by
  apply IsPullback.flip
  apply IsPullback.of_right _ (pullback.lift_snd ..) (IsPullback.of_hasPullback iA iB)
  rw [pullback.lift_fst]
  exact (testCenter_cartesian (nB) f I).flip
instance firstNormalCenter_separated : IsSeparated (v) :=
  MorphismProperty.of_isPullback (firstNormalCenter_cartesian f I g J d hd)
    (inferInstance : IsSeparated pB)
instance firstNormalCenter_flat : Flat (v) :=
  MorphismProperty.of_isPullback (firstNormalCenter_cartesian f I g J d hd)
    (inferInstance : Flat pB)
instance firstNormalCenter_lft : LocallyOfFiniteType (v) :=
  MorphismProperty.of_isPullback (firstNormalCenter_cartesian f I g J d hd)
    (inferInstance : LocallyOfFiniteType pB)
instance firstNormalCenter_qc : QuasiCompact (v) :=
  MorphismProperty.of_isPullback (firstNormalCenter_cartesian f I g J d hd)
    (inferInstance : QuasiCompact pB)
attribute [local instance] NormalDeformation.centerNoetherian NormalDeformation.bundleNoetherian
variable (s : S ⟶ Spec (.of k)) [_root_.AlgebraicGeometry.IsNoetherian S]
  [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
local notation "sW" => pullback.snd iA iB ≫ iB ≫ s
local instance : _root_.AlgebraicGeometry.IsNoetherian (pullback iA iB) :=
  noetherian_of_immersion (pullback.snd iA iB)
theorem firstNormalCenter_pull_injective (p : ℤ) :
    Function.Injective (fieldFlatChowPull v sW _ rfl
      (pureDimension_of_cartesian (firstNormalCenter_cartesian f I g J d hd)
        (VectorTotalSpace.pureFibers _ d (pulledFrames g J d hd))) p (p+d) rfl) :=
  cartesianBundle_fieldFlat_injective _ d (pulledFrames g J d hd) w j v
    (firstNormalCenter_cartesian f I g J d hd) sW p (p+d) rfl
end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
