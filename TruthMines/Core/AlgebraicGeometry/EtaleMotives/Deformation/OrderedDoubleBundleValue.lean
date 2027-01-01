/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.RefinedPairTower
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.ProperRefinedGysin
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.OrderedConeGeometry

/-! # Pull an ordered pair of refined intersections up to the first normal bundle -/
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
open ChangeAmbient ChowPush
@[expose] public noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {k : Type u} [Field k] {S X Y : Scheme.{u}}
attribute [local instance] NormalDeformation.centerNoetherian NormalDeformation.bundleNoetherian
attribute [local instance] testCenter_flat testCenter_lft testCenter_qc
variable (f : S ⟶ X) (I : X.IdealSheafData) (r : ℕ) (hr : LocallyRegularSequence I r)
variable (s : S ⟶ Spec (.of k)) [_root_.AlgebraicGeometry.IsNoetherian S]
  [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
local notation "iA" => (I.comap f).subschemeι
local notation "pA" => pulledNormalProjection f I r hr
theorem flatPull_gysinOnAt (p n : ℤ) (e : n=p+r) (x : ChowGroup (.ofField s) n) :
    fieldFlatChowPull pA (iA ≫ s) _ rfl
      (VectorTotalSpace.pureFibers _ r (pulledFrames f I r hr)) p n e
      (gysinOnAt f I _ rfl r hr s p n e x) = coneClassInNormalBundle f I r hr s n x := by
  subst n
  exact flatPull_refinedGysin f I r hr s p x

variable (g : S ⟶ Y) (J : Y.IdealSheafData) (d : ℕ) (hd : LocallyRegularSequence J d)
local notation "iB" => (J.comap g).subschemeι
local notation "pB" => pulledNormalProjection g J d hd
local notation "hB" => VectorTotalSpace.pureFibers _ d (pulledFrames g J d hd)
local notation "fB" => iB ≫ f
local notation "sB" => iB ≫ s
local notation "w" => testCenterMap pB fB I
local notation "sW" => (I.comap fB).subschemeι ≫ sB
local notation "sW'" => (I.comap (pB ≫ fB)).subschemeι ≫ pB ≫ sB
/-- Flat change of the second operation along the first normal-bundle
projection turns the first Gysin value precisely into the supported cone
class (not a putative flat pull of an inverse-image conormal bundle). -/
theorem orderedGysin_firstBundle (p : ℤ) (x : ChowGroup (.ofField s) ((p+d)+r)) :
    fieldFlatChowPull w sW sW' (testCenter_field pB fB I sB) (testCenter_pure pB fB I hB) p (p+d) rfl
      (refinedGysin fB I r hr sB p
        (gysinOnAt g J _ rfl d hd s (p+r) ((p+d)+r) (by omega) x)) =
    refinedGysin (pB ≫ fB) I r hr (pB ≫ sB) (p+d)
      (coneClassInNormalBundle g J d hd s ((p+d)+r) x) := by
  rw [refinedGysin_flat pB fB I r hr sB hB,
      flatPull_gysinOnAt g J d hd s (p+r) ((p+d)+r) (by omega)]
end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation

/-! ## Changing the structure morphism in a proper test of a refined intersection -/
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
open ChangeAmbient ChowPush
@[expose] public noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {k : Type u} [Field k] {T S X : Scheme.{u}}
variable (g : T ⟶ S) [IsProper g] (f : S ⟶ X) (I : X.IdealSheafData)
variable (r : ℕ) (hr : LocallyRegularSequence I r)
variable (s : S ⟶ Spec (.of k)) [_root_.AlgebraicGeometry.IsNoetherian S] [_root_.AlgebraicGeometry.IsNoetherian T]
  [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
variable (t : T ⟶ Spec (.of k)) [LocallyOfFiniteType t] [QuasiCompact t] [IsSeparated t]
attribute [local instance] NormalDeformation.centerNoetherian NormalDeformation.bundleNoetherian
  ChangeAmbient.testCenter_proper
local notation "w" => testCenterMap g f I
local notation "i" => (I.comap f).subschemeι
local notation "j" => (I.comap (g ≫ f)).subschemeι
/-- Proper covariance with intrinsic source and target field structures.
Used when the source is a cone represented with its original structure map
and the target is a vector bundle over the same test. -/
theorem proper_refinedGysin_compatible (e : g ≫ s = t)
    (ew : w ≫ i ≫ s = j ≫ t) (p : ℤ) (a : ChowGroup (.ofField t) (p+r)) :
    properChowPushOver w (i ≫ s) (j ≫ t) ew p
        (refinedGysin (g ≫ f) I r hr t p a) =
      refinedGysin f I r hr s p (properChowPushOver g s t e (p+r) a) := by
  subst t
  exact refinedGysin_proper g f I r hr s p a
end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation

/-! ## The cone of the first centre computes the ordered refined intersection -/
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
open ChangeAmbient ChowPush
@[expose] public noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {k : Type u} [Field k] {S X Y : Scheme.{u}}
attribute [local instance] NormalDeformation.centerNoetherian NormalDeformation.bundleNoetherian
  testCenter_flat testCenter_lft testCenter_qc
variable (f : S ⟶ X) (I : X.IdealSheafData) (r : ℕ) (hr : LocallyRegularSequence I r)
variable (s : S ⟶ Spec (.of k)) [_root_.AlgebraicGeometry.IsNoetherian S]
  [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
variable (g : S ⟶ Y) (J : Y.IdealSheafData) (d : ℕ) (hd : LocallyRegularSequence J d)
local notation "b" => J.comap g
local notation "iB" => (b).subschemeι
local notation "pB" => pulledNormalProjection g J d hd
local notation "eB" => refinedConeEmbedding g J d hd
local notation "qB" => globalConeInclusion (b) ≫ globalToOriginal (b)
local notation "hB" => VectorTotalSpace.pureFibers _ d (pulledFrames g J d hd)
local notation "fB" => iB ≫ f
local notation "sB" => iB ≫ s
local notation "sN" => pB ≫ sB
local notation "sC" => globalConeInclusion (b) ≫ globalToOriginal (b) ≫ s
local notation "fN" => pB ≫ fB
local notation "w" => testCenterMap pB fB I
local notation "sW" => (I.comap fB).subschemeι ≫ sB
local notation "sW'" => (I.comap fN).subschemeι ≫ sN
local notation "j'" => testCenterMap eB fN I
local notation "sS'" => (I.comap (eB ≫ fN)).subschemeι ≫ sC
theorem firstCone_compatibleField : j' ≫ sW' = sS' := by
  exact (testCenter_field eB fN I sN).trans (congrArg
    ((I.comap (eB ≫ fN)).subschemeι ≫ ·) (refinedConeEmbedding_over_field g J d hd s))
/-- A genuine one-sided evaluation. After one (flat) bundle pull the first
Gysin specialization lies on the first intrinsic cone, from which its further
Gysin operation is pushed forward. No base change of that cone is asserted. -/
theorem orderedGysin_firstCone (p : ℤ) (x : ChowGroup (.ofField s) ((p+d)+r)) :
    fieldFlatChowPull w sW sW' (testCenter_field pB fB I sB) (testCenter_pure pB fB I hB) p (p+d) rfl
      (refinedGysin fB I r hr sB p
        (gysinOnAt g J _ rfl d hd s (p+r) ((p+d)+r) (by omega) x)) =
    properChowPushOver j' sW' sS' (firstCone_compatibleField f I s g J d hd) (p+d)
      (refinedGysin (eB ≫ fN) I r hr sC (p+d) (specializationToNormalCone s b ((p+d)+r) x)) := by
  rw [orderedGysin_firstBundle]
  exact (proper_refinedGysin_compatible eB fN I r hr sN sC
    (refinedConeEmbedding_over_field g J d hd s) (firstCone_compatibleField f I s g J d hd)
    (p+d) (specializationToNormalCone s b ((p+d)+r) x)).symm
end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation

/-! ## Pull to the second bundle without imposing Tor-independence on either test -/
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
open ChangeAmbient ChowPush
@[expose] public noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {k : Type u} [Field k] {T Y X : Scheme.{u}} (e : T ⟶ Y) [IsProper e]
  (f : Y ⟶ X) (I : X.IdealSheafData) (r : ℕ) (hr : LocallyRegularSequence I r)
  (s : Y ⟶ Spec (.of k)) [_root_.AlgebraicGeometry.IsNoetherian Y] [_root_.AlgebraicGeometry.IsNoetherian T]
  [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
attribute [local instance] NormalDeformation.centerNoetherian NormalDeformation.bundleNoetherian
local notation "i" => (I.comap f).subschemeι
local notation "i'" => (I.comap (e ≫ f)).subschemeι
local notation "j" => testCenterMap e f I
local notation "π" => pulledNormalProjection f I r hr
local notation "π'" => pulledNormalProjection (e ≫ f) I r hr
local notation "b" => testBundleMap e f I r hr
local notation "u" => refinedConeEmbedding (e ≫ f) I r hr
local notation "sq" => testBundle_cartesian e f I r hr
local notation "hq" => VectorTotalSpace.pureFibers _ r (pulledFrames (e ≫ f) I r hr)
local notation "hp" => VectorTotalSpace.pureFibers _ r (pulledFrames f I r hr)
omit [IsProper e] in
theorem testBundle_fieldCompatible (t : T ⟶ Spec (.of k)) (w : e ≫ s = t) :
    (b) ≫ (π) ≫ (i) ≫ s = (π') ≫ (i') ≫ t := by
  subst t
  exact testBundle_field e f I s r hr
theorem pull_proper_refined_cone (t : T ⟶ Spec (.of k))
    [LocallyOfFiniteType t] [QuasiCompact t] [IsSeparated t]
    (w : e ≫ s = t) (wj : (j) ≫ (i) ≫ s = (i') ≫ t)
    (p : ℤ) (y : ChowGroup (.ofField t) (p+r)) :
    chowFlatPull (π) ((i) ≫ s) hp p
      (properChowPushOver (j) ((i) ≫ s) ((i') ≫ t) wj p
        (refinedGysin (e ≫ f) I r hr t p y)) =
    properChowPushOver (b) ((π) ≫ (i) ≫ s) ((π') ≫ (i') ≫ t)
      (testBundle_fieldCompatible e f I r hr s t w) (p+r)
        (coneClassInNormalBundle (e ≫ f) I r hr t (p+r) y) := by
  have c := DFunLike.congr_fun
    (properFlatOver (b) (π') (π) (j) sq ((i) ≫ s) ((i') ≫ t) wj
      (testBundle_fieldCompatible e f I r hr s t w) hq hp p)
    (refinedGysin (e ≫ f) I r hr t p y)
  simp only [AddMonoidHom.comp_apply,flatPull_refinedGysin] at c
  exact c.symm
end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation

/-! ## Evaluate the two ordered pulls on the genuine iterated deformation -/
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
open ChangeAmbient ChowPush
@[expose] public noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {k : Type u} [Field k] {S X Y : Scheme.{u}}
attribute [local instance] NormalDeformation.centerNoetherian NormalDeformation.bundleNoetherian
  testCenter_flat testCenter_lft testCenter_qc
variable (f : S ⟶ X) (I : X.IdealSheafData) (r : ℕ) (hr : LocallyRegularSequence I r)
variable (s : S ⟶ Spec (.of k)) [_root_.AlgebraicGeometry.IsNoetherian S]
  [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
variable (g : S ⟶ Y) (J : Y.IdealSheafData) (d : ℕ) (hd : LocallyRegularSequence J d)
local notation "b" => J.comap g
local notation "iB" => (b).subschemeι
local notation "pB" => pulledNormalProjection g J d hd
local notation "eB" => refinedConeEmbedding g J d hd
local notation "hB" => VectorTotalSpace.pureFibers _ d (pulledFrames g J d hd)
local notation "sB" => iB ≫ s
local notation "sN" => pB ≫ sB
local notation "sC" => globalConeInclusion (b) ≫ globalToOriginal (b) ≫ s
local notation "fB" => iB ≫ f
local notation "fN" => pB ≫ fB
local notation "fC" => eB ≫ fN
local notation "w" => testCenterMap pB fB I
local notation "sW" => (I.comap fB).subschemeι ≫ sB
local notation "sW'" => (I.comap fN).subschemeι ≫ sN
local notation "sO" => (I.comap fC).subschemeι ≫ sC
local notation "π" => pulledNormalProjection fN I r hr
local notation "π'" => pulledNormalProjection fC I r hr
local notation "u" => testBundleMap eB fN I r hr
local notation "hπ" => VectorTotalSpace.pureFibers _ r (pulledFrames fN I r hr)
theorem orderedDoubleBundle_value (p : ℤ) (x : ChowGroup (.ofField s) ((p+d)+r)) :
    chowFlatPull π sW' hπ (p+d)
      (fieldFlatChowPull w sW sW' (testCenter_field pB fB I sB) (testCenter_pure pB fB I hB)
        p (p+d) rfl (refinedGysin fB I r hr sB p
          (gysinOnAt g J _ rfl d hd s (p+r) ((p+d)+r) (by omega) x))) =
    properChowPushOver u (π ≫ sW') (π' ≫ sO)
      (testBundle_fieldCompatible eB fN I r hr sN sC (refinedConeEmbedding_over_field g J d hd s))
      ((p+d)+r) (coneClassInNormalBundle fC I r hr sC ((p+d)+r)
        (specializationToNormalCone s b ((p+d)+r) x)) := by
  rw [orderedGysin_firstCone]
  exact pull_proper_refined_cone eB fN I r hr sN sC (refinedConeEmbedding_over_field g J d hd s)
    (firstCone_compatibleField f I s g J d hd) (p+d) (specializationToNormalCone s b ((p+d)+r) x)
end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation

/-! ## The common flat pull is the ordered double flat pull along the actual tower -/
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
open ChangeAmbient ChowPush
@[expose] public noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {k : Type u} [Field k]

private theorem flatSquareAt {P T Y X : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian P]
    [_root_.AlgebraicGeometry.IsNoetherian T] [_root_.AlgebraicGeometry.IsNoetherian Y] [_root_.AlgebraicGeometry.IsNoetherian X]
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

variable {X Y S : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian S]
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
local instance : _root_.AlgebraicGeometry.IsNoetherian (pullback iA iB) := noetherian_of_immersion (pullback.fst iA iB)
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
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
