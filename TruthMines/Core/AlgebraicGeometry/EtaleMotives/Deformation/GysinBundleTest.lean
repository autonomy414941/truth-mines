/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.ZeroSectionNormalization
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.RegularTestChange
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.FlatRefinedGysin
/-! # Vector-bundle projections and zero sections as refined Gysin tests
Identify the inverse-image centre in a genuine vector bundle with the
restricted bundle itself. Flat covariance for the bundle projection and
proper covariance for its zero section then hold on the same model. -/
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation.ChangeAmbient
open ChowPush
@[expose] public noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {k : Type u} [Field k] {X Y Z : Scheme.{u}}
attribute [local instance] NormalDeformation.centerNoetherian testCenter_flat testCenter_lft testCenter_qc
variable (g : Z ⟶ Y) [LocallyOfFiniteType g] [IsSeparated g] [Flat g] [QuasiCompact g] (f : Y ⟶ X)
  (v : Z ⟶ X) (wv : g ≫ f = v) (I : X.IdealSheafData) (J : Y.IdealSheafData)
  (L : Z.IdealSheafData) (eJ : J=I.comap f) (eL : L=J.comap g) (ev : L=I.comap v)
  (n : ℕ) (hI : LocallyRegularSequence I n)
  (s : Y ⟶ Spec (.of k)) [_root_.AlgebraicGeometry.IsNoetherian Z] [_root_.AlgebraicGeometry.IsNoetherian Y]
  [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
  (t : Z ⟶ Spec (.of k)) [LocallyOfFiniteType t] [QuasiCompact t] [IsSeparated t] (wt : g ≫ s = t)
  (i : L.subscheme ⟶ J.subscheme) [Flat i] [LocallyOfFiniteType i] [QuasiCompact i]
  (w : i ≫ J.subschemeι = L.subschemeι ≫ g) (wi : i ≫ J.subschemeι ≫ s = L.subschemeι ≫ t)
  {r : ℕ} (hg : FibersOfPureDimension g r) (hi : FibersOfPureDimension i r)
include wv w in
theorem flat_gysinOn_flexible (p : ℤ) (a : ChowGroup (.ofField s) (p+n)) :
  fieldFlatChowPull i (J.subschemeι ≫ s) (L.subschemeι ≫ t) wi hi p (p+r) rfl
     (gysinOn f I J eJ n hI s p a) =
    gysinOn v I L ev n hI t (p+r)
      (fieldFlatChowPull g s t wt hg (p+n) ((p+r)+n) (by omega) a) := by
  subst v
  subst t
  subst L
  subst J
  have et : i=testCenterMap g f I := (cancel_mono _).mp (w.trans (testCenter_ambient g f I).symm)
  subst i
  exact refinedGysin_flat g f I n hI s hg p a

section
variable {A B C D : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian A] [_root_.AlgebraicGeometry.IsNoetherian B]
    [_root_.AlgebraicGeometry.IsNoetherian C] [_root_.AlgebraicGeometry.IsNoetherian D]
    (a : A ⟶ B) (b : A ⟶ C) (c : B ⟶ D) (d : C ⟶ D)
    [IsProper a] [IsProper d] [Flat b] [Flat c] [LocallyOfFiniteType b] [LocallyOfFiniteType c]
    [QuasiCompact b] [QuasiCompact c] (sq : IsPullback a b c d)
    (sD : D ⟶ Spec (.of k)) (sC : C ⟶ Spec (.of k)) (sB : B ⟶ Spec (.of k)) (sA : A ⟶ Spec (.of k))
    [LocallyOfFiniteType sD] [LocallyOfFiniteType sC] [LocallyOfFiniteType sB] [LocallyOfFiniteType sA]
    (wd : d ≫ sD=sC) (wc : c ≫ sD=sB) (wb : b ≫ sC=sA) (wa : a ≫ sB=sA)
    {q : ℕ} (hb : FibersOfPureDimension b q) (hc : FibersOfPureDimension c q)
include sq in
private theorem mixedSquareOn (p n : ℤ) (en : n=p+q) (x : ChowGroup (.ofField sC) p) :
    properChowPushOver a sB sA wa n (fieldFlatChowPull b sC sA wb hb p n en x) =
      fieldFlatChowPull c sD sB wc hc p n en (properChowPushOver d sD sC wd p x) := by
  subst n
  subst sB
  subst sA
  exact DFunLike.congr_fun (properFlatOver a b c d sq sD sC wd wa hb hc p) x
end

include wv w wi hi in
theorem flat_gysinOn_models {B C : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian B] [_root_.AlgebraicGeometry.IsNoetherian C]
    (e : L.subscheme ≅ B) (e' : J.subscheme ≅ C) (m : B ⟶ C)
    [Flat m] [LocallyOfFiniteType m] [QuasiCompact m] (hm : FibersOfPureDimension m r)
    (sqm : e.hom ≫ m = i ≫ e'.hom)
    (sC : C ⟶ Spec (.of k)) (sB : B ⟶ Spec (.of k)) [LocallyOfFiniteType sC] [LocallyOfFiniteType sB]
    (wC : e'.hom ≫ sC = J.subschemeι ≫ s) (wB : e.hom ≫ sB = L.subschemeι ≫ t)
    (wm : m ≫ sC=sB)
    (p : ℤ) (a : ChowGroup (.ofField s) (p+n)) :
    properChowPushOver e.hom sB _ wB (p+r)
      (gysinOn v I L ev n hI t (p+r) (fieldFlatChowPull g s t wt hg (p+n) ((p+r)+n) (by omega) a)) =
     fieldFlatChowPull m sC sB wm hm p (p+r) rfl
       (properChowPushOver e'.hom sC _ wC p (gysinOn f I J eJ n hI s p a)) := by
  rw [← flat_gysinOn_flexible g f v wv I J L eJ ev n hI s t wt i w wi hg hi p a]
  exact mixedSquareOn e.hom i m e'.hom (IsPullback.of_horiz_isIso ⟨sqm⟩) sC _ sB _ wC wm wi wB hi hm p (p+r) rfl _

end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation.ChangeAmbient

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation.ChernAction
open ChangeAmbient ChowPush Projectivization VectorTotalSpace
@[expose] public noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {X Y : Scheme.{u}} (f : Y ⟶ X) (I : X.IdealSheafData) (E : Y.Modules)
    (d : ℕ) (hE : HasLocalFrames E d)
local notation "J" => I.comap f
local notation "j" => (J).subschemeι
local notation "H" => HasLocalFrames.pullback j hE
local notation "F" => (Scheme.Modules.pullback j).obj E
local notation "π" => VectorTotalSpace.projection E d hE
local notation "π'" => VectorTotalSpace.projection (F) d (H)
local notation "β" => VectorTotalSpace.ChangeBase.baseChangeMap (f:=j) hE
local notation "D" => I.comap ((π) ≫ f)
local notation "v" => testCenterMap (π) f I

/-- The pulled-back test centre in the total space is the actual total space
of the restriction to its scheme-theoretic centre. -/
def centerBundleIso : (D).subscheme ≅ VectorTotalSpace.total (F) d (H) :=
   (testCenter_cartesian (π) f I).isoIsPullback _ _ (VectorTotalSpace.ChangeBase.isPullback (f:=j) hE)

local notation "e" => centerBundleIso f I E d hE
@[reassoc] theorem centerBundle_toTotal : (e).hom ≫ β = (D).subschemeι :=
   (testCenter_cartesian (π) f I).isoIsPullback_hom_fst _ _ _
@[reassoc] theorem centerBundle_toCenter : (e).hom ≫ π' = v :=
   (testCenter_cartesian (π) f I).isoIsPullback_hom_snd _ _ _

local notation "z" => affineZero E d hE
local notation "z'" => affineZero (F) d (H)
def centerZero : (J).subscheme ⟶ (D).subscheme := (z') ≫ (e).inv
instance centerZeroProper : IsProper (centerZero f I E d hE) :=
  inferInstanceAs (IsProper ((z') ≫ (e).inv))
@[reassoc] theorem centerZero_over : centerZero f I E d hE ≫ (D).subschemeι = j ≫ z := by
  rw [← centerBundle_toTotal f I E d hE, centerZero, Category.assoc, Iso.inv_hom_id_assoc]
  exact ZeroSection.zero_natural j E d hE

@[reassoc] theorem centerZero_toBundle : centerZero f I E d hE ≫ (e).hom = z' := by simp [centerZero]
theorem comap_zero : J = (D).comap (z) := by
  rw [← Scheme.IdealSheafData.comap_comp, affineZero_over_assoc]

variable {k : Type u} [Field k] (s : Y ⟶ Spec (.of k)) [_root_.AlgebraicGeometry.IsNoetherian Y]
  [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
variable (r : ℕ) (hr : LocallyRegularSequence I r)
attribute [local instance] NormalDeformation.centerNoetherian testCenter_flat testCenter_lft testCenter_qc
local notation "sW" => j ≫ s
local notation "sV" => (π) ≫ s
local notation "sV'" => (π') ≫ j ≫ s
local notation "sD" => (D).subschemeι ≫ (π) ≫ s
attribute [local instance] NormalDeformation.bundleNoetherian
omit [_root_.AlgebraicGeometry.IsNoetherian Y] [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s] in
theorem centerBundle_field : (e).hom ≫ sV' = sD := by
  rw [centerBundle_toCenter_assoc,testCenter_ambient_assoc]
/-- Actual total space over the centre as the target of refined pullback at the projected test. -/
def totalTestGysin (p n : ℤ) (en : n=p+r) :
    ChowGroup (.ofField (sV)) n →+ ChowGroup (.ofField (sV')) p :=
  (properChowPushOver (e).hom (sV') (sD) (centerBundle_field f I E d hE s) p).comp
    (gysinOnAt ((π) ≫ f) I (D) rfl r hr (sV) p n en)
theorem totalTestGysin_flat (p : ℤ) (a : ChowGroup (.ofField s) (p+r)) :
    totalTestGysin f I E d hE s r hr (p+d) ((p+d)+r) rfl
      (fieldFlatChowPull (π) s (sV) rfl (pureFibers E d hE) (p+r) ((p+d)+r) (by omega) a) =
      chowFlatPull (π') (sW) (pureFibers (F) d (H)) p (refinedGysin f I r hr s p a) := by
  let T := testCenterMap (π) f I
  have c := flat_gysinOn_models (π) f ((π) ≫ f) rfl I (J) (D) rfl rfl r hr s (sV) rfl T
    (testCenter_ambient (π) f I) (testCenter_field (π) f I s)
    (pureFibers E d hE) (testCenter_pure (π) f I (pureFibers E d hE))
    (e) (Iso.refl _) (π') (pureFibers (F) d (H))
    ((centerBundle_toCenter f I E d hE).trans (Category.comp_id _).symm)
    (sW) (sV') (Category.id_comp _) (centerBundle_field f I E d hE s) rfl p a
  exact c.trans (congrArg (chowFlatPull (π') (sW) (pureFibers (F) d (H)) p)
    (DFunLike.congr_fun (properChowPush_id (sW) p) _))

theorem totalTestGysin_zero (p : ℤ) (a : ChowGroup (.ofField s) (p+r)) :
    properChowPushOver (z') (sV') (sW) (by simp only [affineZero_over_assoc,Category.id_comp]) p
      (refinedGysin f I r hr s p a) =
      totalTestGysin f I E d hE s r hr p (p+r) rfl
        (properChowPushOver (z) (sV) s (by simp only [affineZero_over_assoc,Category.id_comp]) (p+r) a) := by
  have H₀ := proper_gysinOnAt_models (z) ((π) ≫ f) f (by simp only [affineZero_over_assoc,Category.id_comp]) I (D) (J)
    rfl rfl r hr (sV) s (by simp only [affineZero_over_assoc,Category.id_comp]) (sW) (sV')
    (Iso.refl _) (e) (Category.id_comp _) (centerBundle_field f I E d hE s)
    (z') (by simp only [affineZero_over_assoc,Category.id_comp]) (centerZero f I E d hE)
    (centerZero_over f I E d hE) ((Category.id_comp _).trans (centerZero_toBundle f I E d hE).symm)
    p (p+r) rfl a
  exact (congrArg (properChowPushOver (z') (sV') (sW) (by simp only [affineZero_over_assoc,Category.id_comp]) p)
    (DFunLike.congr_fun (properChowPush_id (sW) p) _).symm).trans H₀

end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation.ChernAction
