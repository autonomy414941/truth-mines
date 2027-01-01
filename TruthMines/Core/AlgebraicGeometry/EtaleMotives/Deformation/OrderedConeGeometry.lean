/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.RefinedPairTower
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.ProperRefinedGysin

/-! # A Cartesian model for the bundle tower in the order in which Gysin is applied -/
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
local notation "iA" => (I.comap f).subschemeι
local notation "iB" => (J.comap g).subschemeι
local notation "pA" => pulledNormalProjection f I r hr
local notation "pB" => pulledNormalProjection g J d hd
local notation "nA" => refinedNormalOver f I r hr
local notation "nB" => refinedNormalOver g J d hd
local notation "fB" => iB ≫ f
local notation "fN" => pB ≫ fB
local notation "j" => (I.comap fN).subschemeι
local notation "π" => pulledNormalProjection fN I r hr
local notation "w" => testCenterMap pB fB I
local notation "u" => testBundleMap pB fB I r hr
local notation "v" => testBundleMap iB f I r hr
local notation "o" => orderedCenterToCommon f I g J
local notation "P" => refinedPairProjection f I r hr g J d hd
/-- A pasted rectangle: the middle edge belongs to the normal bundle over B,
not to the intrinsic normal cone of its inverse-image centre. -/
theorem orderedBundle_cartesian :
    IsPullback (u ≫ v) (π ≫ j) nA nB :=
  (testBundleOver_cartesian pB fB I r hr).paste_horiz
    (testBundleOver_cartesian iB f I r hr)
def orderedBundleModel :
    pulledNormalBundle fN I r hr ≅ refinedBundlePair f I r hr g J d hd :=
  (orderedBundle_cartesian f I r hr g J d hd).isoPullback
local notation "e" => orderedBundleModel f I r hr g J d hd
@[reassoc (attr := simp)] theorem orderedBundleModel_fst :
    (e).hom ≫ pullback.fst nA nB = u ≫ v :=
  (orderedBundle_cartesian f I r hr g J d hd).isoPullback_hom_fst
@[reassoc (attr := simp)] theorem orderedBundleModel_snd :
    (e).hom ≫ pullback.snd nA nB = π ≫ j :=
  (orderedBundle_cartesian f I r hr g J d hd).isoPullback_hom_snd
theorem orderedBundle_center_square :
    IsPullback (e).hom (π ≫ w) P (o).hom := by
  apply IsPullback.of_horiz_isIso
  constructor
  apply pullback.hom_ext
  · simp only [Category.assoc,refinedPairProjection_fst,orderedBundleModel_fst_assoc,
      orderedCenterToCommon_fst,testBundle_projection,testBundle_projection_assoc]
  · simp only [Category.assoc,refinedPairProjection_snd,orderedBundleModel_snd_assoc,
      orderedCenterToCommon_snd,testCenter_ambient]
end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation

/-! ## Both projections of the ordered iterated cone in the common bundle product -/
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
open ChangeAmbient Vistoli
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
local notation "eB" => refinedConeEmbedding g J d hd
local notation "qB" => globalConeInclusion (b) ≫ globalToOriginal (b)
local notation "nA" => refinedNormalOver f I r hr
local notation "nB" => refinedNormalOver g J d hd
local notation "fB" => iB ≫ f
local notation "fN" => pB ≫ fB
local notation "fC" => eB ≫ fN
local notation "KL" => I.comap fC
local notation "KR" => (a).comap qB
local notation "π" => pulledNormalProjection fN I r hr
local notation "e" => orderedBundleModel f I r hr g J d hd
local notation "uMap" => testBundleMap (eB) fN I r hr
local notation "ic" => refinedConeEmbedding fC I r hr
local notation "v" => vistoliIteratedConeInclusion a b
local notation "w" => refinedCornerEmbedding f I r hr g J d hd
theorem orderedCone_structural : fC = qB ≫ f := by
  simpa only [refinedNormalOver,Category.assoc] using (refinedConeEmbedding_ambient_assoc g J d hd f)
theorem orderedCone_inputIdeal : KL = KR := by
  rw [orderedCone_structural,I.comap_comp]
local notation "c" => eqToHom (congrArg globalNormalCone (orderedCone_inputIdeal f I g J d hd))
private theorem coneOver_transport {T : Scheme.{u}} {D F : T.IdealSheafData} (hh : D=F) :
    eqToHom (congrArg globalNormalCone hh) ≫ globalConeInclusion F ≫ globalToOriginal F =
      globalConeInclusion D ≫ globalToOriginal D := by subst F; simp
private theorem coneOn_congr {U V : Scheme.{u}} {p q : U ⟶ V} (eq : p=q) (D : V.IdealSheafData)
    (F : U.IdealSheafData) (ha : F=D.comap p) (hb : F=D.comap q) :
    coneOn p D F ha = coneOn q D F hb := by subst q; rfl
private theorem coneOn_start_transport {U V : Scheme.{u}} (q : U ⟶ V) (D : V.IdealSheafData)
    {E F : U.IdealSheafData} (hh : E=F) (hF : F=D.comap q) :
    eqToHom (congrArg globalNormalCone hh) ≫ coneOn q D F hF = coneOn q D E (hh.trans hF) := by
  subst F; simp
@[reassoc] private theorem actualCone_over {T : Scheme.{u}} (K : T.IdealSheafData) :
    normalConeToCenter K ≫ K.subschemeι = globalConeInclusion K ≫ globalToOriginal K :=
  normalConeToCenter_ambient K
/-- Compare the two maps first on the *original* normal cone and on the test base.
These two coordinates together detect equality in the pulled original normal
bundle. The map on original normal cones by itself need not be monic. -/
theorem orderedCone_geometry [_root_.AlgebraicGeometry.IsNoetherian S] :
    ic ≫ uMap ≫ (e).hom = c ≫ v ≫ w := by
  let l := ic ≫ uMap ≫ (e).hom
  let m := c ≫ v ≫ w
  have h₂ : l ≫ pullback.snd nA nB = m ≫ pullback.snd nA nB := by
    simp only [l,m,Category.assoc,orderedBundleModel_snd,refinedCornerEmbedding_snd,
      vistoliIteratedConeInclusion_snd_assoc (a) (b) eB,testBundle_projection_assoc,
      refinedConeEmbedding_over_assoc,testCenter_ambient,testCenter_ambient_assoc,actualCone_over_assoc]
    simpa only [Category.assoc] using congrArg (· ≫ eB)
      (coneOver_transport (orderedCone_inputIdeal f I g J d hd)).symm
  change l = m
  apply pullback.hom_ext
  · apply (bundleToCone_cartesian f I r hr).hom_ext
    · simp only [l,m,Category.assoc,orderedBundleModel_fst_assoc,refinedCornerEmbedding_fst_assoc,
        testBundle_toCone,testBundle_toCone_assoc,refinedConeEmbedding_toOriginalCone,
        refinedConeEmbedding_toOriginalCone_assoc,vistoliIteratedConeInclusion_fst_assoc (a) (b) (coneMap f I)]
      rw [iterated_coneOn,coneOn_start_transport (qB ≫ f) I (orderedCone_inputIdeal f I g J d hd) (I.comap_comp qB f).symm]
      simpa only [coneOn,eqToHom_refl,Category.id_comp] using
        coneOn_congr (orderedCone_structural f g J d hd) I KL rfl
          ((orderedCone_inputIdeal f I g J d hd).trans (I.comap_comp qB f).symm)
    · apply (cancel_mono iA).mp
      simp only [Category.assoc]
      change l ≫ pullback.fst nA nB ≫ nA = m ≫ pullback.fst nA nB ≫ nA
      rw [pullback.condition]
      simpa only [Category.assoc] using congrArg (· ≫ nB) h₂
  · exact h₂
end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation

/-! ## Injective flat pullback to the common pair of normal bundles -/
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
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
variable (s : S ⟶ Spec (.of k)) [_root_.AlgebraicGeometry.IsNoetherian S]
  [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
attribute [local instance] NormalDeformation.centerNoetherian NormalDeformation.bundleNoetherian
local notation "sW" => pullback.snd iA iB ≫ iB ≫ s
local notation "ha" => VectorTotalSpace.pureFibers _ r (pulledFrames (nB ≫ f) I r hr)
local notation "hb" => pureDimension_of_cartesian (firstNormalCenter_cartesian f I g J d hd)
  (VectorTotalSpace.pureFibers _ d (pulledFrames g J d hd))
local instance : _root_.AlgebraicGeometry.IsNoetherian (pullback iA iB) := noetherian_of_immersion (pullback.snd iA iB)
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
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation

/-! ## Exchanging factors in the injective detection square -/
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
open ChangeAmbient ChowPush
@[expose] public noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {k : Type u} [Field k] {X Y S : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian S]
  (s : S ⟶ Spec (.of k)) [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
  (f : S ⟶ X) (I : X.IdealSheafData) (r : ℕ) (hr : LocallyRegularSequence I r)
  (g : S ⟶ Y) (J : Y.IdealSheafData) (d : ℕ) (hd : LocallyRegularSequence J d)
attribute [local instance] NormalDeformation.centerNoetherian NormalDeformation.bundleNoetherian
local notation "iA" => (I.comap f).subschemeι
local notation "iB" => (J.comap g).subschemeι
local notation "a" => refinedNormalOver f I r hr
local notation "b" => refinedNormalOver g J d hd
local notation "PA" => refinedPairProjection f I r hr g J d hd
local notation "PB" => refinedPairProjection g J d hd f I r hr
local notation "hA" => refinedPair_pure f I r hr g J d hd s
local notation "hB" => refinedPair_pure g J d hd f I r hr s
local notation "σ" => (pullbackSymmetry a b).hom
local notation "τ" => (pullbackSymmetry iA iB).hom
local notation "sA" => pullback.fst iA iB ≫ iA ≫ s
local notation "sB" => pullback.fst iB iA ≫ iB ≫ s
local instance : _root_.AlgebraicGeometry.IsNoetherian (pullback iA iB) := noetherian_of_immersion (pullback.fst iA iB)
local instance : _root_.AlgebraicGeometry.IsNoetherian (pullback iB iA) := noetherian_of_immersion (pullback.fst iB iA)
theorem supportSwap_field : τ ≫ sB = sA := by
  rw [pullbackSymmetry_hom_comp_fst_assoc,←pullback.condition_assoc]
theorem pairSwap_field : σ ≫ PB ≫ sB = PA ≫ sA := by
  rw [←Category.assoc,←refinedPairProjection_swap,Category.assoc,supportSwap_field]
theorem pairSwap_cartesian : IsPullback σ PA PB τ :=
  IsPullback.of_horiz_isIso ⟨(refinedPairProjection_swap f I r hr g J d hd).symm⟩
theorem pairFlat_push_swap (p : ℤ) (x : ChowGroup (.ofField sA) p) :
    properChowPushOver σ (PB ≫ sB) (PA ≫ sA) (pairSwap_field s f I r hr g J d hd)
      (p+(r+d:ℕ)) (fieldFlatChowPull PA sA _ rfl hA p (p+(r+d:ℕ)) (by omega) x) =
    fieldFlatChowPull PB sB _ rfl hB p (p+(r+d:ℕ)) rfl
      (properChowPushOver τ sB sA (supportSwap_field s f I g J) p x) := by
  have hA' : FibersOfPureDimension PA (r+d) := by simpa only [Nat.add_comm] using hA
  exact DFunLike.congr_fun (properFlatOver σ PA PB τ (pairSwap_cartesian f I r hr g J d hd)
    sB sA (supportSwap_field s f I g J) (pairSwap_field s f I r hr g J d hd) hA' hB p) x
end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
