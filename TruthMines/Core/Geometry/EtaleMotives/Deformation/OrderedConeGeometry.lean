/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.OrderedBundleModel
/-! # Both projections of the ordered iterated cone in the common bundle product -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.Geometry.EtaleMotives.NormalDeformation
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
theorem orderedCone_geometry [AlgebraicGeometry.IsNoetherian S] :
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
end TruthMines.Core.Geometry.EtaleMotives.NormalDeformation
