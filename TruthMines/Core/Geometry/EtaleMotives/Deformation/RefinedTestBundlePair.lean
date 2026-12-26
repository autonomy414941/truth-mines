/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.RefinedBundlePair
/-! # Iterated normal bundles as genuine Cartesian products over the test -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.Geometry.EtaleMotives.NormalDeformation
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
end TruthMines.Core.Geometry.EtaleMotives.NormalDeformation
