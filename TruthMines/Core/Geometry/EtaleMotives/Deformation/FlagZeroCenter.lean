/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.FlagPuncturedCenter
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.CenterRestrictions

/-! # The flag centre in the old time-zero normal cone
The intersection is exactly the original X on the cone's zero section.
This identifies the restricted centre, not the whole double deformation fibre. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.Geometry.EtaleMotives.NormalDeformation
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {k : Type u} [Field k] {Z X : Scheme.{u}} (s : Z ⟶ Spec (.of k)) (I : Z.IdealSheafData)
variable (i : X ⟶ I.subscheme)
local notation "π" => pullback.fst (I.subschemeι ≫ s) (polynomialProjection k)
local notation "p" => pullback.snd i (π) ≫ pullback.snd (I.subschemeι ≫ s) (polynomialProjection k)
local notation "x" => i ≫ I.subschemeι ≫ s
local notation "c" => globalConeInclusion I

def flagCylinderZero : X ⟶ flagCylinder s I i :=
  (flagCylinderCartesian s I i).lift (𝟙 _) ((x) ≫ zeroOnLine k) (by simp)
@[reassoc] theorem flagCylinderZero_fst :
    flagCylinderZero s I i ≫ pullback.fst i (π) = 𝟙 _ :=
  (flagCylinderCartesian s I i).lift_fst ..
@[reassoc] theorem flagCylinderZero_time :
    flagCylinderZero s I i ≫ (p) = (x) ≫ zeroOnLine k :=
  (flagCylinderCartesian s I i).lift_snd ..

theorem flagCylinderZeroCartesian :
    IsPullback (flagCylinderZero s I i) ((x) ≫ (originBaseIso k).inv) (p) (originInclusion k) := by
  have ht : originInclusion k ≫ polynomialProjection k = (originBaseIso k).hom := by
    apply (cancel_epi (originBaseIso k).inv).mp
    simp
  apply IsPullback.of_right _ (by simp only [flagCylinderZero_time,Category.assoc,baseOrigin_inclusion])
    (flagCylinderCartesian s I i)
  rw [flagCylinderZero_fst,ht]
  exact IsPullback.of_horiz_isIso ⟨by simp⟩

private theorem flagCylinderZero_center :
    flagCylinderZero s I i ≫ pullback.snd i (π) = i ≫ centerAtZero I s ≫ (centerProductIso I s).hom := by
  apply pullback.hom_ext
  · simp only [Category.assoc,←pullback.condition (f:=i) (g:=π),flagCylinderZero_fst_assoc,Category.id_comp,
      centerProductIso,(centerProductCartesian I s).isoPullback_hom_fst,centerAtZero_projection,Category.comp_id]
  · simp only [Category.assoc,centerProductIso,(centerProductCartesian I s).isoPullback_hom_snd,
      centerAtZero_time]
    simpa only [Category.assoc] using flagCylinderZero_time s I i

variable [IsClosedImmersion i]
@[reassoc] theorem flagCylinderZero_embedding :
    flagCylinderZero s I i ≫ flagCylinderEmbedding s I i = (i ≫ normalZeroSection I s) ≫ (c) := by
  rw [Category.assoc,normalZeroSection_inclusion,flagCylinderEmbedding,
    ←Category.assoc,flagCylinderZero_center,centerProductInclusion]
  simp

theorem flagZeroCenterCartesian :
    IsPullback (i ≫ normalZeroSection I s) (flagCylinderZero s I i) (c) (flagCylinderEmbedding s I i) := by
  apply IsPullback.of_right _ (flagCylinderZero_embedding s I i).symm (normalConeOriginCartesian I s).flip
  rw [flagCylinderEmbedding_oldTime]
  have e : (i ≫ normalZeroSection I s) ≫ normalConeToOrigin I s = (x) ≫ (originBaseIso k).inv := by
    rw [Category.assoc]
    dsimp only [normalZeroSection]
    rw [(normalConeOriginCartesian I s).lift_snd]
    simp only [Category.assoc]
  rw [e]
  exact (flagCylinderZeroCartesian s I i).flip

theorem flagSecondIdeal_zero : (flagSecondIdeal s I i).comap (c) = (i ≫ normalZeroSection I s).ker := by
  have H := flagZeroCenterCartesian s I i
  change (flagCylinderEmbedding s I i).ker.comap (c) = _
  rw [←Scheme.IdealSheafData.ker_fst_of_isClosedImmersion,←H.isoPullback_hom_fst,
    Scheme.Hom.ker_comp_of_isIso]
end
end TruthMines.Core.Geometry.EtaleMotives.NormalDeformation
