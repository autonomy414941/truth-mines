/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.FlagDoubleFaces
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.FlagPuncturedCenter

/-! # The old punctured strip is the deformation of the composite times Gₘ -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.Geometry.EtaleMotives.NormalDeformation
open ChangeAmbient
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {k : Type u} [Field k] {Z X : Scheme.{u}} (s : Z ⟶ Spec (.of k)) (I : Z.IdealSheafData)
variable (i : X ⟶ I.subscheme) [IsClosedImmersion i]
local notation "K" => flagSecondIdeal s I i
local notation "j" => productInclusion I s
local notation "a" => i ≫ I.subschemeι
local notation "B" => Scheme.Hom.ker (a)
local notation "T" => torusBase k
local notation "z" => pullback.fst s (T)
local notation "x" => i ≫ I.subschemeι ≫ s

theorem flagTorusAmbientProjectionCartesian :
    IsPullback (flagTorusAmbient s I i) (pullback.fst (x) (T)) (z) (a) := by
  apply IsPullback.of_right _ (flagTorusAmbient_fst s I i) (IsPullback.of_hasPullback s (T)).flip
  rw [flagTorusAmbient_snd]
  exact (IsPullback.of_hasPullback (x) (T)).flip

theorem flagSecondIdeal_puncture : (K).comap (j) = (B).comap (z) := by
  have H := flagTorusAmbientCartesian s I i
  have G := flagTorusAmbientProjectionCartesian s I i
  change (flagCylinderEmbedding s I i).ker.comap (j) = _
  calc
    _ = (flagTorusAmbient s I i).ker := by
      rw [←Scheme.IdealSheafData.ker_fst_of_isClosedImmersion,←H.isoPullback_hom_fst,
        Scheme.Hom.ker_comp_of_isIso]
    _ = _ := by
      rw [←Scheme.IdealSheafData.ker_fst_of_isClosedImmersion,←G.isoPullback_hom_fst,
        Scheme.Hom.ker_comp_of_isIso]

/-- Viewed over Z the actual old punctured strip is the flat base change
of the ordinary deformation for the composite X → Z. -/
def flagPunctureIso :
    globalDeformation ((K).comap (j)) ≅ pullback (z) (globalToOriginal (B)) :=
  eqToIso (congrArg globalDeformation (flagSecondIdeal_puncture s I i)) ≪≫
    asIso (ChangeAmbient.comparison (z) (B))

/-- Over the original parameter torus this base change is the product
of the composite's deformation with that torus. -/
def flagPuncturedStripIso :
    pullback (flagOldTime s I i) (torusInclusion k) ≅
      pullback (globalToOriginal (B) ≫ s) (T) :=
  (flagOldTime_puncturedCartesian s I i).isoPullback.symm ≪≫ flagPunctureIso s I i ≪≫
    pullbackSymmetry _ _ ≪≫ pullbackRightPullbackFstIso ..

end
end TruthMines.Core.Geometry.EtaleMotives.NormalDeformation
