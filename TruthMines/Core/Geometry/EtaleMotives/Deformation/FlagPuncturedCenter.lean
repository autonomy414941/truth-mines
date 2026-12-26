/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.FlagDoubleFamily
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.ProperProductSquares

/-! # Restricting the second centre to the old punctured time
The centre there is the original closed immersion X → Z multiplied by Gₘ,
with its scheme structure. -/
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
local notation "T" => torusBase k
local notation "J" => productInclusion I s

theorem flagCylinderCartesian :
    IsPullback (pullback.fst i (π)) (p) (x) (polynomialProjection k) :=
  ((IsPullback.of_hasPullback i (π)).flip.paste_horiz
      (IsPullback.of_hasPullback (I.subschemeι ≫ s) (polynomialProjection k)).flip).flip

def flagCylinderTorus : pullback (x) (T) ⟶ flagCylinder s I i :=
  (flagCylinderCartesian s I i).lift (pullback.fst _ _) (pullback.snd _ _ ≫ torusInclusion k)
    (by simpa only [Category.assoc,show torusInclusion k ≫ polynomialProjection k = torusBase k from torusInclusion_over k] using pullback.condition (f := (x)) (g := (T)))

@[reassoc] theorem flagCylinderTorus_fst :
    flagCylinderTorus s I i ≫ pullback.fst i (π) = pullback.fst _ _ :=
  (flagCylinderCartesian s I i).lift_fst ..
@[reassoc] theorem flagCylinderTorus_time :
    flagCylinderTorus s I i ≫ (p) = pullback.snd _ _ ≫ torusInclusion k :=
  (flagCylinderCartesian s I i).lift_snd ..

theorem flagCylinderTorusCartesian :
    IsPullback (flagCylinderTorus s I i) (pullback.snd (x) (T)) (p) (torusInclusion k) := by
  apply IsPullback.of_right _ (flagCylinderTorus_time s I i) (flagCylinderCartesian s I i)
  rw [flagCylinderTorus_fst,show torusInclusion k ≫ polynomialProjection k = torusBase k from torusInclusion_over k]
  exact IsPullback.of_hasPullback (x) (T)

variable [IsClosedImmersion i]

def flagTorusAmbient : pullback (x) (T) ⟶ pullback s (T) :=
  (ChangeAmbient.productTimeCartesian s I).lift (flagCylinderTorus s I i ≫ flagCylinderEmbedding s I i)
    (pullback.snd _ _) (by rw [Category.assoc,flagCylinderEmbedding_oldTime,flagCylinderTorus_time])

@[reassoc] theorem flagTorusAmbient_inclusion :
    flagTorusAmbient s I i ≫ (J) = flagCylinderTorus s I i ≫ flagCylinderEmbedding s I i :=
  (ChangeAmbient.productTimeCartesian s I).lift_fst ..
@[reassoc] theorem flagTorusAmbient_snd :
    flagTorusAmbient s I i ≫ pullback.snd s (T) = pullback.snd _ _ :=
  (ChangeAmbient.productTimeCartesian s I).lift_snd ..
@[reassoc] theorem flagTorusAmbient_fst :
    flagTorusAmbient s I i ≫ pullback.fst s (T) = pullback.fst _ _ ≫ i ≫ I.subschemeι := by
  rw [←productInclusion_toOriginal s I,flagTorusAmbient_inclusion_assoc,
    flagCylinderEmbedding_ambient,flagCylinderTorus_fst_assoc]

/-- The actual fibre product of the second centre over the first punctured strip. -/
theorem flagTorusAmbientCartesian :
    IsPullback (flagTorusAmbient s I i) (flagCylinderTorus s I i)
      (J) (flagCylinderEmbedding s I i) := by
  apply IsPullback.of_right _ (flagTorusAmbient_inclusion s I i) (ChangeAmbient.productTimeCartesian s I).flip
  rw [flagTorusAmbient_snd,flagCylinderEmbedding_oldTime]
  exact (flagCylinderTorusCartesian s I i).flip

end
end TruthMines.Core.Geometry.EtaleMotives.NormalDeformation
