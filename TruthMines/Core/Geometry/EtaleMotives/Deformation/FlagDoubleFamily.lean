/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.CenterProduct

/-! # The two time coordinates for a flag of closed immersions -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.Geometry.EtaleMotives.NormalDeformation
@[expose] public noncomputable section
universe u
variable {k : Type u} [Field k] {Z X : Scheme.{u}} (s : Z ⟶ Spec (.of k)) (I : Z.IdealSheafData)
variable (i : X ⟶ I.subscheme) [IsClosedImmersion i]
local notation "π" => pullback.fst (I.subschemeι ≫ s) (polynomialProjection k)

/-- This is the fibre product of X with the centre's actual parameter cylinder. -/
abbrev flagCylinder := pullback i (π)

def flagCylinderEmbedding : flagCylinder s I i ⟶ globalDeformation I :=
  pullback.snd i (π) ≫ centerProductInclusion I s

instance : IsClosedImmersion (flagCylinderEmbedding s I i) := by
  unfold flagCylinderEmbedding; infer_instance

/-- The second deformation uses the ideal of X × A¹ in the first total space. -/
def flagSecondIdeal := Scheme.Hom.ker (flagCylinderEmbedding s I i)

abbrev flagDoubleFamily := globalDeformation (flagSecondIdeal s I i)

def flagOldTime : flagDoubleFamily s I i ⟶ polynomialScheme k :=
  globalToOriginal (flagSecondIdeal s I i) ≫ globalTime s I

def flagNewTime : flagDoubleFamily s I i ⟶ polynomialScheme k :=
  globalTime (globalToOriginal I ≫ s) (flagSecondIdeal s I i)

@[reassoc] theorem flagCylinderEmbedding_oldTime :
    flagCylinderEmbedding s I i ≫ globalTime s I =
      pullback.snd i (π) ≫ pullback.snd _ _ := by
  simp [flagCylinderEmbedding]

@[reassoc] theorem flagCylinderEmbedding_ambient :
    flagCylinderEmbedding s I i ≫ globalToOriginal I =
      pullback.fst i (π) ≫ i ≫ I.subschemeι := by
  simp only [flagCylinderEmbedding,Category.assoc,centerProductInclusion_ambient,
    ← pullback.condition_assoc]

end
end TruthMines.Core.Geometry.EtaleMotives.NormalDeformation
