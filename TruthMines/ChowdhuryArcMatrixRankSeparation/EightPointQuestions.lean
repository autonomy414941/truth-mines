import TruthMines.Frontier
import TruthMines.ChowdhuryArcMatrixRankSeparation.NineSeparation
import TruthMines.ChowdhuryArcMatrixRankSeparation.Classification

/-! # Fixed-field separation and the classification of odd fields at eight points -/

open Matrix TruthMines.ArcMatrix

namespace TruthMines.ChowdhuryArcMatrixRankSeparation

/-- Over the field of order nine, every eight-point arc has a coordinate unit
in the column space and some eight-point arc has deficient rank. -/
@[open_question, search_keys "Chowdhury arc matrix" "MDS extension test" "field of order nine"]
def NineFieldWeightOneSeparation : Prop :=
  ∀ (F : Type) [Field F] [Finite F], Nat.card F = 9 →
    (∀ v : Matrix (Fin 8) (Fin 5) F, IsArc v →
      ∃ C : Row 8 4, Pi.single C 1 ∈ Set.range (chowdhury v 1).mulVec) ∧
    (∃ v : Matrix (Fin 8) (Fin 5) F, IsArc v ∧
      (chowdhury v 1).rank < Fintype.card (Row 8 4))

theorem nineFieldWeightOneSeparation_proved : NineFieldWeightOneSeparation :=
  fun F _ _ => fixed_field_separation_of_nine nine_field_weight_one F

/-- The full-row-rank and coordinate-unit tests for all eight-point arcs over
a fixed odd finite field of order at least seven. -/
@[open_question, search_keys "Chowdhury arc matrix" "odd finite fields" "eight-point arcs" "weight one"]
def EightPointOddFieldClassification : Prop :=
  ∀ (F : Type) [Field F] [Finite F] (p : ℕ) [Fact p.Prime] [CharP F p],
    Odd p → 7 ≤ Nat.card F →
    ((∀ v : Matrix (Fin 8) (Fin 5) F, IsArc v →
      (chowdhury v 1).rank = Fintype.card (Row 8 4)) ↔ 5 ≤ p) ∧
    ((∀ v : Matrix (Fin 8) (Fin 5) F, IsArc v →
      ∃ C : Row 8 4, Pi.single C 1 ∈ Set.range (chowdhury v 1).mulVec) ↔
      5 ≤ p ∨ Nat.card F = 9)

theorem eightPointOddFieldClassification_proved : EightPointOddFieldClassification :=
  fun F _ _ p _ _ => eight_point_classification_of_nine nine_field_weight_one F p

end TruthMines.ChowdhuryArcMatrixRankSeparation
