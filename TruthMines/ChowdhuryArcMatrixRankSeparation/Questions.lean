import TruthMines.Frontier
import TruthMines.ChowdhuryArcMatrixRankSeparation.Converse
import TruthMines.ChowdhuryArcMatrixRankSeparation.EightPointQuestions

/-! # The scope of the full-row-rank and coordinate-unit tests for arc matrices -/

open Matrix TruthMines.ArcMatrix

namespace TruthMines.ChowdhuryArcMatrixRankSeparation

/-- Theorem C. Every parameter choice outside Fan's interval fails even the
coordinate-unit test over some finite extension of the prime field. -/
@[open_question, search_keys "Fan Theorem 4.4" "Chowdhury arc matrix" "coordinate unit" "MDS conjecture"]
def FanIntervalNecessaryForWeightOne : Prop :=
  ∀ (p m b e : ℕ) [Fact p.Prime], 1 ≤ b → b+1 ≤ m →
    m ∉ Set.Icc (b+e) (b+e+min (b-1) ((e+1)*(p-2))) →
    ∃ L : IntermediateField (ZMod p) (AlgebraicClosure (ZMod p)), Finite L ∧
      ∃ t : Fin m → L, Function.Injective t ∧ IsArc (rectVandermonde t 1 (b+1)) ∧
        ∀ C : Row m b, Pi.single C 1 ∉ Set.range (chowdhury (rectVandermonde t 1 (b+1)) e).mulVec

theorem fanIntervalNecessaryForWeightOne_proved : FanIntervalNecessaryForWeightOne :=
  fun p m b e _ ↦ fan_interval_converse p m b e

/-- Every normal rational subarc above Fan's interval has deficient rank, over
every field of the given characteristic, in every projective frame. -/
@[open_question, search_keys "normal rational curve" "Fan rank theorem converse" "Chowdhury matrix"]
def NormalRationalSubarcRankObstruction : Prop :=
  ∀ (F : Type) [Field F] (p : ℕ) [Fact p.Prime] [CharP F p] (m b e : ℕ)
    (v : Matrix (Fin m) (Fin (b+1)) F), IsNormalRationalSubarc v → 1 ≤ b →
    b+e+min (b-1) ((e+1)*(p-2)) < m → (chowdhury v e).rank < Fintype.card (Row m b)

theorem normalRationalSubarcRankObstruction_proved : NormalRationalSubarcRankObstruction :=
  fun _ _ _ _ _ _ _ _ _ ↦ nrc_rank_deficient

end TruthMines.ChowdhuryArcMatrixRankSeparation
