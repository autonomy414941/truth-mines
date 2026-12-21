import TruthMines.MultilinearStrength.Partition
import TruthMines.MultilinearStrength.Factors
import Mathlib.Basic.Complex.Basic

/-! A negative answer to Chen and Zhao, Question 6.1. The additive
gap grows linearly already on direct sums of a fixed four-tensor. -/

namespace TruthMines.MultilinearStrength
open TruthMines.Core.Algebra TruthMines.Core.Algebra.PolynomialStrength.Quartic
open TruthMines.Core.Algebra.PartitionRank (multilinear)
noncomputable section

theorem separation (K : Type) [Field K] [Infinite K] [NeZero (2 : K)] (t : ℕ) :
    let T := table (Fin t) K
    Fintype.card (Idx (Fin t)) = 8 * t ∧
    (multilinear T).IsHomogeneous 4 ∧
    Splits (multilinear T) (6*t) ∧
    strength (multilinear T) ≤ 6*t ∧
    25*t ≤ 4 * PartitionRank.rank T ∧
    4 * strength (multilinear T) + t ≤ 4 * PartitionRank.rank T := by
  obtain ⟨hh,hs,hu⟩ := strength_upper (I := Fin t) (K := K)
  have hl := partition_lower (I := Fin t) (K := K)
  rw [Fintype.card_fin] at hs hu hl
  exact ⟨by simp [Idx,mul_comm],hh,hs,hu,hl,by omega⟩

theorem complex_example :
    let T := table (Fin 1) ℂ
    Fintype.card (Idx (Fin 1)) = 8 ∧
    (multilinear T).IsHomogeneous 4 ∧
    strength (multilinear T) ≤ 6 ∧ 7 ≤ PartitionRank.rank T ∧
    strength (multilinear T) < PartitionRank.rank T := by
  let : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
  obtain ⟨hc,hh,_,hu,hl,_⟩ := separation ℂ 1
  exact ⟨hc,hh,hu,by omega,by omega⟩

end
end TruthMines.MultilinearStrength
