module

public import TruthMines.Results.MultilinearStrength.Statement
import TruthMines.Results.MultilinearStrength.Partition
import TruthMines.Results.MultilinearStrength.Factors

/-!
# Proofs for Multilinear Polynomial Strength vs Partition Rank
-/

namespace TruthMines.Results.MultilinearStrength
open TruthMines.Core.Algebra TruthMines.Core.Algebra.PolynomialStrength.Quartic
open TruthMines.Core.Algebra.PartitionRank (multilinear)
noncomputable section

public theorem separation : Claim.separation := by
  intro K _ _ _ t
  obtain ⟨hh, hs, hu⟩ := strength_upper (I := Fin t) (K := K)
  have hl := partition_lower (I := Fin t) (K := K)
  rw [Fintype.card_fin] at hs hu hl
  exact ⟨by simp [Idx, mul_comm], hh, hs, hu, hl, by omega⟩

public theorem complex_example : Claim.complex_example := by
  let : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
  obtain ⟨hc, hh, _, hu, hl, _⟩ := separation ℂ 1
  exact ⟨hc, hh, hu, by omega, by omega⟩

end
end TruthMines.Results.MultilinearStrength
