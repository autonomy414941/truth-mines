import TruthMines.Frontier
import TruthMines.TolerantRadon.FiniteBounds
import TruthMines.TolerantRadon.Realization

/-! # Finite tolerant Radon bounds and the generalized McMullen question -/

namespace TruthMines.TolerantRadon

open TolerantTverberg

/-- The two finite guarantees with the same binomial volume hypothesis. -/
@[open_question, search_keys "tolerant Radon number" "neighborly reorientation" "Cover function-counting theorem"]
def FiniteTolerantRadonBounds : Prop :=
  (∀ n d t : ℕ, 2 * binomialVolume (n - 1) d * binomialVolume n t < 2 ^ n →
    tolerantTverbergThreshold d 2 t ≤ (n : ENat)) ∧
  (∀ n r t : ℕ, 0 < r → r < n →
    2 * binomialVolume (n - 1) (n - r - 1) * binomialVolume n t < 2 ^ n →
    (n : ENat) ≤ neighborlyCapacity r t ∧ neighborlyCapacity r t ≤ realNeighborlyCapacity r t) ∧
  (∀ r : ℕ, 0 < r → neighborlyCapacity r 0 = ⊤)

/-- The affine and oriented-matroid guarantees follow from antipodal shattering. -/
theorem finiteTolerantRadonBounds_proved : FiniteTolerantRadonBounds :=
  ⟨fun _ _ _ => tolerantRadonThreshold_le, fun _ r t hr hrn h =>
    ⟨le_neighborlyCapacity hr hrn t h, neighborlyCapacity_le_real r t⟩, fun _ => neighborlyCapacity_zero⟩

/-- Hernández-Ortiz, Knauer and Montejano, Question 1.5, in its admissible range. -/
@[open_question, search_keys "generalized McMullen problem" "neighborly reorientations" "Hernández-Ortiz Knauer Montejano Question 1.5"]
def GeneralizedMcMullenFormula : Prop :=
  ∀ r k : ℕ, 1 ≤ k → 2 * k + 1 ≤ r →
    neighborlyCapacity r k = ((r + (r - 1) / k : ℕ) : ENat)

/-- At rank 78 and neighborliness two the formula gives 116. -/
theorem not_generalizedMcMullenFormula : ¬ GeneralizedMcMullenFormula := by
  intro h
  have hle := finite_neighborliness_bounds.2
  rw [h 78 2 (by decide) (by decide)] at hle
  exact (by decide : ¬ (117 : ℕ) ≤ 78 + (78 - 1) / 2) (ENat.natCast_le_natCast.mp hle)

end TruthMines.TolerantRadon
