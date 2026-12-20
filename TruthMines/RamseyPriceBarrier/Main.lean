module

public import TruthMines.RamseyPriceBarrier.Data
public import TruthMines.RamseyPriceBarrier.Profile

/-!
# A limit on local pivot prices for diagonal Ramsey numbers

This is a theorem about a proof method for Erdős problem 77. The quantity
bounded below is the base certified by the price criterion. The theorem
does not give a lower bound for Ramsey numbers.
-/

@[expose] public section

open Real Set

namespace TruthMines.RamseyPriceBarrier

/-- No cover with these local prices gives an exponential base below 2.692. -/
theorem price_barrier {F : ℝ → ℝ} (h : Cover F) : 2692/1000 < exp (2 * F (1/2)) := by
  exact check_sound verified h

/-- Specialization to the symmetric profile criterion with normalized
plans, reversible colour order, and the stated price tests. -/
theorem profile_barrier {F : ℝ → ℝ} (h : ProfileCriterion F) :
    2692/1000 < exp (2 * F (1/2)) :=
  price_barrier h.cover

end TruthMines.RamseyPriceBarrier
