module

public import TruthMines.Results.MetricVoting.Four.Statement
import TruthMines.Results.MetricVoting.Four.Lower
import TruthMines.Results.MetricVoting.Four.Metric
import TruthMines.Results.MetricVoting.Four.Mixed
import TruthMines.Results.MetricVoting.Four.Scalar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exact four-candidate distortion and a numerical enclosure -/

@[expose] public section

namespace TruthMines.MetricVoting.Four

private theorem lower {D : ℝ} (h : Attainable D) : FamilyBound D := by
  have hn := necessary h
  have hD : 0 ≤ D := by
    by_contra! hneg
    have := lower_decimal hn
    rw [max_eq_right hneg.le] at this
    linarith
  rwa [max_eq_left hD] at hn

private theorem upper {D : ℝ} (h : FamilyBound D) : WeaklyAttainable D := by
  have hd := lower_decimal h
  have hL : (52478:ℝ)/100000 ≤ (D-1)/2 := by linarith
  have hs := responses_of_envelope (by linarith) (family_envelope h)
  have hu := sufficient (by linarith) (star_of_responses hs) (mixed_of_lower hL)
  rwa [show 1+2*((D-1)/2) = D by ring] at hu

/-- The four-candidate extremal family suffices for arbitrary finite electorates. -/
theorem sharp (D : ℝ) : Attainable D ↔ FamilyBound D :=
  ⟨lower, fun h => (upper h).strict⟩

/-- The same threshold holds for weakly consistent pseudometrics. -/
theorem sharp_weak (D : ℝ) : WeaklyAttainable D ↔ FamilyBound D :=
  ⟨fun h => lower h.strict, upper⟩

/-- A numerical enclosure of the optimal guarantee. -/
theorem enclosure : ¬ Attainable 2.0495737 ∧ WeaklyAttainable 2.049574 :=
  ⟨fun h => (lt_irrefl _) (lower_decimal (lower h)), upper upper_decimal⟩

end TruthMines.MetricVoting.Four
