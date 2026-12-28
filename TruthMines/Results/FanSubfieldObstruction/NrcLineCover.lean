module

public import TruthMines.Results.FanSubfieldObstruction.NrcCoverChecks
public import TruthMines.Results.FanSubfieldObstruction.NrcChartReduction

/-!
# Coverage of all admissible three-pivot normal chart lines
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.FanSubfieldObstruction.NrcOrbitTable

open GlynnBoundary GlynnChartCover NrcSecant

private theorem same_normal_chart {x y : NormalChartLine}
    (ho : x.origin = y.origin) (hd : x.direction = y.direction) : x = y := by
  have eq : x.pivot = y.pivot := by
    apply Fin.ext
    rcases lt_trichotomy x.pivot.val y.pivot.val with h | h | h
    · have hz := y.before x.pivot h
      rw [← hd, x.pivot_entry.2] at hz
      exact (one_ne_zero hz).elim
    · exact h
    · have hz := x.before y.pivot h
      rw [hd, y.pivot_entry.2] at hz
      exact (one_ne_zero hz).elim
  cases x; cases y; congr

/-- Every admissible `NormalChartLine` with `pivot ≠ 9` occurs in the `21,585`-node orbit table. -/
theorem nrc_covers (line : NormalChartLine) (hadm : line.Admissible)
    (hne9 : line.pivot ≠ 9) : ∃ i : Fin 21585, nrcNode i = line := by
  obtain ⟨p, a, b, hb, _, hu, hv⟩ := three_pivot_chart_of_line line hne9
  obtain ⟨i, h1, h2⟩ := Cover.complete p a b hb (by
    intro s hz1 hz2
    have ho0 : nrcForbiddenForm s (GlynnChartCover.height (GlynnChartCover.origin p a)) = 0 :=
      (nrcZeros_iff p false s a).mp hz1
    have hd0 : nrcForbiddenForm s (GlynnChartCover.height (GlynnChartCover.direction p b)) = 0 :=
      (nrcZeros_iff p true s b).mp hz2
    rw [hu] at ho0
    rw [hv] at hd0
    rcases hadm (nrcTailRow s) (nrcHeadLabel s) (nrcHead_notMem s) with hn | hn
    · exact hn ho0
    · exact hn hd0)
  refine ⟨i, same_normal_chart ?_ ?_⟩
  · rw [nrcNode_origin, h1]
    exact hu
  · rw [nrcNode_direction, h2]
    exact hv

end TruthMines.FanSubfieldObstruction.NrcOrbitTable
