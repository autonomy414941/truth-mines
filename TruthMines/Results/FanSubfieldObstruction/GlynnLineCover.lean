module

public import TruthMines.Results.FanSubfieldObstruction.GlynnCoverChecks
public import TruthMines.Results.FanSubfieldObstruction.GlynnForbiddenMasks

@[expose] public section

namespace TruthMines.FanSubfieldObstruction.GlynnOrbitTable

open GlynnBoundary GlynnChartCover

private theorem same_chart {x y : GlynnChartLine} (ho : x.origin = y.origin)
    (hd : x.direction = y.direction) : x = y := by
  have eq : x.pivot = y.pivot := by
    apply Fin.ext
    rcases lt_trichotomy x.pivot.val y.pivot.val with h | h | h
    · have hz := y.before x.pivot.castSucc h
      rw [← hd,x.pivot_entry.2] at hz
      exact (one_ne_zero hz).elim
    · exact h
    · have hz := x.before y.pivot.castSucc h
      rw [hd,y.pivot_entry.2] at hz
      exact (one_ne_zero hz).elim
  cases x; cases y; congr

/-- Every admissible height line occurs in the finite orbit table. -/
theorem covers (line : GlynnChartLine) (ha : line.Admissible) :
    ∃ i, node i = line := by
  obtain ⟨p,a,b,hb,_,hu,hv⟩ := GlynnChartCover.chart_of_line line
  obtain ⟨i,h1,h2⟩ := Cover.complete p a b hb (by
    intro s hz1 hz2
    have h1 := (zeros_iff p false s a).mp hz1
    have h2 := (zeros_iff p true s b).mp hz2
    change forbiddenForm s (height (origin p a)) = 0 at h1
    change forbiddenForm s (height (direction p b)) = 0 at h2
    rw [hu] at h1
    rw [hv] at h2
    exact ((admissible_iff_forbidden_forms line).mp ha s).elim (fun hn => hn h1) (fun hn => hn h2))
  refine ⟨i,same_chart ?_ ?_⟩
  · rw [node_origin,h1]
    exact hu
  · rw [node_direction,h2]
    exact hv

end TruthMines.FanSubfieldObstruction.GlynnOrbitTable
