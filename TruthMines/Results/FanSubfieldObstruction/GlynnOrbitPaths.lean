module

public import TruthMines.Results.FanSubfieldObstruction.GlynnOrbitEdgeChecks
public import TruthMines.Results.FanSubfieldObstruction.GlynnOrbitLift
public import TruthMines.Results.FanSubfieldObstruction.GlynnOrbitExclusion

@[expose] public section

namespace TruthMines.FanSubfieldObstruction.GlynnOrbitTable

/-- Within each computed orbit, the certified predecessor strictly decreases
until its reduced row pair agrees with one of the 71 representatives. -/
theorem paths (i : Fin 19272) : ∃ j, GlynnOrbitPath (rep j) (node i) := by
  induction i using WellFoundedLT.induction with
  | _ i ih =>
    have hc := edge_checks i
    by_cases h : predecessor i = i
    · simp only [EdgeCheck, h, ↓reduceIte] at hc
      have he : node i = rep (orbit i) := by
        unfold node rep
        congr 1
        · exact hc.1
        · exact hc.2
      exact ⟨orbit i, by rw [he]⟩
    · have edge := transport i hc h
      simp only [EdgeCheck, h, ↓reduceIte] at hc
      obtain ⟨j,path⟩ := ih (predecessor i) hc.1
      exact ⟨j, path.tail edge⟩

end TruthMines.FanSubfieldObstruction.GlynnOrbitTable
