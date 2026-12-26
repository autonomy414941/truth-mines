module

public import TruthMines.Results.VacuumLens.Statement
import TruthMines.Results.VacuumLens.RingCorner

namespace TruthMines.Results.VacuumLens

public theorem rodDiagrams : Claim.rodDiagrams := by
  apply Set.ext
  intro s
  change (∃ e : Exterior, e.Admissible ∧ e.diagram = s) ↔
    s = ([(0,1)], [(1,0)], 1) ∨ s = ([(0,1),(1,0)], [(1,0)], 0)
  constructor
  · rintro ⟨e,ha,rfl⟩
    exact ha.cases
  · rintro (rfl|rfl)
    · exact Example.sphere_mem
    · exact Example.ring_mem

end TruthMines.Results.VacuumLens
