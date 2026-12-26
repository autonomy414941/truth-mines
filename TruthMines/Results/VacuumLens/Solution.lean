module

public import TruthMines.Results.VacuumLens.Statement
import TruthMines.Results.VacuumLens.Rigidity
import TruthMines.Results.VacuumLens.RingCorner
import TruthMines.Results.VacuumLens.ExtremeSphere
import TruthMines.Results.VacuumLens.ExtremeRingCorner

namespace TruthMines.Results.VacuumLens

public theorem rodDiagrams : Claim.rodDiagrams := by
  intro d
  apply Set.ext
  intro s
  change (∃ e : Rods, e.Admissible ∧ (e.h = 0 ↔ d = true) ∧ e.diagram = s) ↔
    s = ([(0,1)], [(1,0)], 1) ∨ s = ([(0,1),(1,0)], [(1,0)], 0)
  constructor
  · rintro ⟨e,ha,_,rfl⟩
    exact ha.cases
  · cases d
    · rintro (rfl|rfl)
      · simpa using Example.sphere_mem
      · simpa using Example.ring_mem
    · rintro (rfl|rfl)
      · simpa using Example.Extreme.sphere_mem
      · simpa using Example.Extreme.ring_mem

end TruthMines.Results.VacuumLens
