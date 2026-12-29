module

public import TruthMines.Results.LatticeSpectralCondition.Padding
public import TruthMines.Results.LatticeSpectralCondition.Statement.Defs

/-!
# Lattice reflection positivity for local observables
-/

@[expose] public section

noncomputable section

namespace TruthMines.LatticeSpectralCondition.Frame

theorem zero (D : Frame) : D.along 0 0 = 0 := by
  simpa using (D.add 0 0 0 0).symm

end TruthMines.LatticeSpectralCondition.Frame
