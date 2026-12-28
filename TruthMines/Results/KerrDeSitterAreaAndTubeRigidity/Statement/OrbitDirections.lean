module

public import TruthMines.Core.Geometry.Lorentzian.Ernst.ProlateRegularity
public import TruthMines.Core.Geometry.Lorentzian.Ernst.CircularRicci

/-! # Coordinate directions on the oriented orbit plane -/
@[expose] public noncomputable section
open TruthMines.Core.Geometry.Lorentzian.Ernst TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity

abbrev dxConformal (f : OrbitPlane → ℝ) := directional (directions 0) f
abbrev dyConformal (f : OrbitPlane → ℝ) := directional (directions 1) f

end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
