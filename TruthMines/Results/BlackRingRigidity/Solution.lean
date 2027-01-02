module

public import TruthMines.Results.BlackRingRigidity.Statement
import TruthMines.Results.BlackRingRigidity.RingPeriodicSeed
import TruthMines.Results.BlackRingRigidity.ReferenceWitness

namespace TruthMines.Results.BlackRingRigidity

/-- Every sufficiently close smooth stationary vacuum exterior near a centrifugally
balanced rotating five-dimensional Emparan–Reall `S¹ × S²` black ring (`0 < ν < 1`)
with the prescribed null boundary carries an effective circle of isometries
commuting with time translations across the entire exterior. -/
public theorem smoothRigidity : Claim.smoothRigidity :=
  RingPeriodicSeed.black_ring_smooth_rigidity

end TruthMines.Results.BlackRingRigidity
