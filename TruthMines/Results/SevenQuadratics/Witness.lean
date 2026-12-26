module

public import TruthMines.Results.SevenQuadratics.Statement

/-! An integral point of the open set. -/

@[expose] public section

namespace TruthMines.Results.SevenQuadratics

private def sample : Form where
  m := ![![1,0,2,-1,2], ![0,1,1,2,0], ![0,0,-2,2,-2], ![0,0,0,-2,1], ![0,0,0,0,-2]]
  a := ![1,1,1,1,0]
  b := ![1,2,-1,0,1]
  lin := 0
  yy := 0
  yz := 0
  zz := 0
  y := 0
  z := 0

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem generic_nonempty : ∃ Q : Form, Q.Generic := by
  refine ⟨sample, ?_⟩
  constructor
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold Form.separates
    decide +kernel

end TruthMines.Results.SevenQuadratics
