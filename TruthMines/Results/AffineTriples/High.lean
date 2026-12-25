/-
Adapted from Green24/SharpHigh.lean by 102 GPT-6.3 Astra agents.
https://doi.org/10.5281/zenodo.25136342
Apache-2.0. See LICENSE-Apache-2.0 and NOTICE.
Modified for the quantitative integer argument and the Truth Mines module system.
-/
module

public import TruthMines.Results.AffineTriples.Defs
public import TruthMines.Results.AffineTriples.HighArc
public import TruthMines.Results.AffineTriples.HighSingle
public import TruthMines.Results.AffineTriples.HighPair
public import TruthMines.Results.AffineTriples.HighReduce

/-!
# The high-price alternative

The boundary estimate is used only at positive mass. In the remaining
region simultaneous variation reduces the comparison to one nonzero
coordinate, and the scalar arc test reduces that case to its endpoints
and a common-price inequality at the vertex.
-/

@[expose] public section

namespace TruthMines.Results.AffineTriples

/-- Given the kernel properties and the boundary estimate, either the mixed
block satisfies its bound or the sum satisfies the combined bound. -/
theorem high (f : PhiFacts) (g : Gate) : High :=
  @Hi.highOfSteps f g (@Hi.single f (@Hi.arc)) (@Hi.pairStep)

end TruthMines.Results.AffineTriples
