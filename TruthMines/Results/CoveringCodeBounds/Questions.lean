module

public import TruthMines.Results.CoveringCodeBounds.Statement

/-!
# Open Frontier Questions for Composite `q`-ary Covering Codes `K_q(n, R)`

Settled covering-code upper bounds and the refuted binary-rank-five split-radix ansatz live in
`Statement.lean` and `Solution.lean`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.CoveringCodeBounds

/-- **Open Frontier Threshold (`K_6(7, 2) < 1,296`)**:
whether `K_6(7, 2)` (currently bounded by `534 ≤ K_6(7, 2) ≤ 1,296`, with binary-rank-five
split-radix kernels ruled out above) admits a `6`-ary radius-`2` covering code of size `≤ 1,295`. -/
def CoveringBound6_7_2Below1296 : Prop :=
  HasCoveringBound 6 7 2 1295

/-- **Open Frontier Threshold (`K_{12}(6, 2) ≤ 3,456`)**:
whether `K_{12}(6, 2)` (currently bounded by `1,764 ≤ K_{12}(6, 2) ≤ 3,884`) admits a `12`-ary
radius-`2` covering code of size `≤ 3,456`. -/
def CoveringBound12_6_2_3456 : Prop :=
  HasCoveringBound 12 6 2 3456

end TruthMines.Results.CoveringCodeBounds
