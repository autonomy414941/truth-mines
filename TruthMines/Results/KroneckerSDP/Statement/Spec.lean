module

public import TruthMines.Results.KroneckerSDP.Statement.Core

/-!
# Packing-Specification Validity Predicate for `KroneckerSDP`

Defines `ValidSpec`, the pure-`Nat` soundness side-conditions on a `PackingSpec`.
-/

@[expose] public section

namespace TruthMines.Results.KroneckerSDP

/-- Soundness side-conditions on a `PackingSpec`. -/
structure ValidSpec (spec : PackingSpec) : Prop where
  dim_pos : 1 ≤ spec.dim
  bias_lt : spec.bias < spec.cBase
  radix_gt : spec.dim * spec.cBase * spec.cBase < spec.rBase
  shift_eq : spec.shiftDiv = spec.rBase ^ (spec.dim - 1)

end TruthMines.Results.KroneckerSDP
