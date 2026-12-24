module

public import TruthMines.Core.Complexity.CookLevin.CNF
public import TruthMines.Core.Complexity.CookLevin.Classes
public import TruthMines.Core.Complexity.CookLevin.TM2Kit
public import TruthMines.Core.Complexity.CookLevin.TM2Closure
public import TruthMines.Core.Complexity.CookLevin.SatVerifier
public import TruthMines.Core.Complexity.CookLevin.SatTo3Sat
public import TruthMines.Core.Complexity.CookLevin.Tableau
public import TruthMines.Core.Complexity.CookLevin.CookLevinTM

/-!
# The Cook–Levin Theorem

Umbrella module exporting the unconditional Cook–Levin theorem for Boolean CNF satisfiability
(`SAT`) and exact 3-CNF satisfiability (`ThreeSAT`) with respect to uniform polynomial-time
classes (`InP`, `InNP`, `PolyTimeReducible`, `NPHard`, `NPComplete`) built directly on Mathlib's
`Turing.TM2ComputableInPolyTime` and `TruthMines.Core.Complexity.FiniteStackTM2`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.CookLevin

/-- `SAT` is `NP`-complete under uniform polynomial-time `FinTM2` many-one reductions. -/
theorem sat_npComplete : NPComplete SAT :=
  ⟨sat_mem_NP, sat_npHard⟩

/-- `ThreeSAT` (exact 3-CNF satisfiability) is `NP`-hard under uniform polynomial-time `FinTM2`
many-one reductions. -/
theorem threeSat_npHard : NPHard ThreeSAT :=
  sat_npHard.of_reducible sat_reducible_threeSat

/-- `ThreeSAT` (exact 3-CNF satisfiability) is `NP`-complete under uniform polynomial-time
`FinTM2` many-one reductions. -/
theorem threeSat_npComplete : NPComplete ThreeSAT :=
  sat_npComplete.of_reducible sat_reducible_threeSat threeSat_mem_NP

end TruthMines.Core.Complexity.CookLevin
