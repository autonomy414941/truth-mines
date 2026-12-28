module

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import TruthMines.Core.Combinatorics.StrongProductCapacity

/-!
# Statements for the Seven-Cycle Shannon Capacity Cross-Decomposition Lower Bound

Defines `crossDecompositionCodeCardinality` extracted verbatim from `MainTheorem.lean` and
declares the two settled `Claim.*` propositions proved in
`TruthMines.Results.ShannonCapacitySevenCycle.Solution`. Open questions are preserved verbatim
in `TruthMines.Results.ShannonCapacitySevenCycle.Questions`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

/-- Exact `360`-digit cardinality `M` of the `700`-coordinate independent set denoted by state `0`
of root shape `SevenHundredRoot` (global shape `59`). -/
def crossDecompositionCodeCardinality : ℕ :=
  139379818538240381535002424963242983350576303384884272971372349870934618864508630414151293637345798599539497235102840149391287930566265575798313190365638092494542125593624567803890684074764933533302315082620223324001765115242754969561764346098898725765744187184726237629593253720350014723693565848371215527409431619231151118898765460495191670242062470811606081

end TruthMines.ShannonCapacitySevenCycle

namespace TruthMines.Results.ShannonCapacitySevenCycle

open TruthMines.Core.Combinatorics
open TruthMines.ShannonCapacitySevenCycle

/-- Explicit `700`-coordinate independent set in `C₇^{oxtimes 700}` of exact `360`-digit
cardinality `crossDecompositionCodeCardinality`, denoted by state `0` of `SevenHundredRoot`. -/
def Claim.exists_sevenCycle_sevenHundred_indepSet : Prop :=
  ∃ S : Finset (Fin 700 → Fin 7),
    (strongPower (SimpleGraph.cycleGraph 7) 700).IsIndepSet
      (S : Set (Fin 700 → Fin 7)) ∧
    S.card = crossDecompositionCodeCardinality

/-- **Main Theorem**: The Shannon capacity of the seven-cycle `C₇` strictly exceeds
`3.258840783182449645800016987965 = 3258840783182449645800016987965 / 10^30`. -/
def Claim.shannonCapacity_sevenCycle_gt_crossDecomposition : Prop :=
  (3258840783182449645800016987965 : ℝ) / (10 : ℝ) ^ 30 <
    shannonCapacity (SimpleGraph.cycleGraph 7)

end TruthMines.Results.ShannonCapacitySevenCycle
