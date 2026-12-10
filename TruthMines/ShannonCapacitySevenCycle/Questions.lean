import TruthMines.Frontier
import TruthMines.ShannonCapacitySevenCycle.MainTheorem

/-!
# Named Questions and Frontier for the Shannon Capacity of the Seven-Cycle (`Θ(C₇)`)

Claude Shannon (1956) introduced the zero-error capacity `Θ(G) = sup_{n ≥ 1} α(G^{\boxtimes n})^{1/n}`
of a confusability graph `G`. While Lovász (1979) determined `Θ(C₅) = √5`, the Shannon capacity of
the seven-cycle `C₇`—the smallest odd cycle and smallest graph whose Shannon capacity remains
unknown—lies between explicit strong-power code constructions and Lovász's theta upper bound
`ϑ(C₇) = 7 cos(π / 7) / (1 + cos(π / 7)) ≈ 3.317667`.

Recent `500`- and `700`-coordinate recursive code constructions over `(letter, product, mixed)`
grammars gave lower bounds `Θ(C₇) > 3.25883262` (Tandon 2026, `arXiv:2608.30273`),
`3.258840745092082977342885526311` (LaVerdi 2026), `3.258840746644975107662540776574`
(Sparks 2026), and `3.258840749111019675776102925275` (Ahmed 2026, `doi:10.5281/zenodo.24837393`),
extended in `experiments/seven-cycle-rectangle-repacking` to `3.258840763059353409471577589461`
by rectangle repacking and to `3.258840783182449645800016987965` via associative width-`55` and
width-`80` cross-decomposition unification and shattered `12`-block fiber optimization.

This module registers for `#frontier`:

* Our pure-kernel `700`-coordinate cross-decomposition Shannon capacity lower bound
  `Θ(C₇) > 3258840783182449645800016987965 / 10^30`.
* The explicit `360`-digit independent set cardinality certificate in `C₇^{\boxtimes 700}`.
* Open frontier questions on whether `Θ(C₇) > 3.26` and whether `Θ(C₇)` lies strictly below
  Lovász's theta bound `ϑ(C₇)`.
-/

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

/-! ## Settled questions -/

/-- **Cross-Decomposition Lower Bound for the Shannon Capacity of the Seven-Cycle**:
The Shannon capacity `Θ(C₇)` of the seven-cycle strictly exceeds
`3258840783182449645800016987965 / 10^30 = 3.258840783182449645800016987965`. -/
@[open_question, search_keys "Shannon capacity of C7" "seven-cycle strong product independent set" "3.258840783182449645800016987965" "cross-decomposition grammar" "24837393"]
def ShannonCapacitySevenCycleCrossDecompositionLowerBound : Prop :=
  (3258840783182449645800016987965 : ℝ) / (10 : ℝ) ^ 30 <
    shannonCapacity (SimpleGraph.cycleGraph 7)

/-- Proof of `ShannonCapacitySevenCycleCrossDecompositionLowerBound` via pure-kernel evaluation of
the demand-pruned cross-decomposition DAG. -/
theorem shannonCapacitySevenCycleCrossDecompositionLowerBound_proved :
    ShannonCapacitySevenCycleCrossDecompositionLowerBound :=
  shannonCapacity_sevenCycle_gt_crossDecomposition

/-- **Explicit `360`-Digit Independent Set in `C₇^{\boxtimes 700}`**:
The `700`-th strong power `C₇^{\boxtimes 700}` contains an explicit finite independent set of
exact `360`-digit cardinality `crossDecompositionCodeCardinality`. -/
@[open_question, search_keys "Shannon capacity seven-cycle" "C7 strong power 700" "independent set cardinality" "associative re-parenthesization" "Horner-Kronecker polynomial certificate"]
def SevenCycleSevenHundredPowerExplicitCodeBound : Prop :=
  ∃ S : Finset (Fin 700 → Fin 7),
    (strongPower (SimpleGraph.cycleGraph 7) 700).IsIndepSet
      (S : Set (Fin 700 → Fin 7)) ∧
    S.card = crossDecompositionCodeCardinality

/-- Proof of `SevenCycleSevenHundredPowerExplicitCodeBound` from `exists_sevenCycle_sevenHundred_indepSet`. -/
theorem sevenCycleSevenHundredPowerExplicitCodeBound_proved :
    SevenCycleSevenHundredPowerExplicitCodeBound :=
  exists_sevenCycle_sevenHundred_indepSet

/-! ## Open next questions in the vein -/

/-- **Does the Shannon Capacity of the Seven-Cycle Exceed `3.26`?**:
Is `Θ(C₇) > 326 / 100 = 3.26`? -/
@[open_question, search_keys "Shannon capacity of C7" "3.26" "seven-cycle zero-error capacity" "odd cycle Shannon capacity"]
def ShannonCapacitySevenCycleExceedsThreePointTwoSix : Prop :=
  (326 : ℝ) / (100 : ℝ) < shannonCapacity (SimpleGraph.cycleGraph 7)

/-- **Strict Gap Below Lovász's Theta Function for the Seven-Cycle**:
Is `Θ(C₇)` strictly smaller than Lovász's upper bound
`ϑ(C₇) = 7 cos(π / 7) / (1 + cos(π / 7)) ≈ 3.317667`? -/
@[open_question, search_keys "Shannon capacity of C7" "Lovasz theta function C7" "strict inequality Theta(C7) < vartheta(C7)" "Haemers rank bound odd cycle"]
def ShannonCapacitySevenCycleStrictlyBelowLovaszTheta : Prop :=
  shannonCapacity (SimpleGraph.cycleGraph 7) <
    7 * Real.cos (Real.pi / 7) / (1 + Real.cos (Real.pi / 7))

end TruthMines.ShannonCapacitySevenCycle
