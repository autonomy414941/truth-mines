# Acyclicity of Strictly Beneficial Structural Transitions under Simple Majority

This directory unconditionally proves Conjecture `conj:strict-majority-acyclic` of Pavel Chebotarev and Anastasia Ivanova, *Cooperation, Competition, and Social Dynamics in Voting on Stochastic Reforms* (`arXiv:2612.00058`), for every population size `popSize : ℕ`. Every proof uses standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`, no custom axioms, and no `native_decide`.

## Source problem and mathematical model

In the Voting in a Stochastic Environment (ViSE) model with a neutral Gaussian gain generator (`μ = 0`, `σ > 0`) and simple majority threshold `thresh = popSize / 2`, an `I|G1|G2` society of size `popSize` is specified by the sizes `(leftSize, rightSize)` of two utilitarian groups (`leftSize + rightSize ≤ popSize`), with `popSize - leftSize - rightSize` individualists. By Theorems `th:GenRes` and `th:GaussRes` (Equations `e:egoN`, `e:vsN`, `e:dgr1N` of `arXiv:2612.00058v1`), each ECG formula applies only when the corresponding agent category is non-empty; scaling all expected capital gains (ECGs) by the strictly positive constant `√(2π) / σ` yields exact rational expressions for individualist ECGs (`indEcgRat`) and group-member numerators (`groupNumerRat`), divided by `2 * √grp` for a group of size `grp`. In Lean, these helpers (`indEcgRat`, `groupNumerRat`, `indEcg`, `leftGroupEcg`, `rightGroupEcg`) are totalized to return values on all `ℕ` arguments, while every constructor of `StrictTransition` enforces non-emptiness of both the departure category (before the move) and the arrival category (after the move).

When both groups are open, a single agent may join either group from individualism, leave either group to become an individualist, or transfer between the two groups whenever the move strictly increases the moving agent's ECG (`StrictTransition`). Conjecture `conj:strict-majority-acyclic` asks whether the resulting directed graph is acyclic for every population size `popSize`.

## Proof architecture

The proof is completely elementary (no Stirling approximation, no `π`, no asymptotics) and proceeds via a two-zone monotone central-binomial partition of `(smallSize, largeSize) := (min leftSize rightSize, max leftSize rightSize)`:

1. **Elementary Binomial and Mill's-Ratio Bounds (`BinomialBounds.lean`)**:
   - Proves symmetry, Pascal recurrence, unimodality, exact central-binomial recurrences, rational Wallis bounds `1 / (2m + 3) ≤ centralBinom m ^ 2 ≤ 2 / (3m + 2)`, central-binomial ratio bounds `(centralBinom lo / centralBinom hi)^2 ≤ (hi + 1) / lo` for all `1 ≤ lo ≤ hi`, and strong Mill's-ratio (hazard-rate) monotonicity:
     `(∑ j ∈ Icc cut trials, binomProb trials j) * (2 * centralBinom trials) ≤ binomProb trials cut` for all `trials < 2 * cut`.
2. **Two-Zone Structural Barriers (`Barriers.lean`)**:
   - Defines `inLowerZone popSize small := small = 0 ∨ small * centralBinom (popSize - 2 * small + 1) ^ 2 < 1` and proves it is downward-closed in `small ≤ popSize / 2`.
   - **Transfer Polarity (`no_polar_reversal_transfer`)**: no strictly beneficial intergroup transfer originates in the strictly larger group (`small < large`), unifying even and odd populations via `effTrials`.
   - **Upper-Zone Entry Barrier (`upperZone_entry_barrier_rat`, `upperZone_entry_barrier`)**: proves the square-root-free inequality `groupNumerRat popSize grp large * centralBinom (popSize - 2 * grp + 1) ≤ 2 * indEcgRat popSize (grp - 1) large`, ruling out `I → smaller` moves into or inside the upper zone.
   - **Lower-Zone Large-Exit Barrier (`lowerZone_largeExit_barrier`)**: combines unimodality, strong Mill's-ratio tail bounds, and Wallis bounds to rule out `large → I` exits in the lower zone.
3. **Unconditional Acyclicity (`Acyclicity.lean`)**:
   - Classifies every `StrictTransition` into five ordered-pair patterns on `(smallSize, largeSize)` (`strictTransition_classified`).
   - Shows `inLowerZone` is preserved by every transition, `largeSize` is non-decreasing inside the lower zone, and `smallSize` is non-increasing inside the upper zone.
   - Restricting any putative cycle to its zone forces one coordinate to be constant, reducing the cycle to an oriented path graph on `ℕ`, which is eliminated by `orientedPath_acyclic`.

## File inventory

- `Statement.lean`: `binomProb`, `centralBinom`, `upperTail`, `SocietyState`, `halfWeight`, `indEcgRat`, `groupNumerRat`, real-valued ECGs (`indEcg`, `leftGroupEcg`, `rightGroupEcg`), `StrictTransition`, `HasDirectedCycle`, and the public claims `Claim.chebotarevIvanovaStrictMajorityAcyclicityConjecture_proved` and `Claim.not_hasDirectedCycle`.
- `Model.lean`: exact real-to-squared-rational ECG equivalences and transition-sign helper lemmas.
- `BinomialBounds.lean`: pure rational binomial identities, unimodality, Wallis bounds, central-binomial ratio bounds, log-concavity, and strong Mill's-ratio inequality.
- `Barriers.lean`: `inLowerZone`, `inLowerZone_downward`, `no_polar_reversal_transfer`, `upperZone_entry_barrier_rat`, `upperZone_entry_barrier`, and `lowerZone_largeExit_barrier`.
- `Acyclicity.lean`: `orientedPath_acyclic`, `strictTransition_classified`, zone invariance and monotonicity lemmas, `strictTransition_acyclic`, and `not_hasDirectedCycle_aux`.
- `Solution.lean`: kernel-checked public proofs of `chebotarevIvanovaStrictMajorityAcyclicityConjecture_proved` and `not_hasDirectedCycle`.

## Verification

```bash
lake build TruthMines.Results.StochasticVotingAcyclicity.Solution
python3 -E -B tools/verify_lean.py --compiled --require-compiled TruthMines/Results/StochasticVotingAcyclicity/*.lean
```
