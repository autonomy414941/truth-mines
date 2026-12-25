# Håstad's switching lemma and `PARITY ∉ AC⁰`

Lean namespace `TruthMines.Core.Complexity.SwitchingLemma` (Track 7, `circuit-and-proof-complexity`,
item 3 of [../../FOUNDATIONS.md](../../FOUNDATIONS.md)).

This package builds directly on the merged unbounded-fan-in circuit model
[`TruthMines.Core.Complexity.ACC.Circuit`](../ACC/Circuit.lean) (its `MOD`-free fragment: `NOT` and
unbounded-fan-in `AND`/`OR` gates, defined via `isAC0Circuit`) and
[`TruthMines.Core.Complexity.ACC.NormalForm`](../ACC/NormalForm.lean) (`ACC.dnf`, used to establish
depth-two non-vacuity).

## Modules

- [`Restriction.lean`](Restriction.lean): partial Boolean assignments `Restriction n := Fin n → Option Bool`,
  free-variable sets and counts (`freeVars`, `freeCount`, `support`), refinement (`restricts`),
  the family `restrictSet n s` ($R(n, s)$) and relative family `restrictsSet ρ₀ ℓ`, exact
  cardinality formulas (`card_restrictsSet`, `card_restrictSet`), and the binomial-ratio inequality
  `card_restrictsSet_sub_mul_le`.
- [`Formula.lean`](Formula.lean): terms, clauses, `DNF n`, `CNF n`, width bound `HasWidth`, De
  Morgan duality (`dualDNF`, `evalCNF_eq_not_evalDNF_dualDNF`), Boolean decision trees (`DT n`) with
  exact conversion to width-`d` DNFs (`DT.toDNF`, `DT.evalDNF_toDNF`, `DT.hasWidth_toDNF`) and
  width-`d` CNFs (`DT.toCNF`, `DT.evalCNF_toCNF`, `DT.hasWidth_toCNF`), and `parity` (matching
  `decide (Odd (ACC.weight x))` from [`ACC/Majority.lean`](../ACC/Majority.lean)) with lower bounds
  against shallow DNFs, CNFs, and decision trees (`not_dnf_parity_xor`, `not_dnf_parity`,
  `not_cnf_parity`, `not_dt_parity`).
- [`Switching.lean`](Switching.lean): canonical decision trees (`canonicalDT`, `canonicalDT_eval`),
  inductive overapproximation (`BadEncode`) of the Razborov–Beame encoding with direct fiber bound
  (no explicit code
  alphabet), counting switching lemmas (`hastad_switching_counting`,
  `hastad_switching_counting_cnf`), natural-number bound (`hastad_switching_nat_bound`), and
  real probability bounds (`hastad_switching_lemma_relative`, `hastad_switching_lemma`,
  `hastad_switching_lemma_cnf`).
- [`CircuitLowerBound.lean`](CircuitLowerBound.lean): `MOD`-free predicate `isAC0Circuit` on
  `ACC.Circuit`, inductive depth collapse (`depth_collapse`), depth-`≤ 1` impossibility
  (`not_parity_of_depth_le_one`), sharp counting lower bounds (`parity_andOrCount_lower_bound`,
  `parity_size_lower_bound`), quantitative exponential lower bounds
  (`parity_exponential_andOrCount`, `parity_exponential_size`), asymptotic separation
  (`parity_not_in_AC0`), and unconditional depth-two existence plus lower bound
  (`parity_depth_two_ac0_circuits`).

## Literature references and theorem mapping

Standard references:

- J. Håstad, *Almost optimal lower bounds for small depth circuits*, STOC 1986; Ph.D. Thesis,
  MIT Press, 1987.
- A. A. Razborov, *Bounded arithmetic and lower bounds in Boolean complexity*, in *Feasible
  Mathematics II*, Birkhäuser, 1995.
- P. Beame, *A Switching Lemma Primer*, University of Washington CSE Technical Report 95-07-01,
  1994.
- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press,
  2009, Ch. 14, §14.1 (Theorem 14.1, Lemma 14.2).
- S. Jukna, *Boolean Function Complexity: Advances and Frontiers*, Springer, 2012, Ch. 11 (§11.3).

| Classical result | Lean declaration |
| --- | --- |
| $\|R(n, s)\| = \binom{n}{s} 2^{n-s}$ | `card_restrictSet` (and relative `card_restrictsSet`) |
| Depth-`d` DT $\Rightarrow$ width-`d` DNF / CNF | `DT.evalDNF_toDNF`, `DT.hasWidth_toDNF`, `DT.evalCNF_toCNF`, `DT.hasWidth_toCNF` |
| Restricted `PARITY` requires width / DT depth $\ge$ free variables | `not_dnf_parity`, `not_cnf_parity`, `not_dt_parity` |
| Canonical decision tree computes $F\|_\rho$ | `canonicalDT_eval` |
| Håstad's switching lemma (counting, `k`-DNF / `k`-CNF) | `hastad_switching_counting`, `hastad_switching_counting_cnf` |
| Håstad's switching lemma: $\Pr_{\rho \in R(n,s)}[\mathrm{depth}(\mathrm{canonicalDT}(F, \rho)) \ge t] \le (10ks/n)^t$ | `hastad_switching_lemma`, `hastad_switching_lemma_cnf` (and relative `hastad_switching_lemma_relative`) |
| Inductive `AC⁰` depth collapse to decision trees | `depth_collapse` |
| Depth-`≤ d` `AC⁰` circuit for `PARITY_n` has $\ge 2^t$ `AND`/`OR` gates for $n \ge 17(16t+1)^{d-2}(t+1)$ | `parity_andOrCount_lower_bound`, `parity_size_lower_bound` |
| Depth-`≤ d` `AC⁰` circuit for `PARITY_n` has size $\ge 2^{n^{1/(d-1)}/34}$ for $n \ge 68^{d-1}$ | `parity_exponential_andOrCount`, `parity_exponential_size` |
| `PARITY ∉ AC⁰` (asymptotic constant-depth polynomial-size separation) | `parity_not_in_AC0` |
| Depth-`≤ 2` `AC⁰` circuits computing `PARITY_n` exist for all `m, n` and obey the lower bound for `t ≥ 1, n ≥ 17(t+1)` | `parity_depth_two_ac0_circuits` |

## Scope

All theorems are unconditional, pure Lean kernel proofs with standard axioms only (`propext`,
`Classical.choice`, `Quot.sound`) and no `sorry`. This package covers the classical `AND`/`OR`/`NOT`
switching lemma with constant `10` in the probability bound (via the `(4k)^t` fiber bound in the
Razborov–Beame encoding proof) and the `2 ^ Ω(n ^ (1 / (d - 1)))` parity lower bound. It does not
address optimal constants, multi-switching lemmas, or `AC⁰[m]` lower bounds with modular gates (for
prime moduli, see [`../ACC/Majority.lean`](../ACC/Majority.lean)).

## Related work

- Within this repository (outside `Core`), [`TruthMines/Results/BooleanOracle/Switching.lean`](../../../Results/BooleanOracle/Switching.lean)
  proves a different switching bound (`TruthMines.Results.BooleanOracle.Switch.switching`) based on random
  color buckets and certificate complexity rather than `R(n, s)` and decision-tree depth. `Core`
  cannot import `TruthMines.Results.BooleanOracle`.
- External Lean formalization preprint: S. Wesonga, *Formalizing PARITY Circuit Lower Bounds in
  Lean*, [arXiv:2609.24188](https://doi.org/10.48550/arxiv.2609.24188) (2026).
