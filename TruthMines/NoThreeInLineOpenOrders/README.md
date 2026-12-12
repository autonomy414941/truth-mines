# Dudeney's No-Three-In-Line Problem at the Smallest Open Orders (`n = 75` and `n = 77`): Certified Brackets, Odd-Order `rct4` Subfamily Obstructions, and Pure-Kernel LRAT Concentric-LNS Barriers

Pure-kernel Lean 4 formalization (`zero sorry`, `zero native_decide`, standard axioms only) studying
Dudeney's 1917 **No-Three-In-Line Problem** — finding the maximum number $D(n)$ of lattice points in
$\{0, \dots, n - 1\}^2$ with no three collinear (OEIS `A000755`) — at its two smallest unresolved
orders **$n = 75$** and **$n = 77$** following Marijn Heule's August 2026 near-quarter-turn (`rct4`)
breakthroughs ($D(71) = 142$, $D(73) = 146$, $D(76) = 152$).

While exact symmetry barriers for full quarter-turn (`rot4`), vertical/horizontal reflection,
two-diagonal reflection, and centrosymmetry on odd grids are established separately, every known
$2n$-point solution at odd orders $n \in \{57, 59, \dots, 73\}$ uses **near-quarter-turn (`rct4`)
symmetry** ($180^\circ$ rotational invariance everywhere, $90^\circ$ rotational invariance off the
occupied diagonal, and an empty opposite diagonal) paired with concentric **Local Neighborhood
Search (LNS)** from smaller `rct4` seeds. This package certifies the sharpest known unconditional
brackets at $n = 75$ and $n = 77$ and proves structural and pure-kernel LRAT impossibility theorems
inside the `rct4` regime itself.

## Main Results & Module Overview

- `Defs.lean`: Lattice-point collinearity (`CollinearPts`), `IsNoThreeInLineSet`, `DudeneyLowerBound`,
  `DudeneyUpperBound`, the universal pigeonhole upper bound $D(n) \le 2n$ (`dudeney_upper_two_mul`),
  and `O(k^2 \log k)` radial-angle witness verification infrastructure.
- `WitnessSeventyFour.lean`, `WitnessSeventySix.lean`, `OpenOrderBrackets.lean`:
  Pure-`Nat` bottom-up tournament radial-sort kernel verification (`by rfl`) of Radcliffe's
  $148$-point $74 \times 74$ configuration and Heule's $152$-point $76 \times 76$ configuration
  (August 2026), establishing the unconditional brackets:
  - $148 \le D(75) \le 150$ (`dudeney_bracket_seventy_five`),
  - $152 \le D(77) \le 154$ (`dudeney_bracket_seventy_seven`).
- `NearQuarterTurnStructure.lean`: Canonical orbit decomposition of odd-order `rct4` configurations
  ($n = 2m + 1$): reduces general `IsRctFourSym n S` to `IsCanonicalRctFour n S` (anti-diagonal
  $r + c = n - 1$ empty, up to a single $90^\circ$ rotation `isCanonicalRctFour_of_isRctFourSym`),
  proves uniqueness of the main-diagonal pair (`mainDiag_pair_of_rctFour`) and middle-row/column
  axial cross (`axial_cross_of_rctFour`), and establishes two infinite global obstructions:
  1. **`rct4 ∩ dia1` (`rctFour_diaOne_impossible_four_mul_add_one`)**: for all $k \ge 1$
     ($n = 4k + 1 \ge 5$, in particular $n = 77$ in `rctFour_diaOne_impossible_seventy_seven`), no
     $2n$-point no-three-in-line set is both `rct4`-symmetric and main-diagonal symmetric (`dia1`),
     via $2 + 4 + 8q \equiv 6 \not\equiv 2(4k + 1) \equiv 2 \pmod 8$.
  2. **Quadrant-centrosymmetric `rct4` (`rctFour_quad_centro_impossible_odd`)**: for all $m \ge 2$
     ($n = 2m + 1 \ge 5$, including $n = 75$ and $n = 77$), no $2n$-point canonical `rct4`
     no-three-in-line set is invariant under $(i, j) \leftrightarrow (m - 1 - i, m - 1 - j)$ on the
     upper-left $m \times m$ quadrant.
- `LratEngine.lean`, `HeuleRctFourChecker.lean`, `HeuleRctFourBarrierEngine.lean`:
  Self-contained, zero-`native_decide` structural binary-trie (`NatTrie`) and balanced `ProofTree`
  LRAT (Linear Resolution Asymmetric Tautology) unsatisfiability verifier (`verifyLratTree_unsat`,
  `verifyLratThreeBatches_unsat`) together with semantic soundness for $(K + 1)$-disjoint-blocker
  orbit pruning (`not_inSet_of_checkPrunedCert`), initial CNF clause tags (`collin`, `rowAlo`,
  `diagAlo`), and point-overlap bounds (`card_inter_seedFinset_le_four_mul_retained`).
- `HeuleRctFourPrunedSeventyFive.lean`, `HeuleRctFourFrontSeventyFive.lean`,
  `HeuleRctFourLratSeventyFive.lean`, `HeuleRctFourBarrierSeventyFive.lean`:
  Pure-kernel LRAT refutation ($1{,}271$ five-blocker orbit-pruning certificates, $247$ initial
  clauses over $135$ surviving canonical orbit variables, and $130$ LRAT steps) proving that **no**
  $150$-point canonical `rct4` no-three-in-line set on $\mathrm{Fin}\,75 \times \mathrm{Fin}\,75$
  retains $\ge 33$ of the $37$ concentric $n = 73$ optimal seed orbits
  (`heule_rctFour_orbit_barrier_seventy_five`, simultaneously ruling out all
  $\sum_{j=0}^4 \binom{37}{j} = 74{,}519$ up-to-4-orbit-deletion sub-seeds), and hence every such
  configuration overlaps `heuleSeedSeventyThreeInSeventyFive` ($146$ points) in **at most $128$
  points** (`heule_rctFour_point_overlap_barrier_seventy_five`, requiring $\ge 18$ seed-point
  deletions).
- `HeuleRctFourPrunedSeventySeven.lean`, `HeuleRctFourFrontSeventySeven.lean`,
  `HeuleRctFourLratSeventySevenA.lean`, `HeuleRctFourLratSeventySevenB.lean`,
  `HeuleRctFourLratSeventySevenC.lean`, `HeuleRctFourBarrierSeventySeven.lean`:
  Three-stage batched pure-kernel LRAT refutation ($1{,}327$ five-blocker orbit-pruning
  certificates, $600$ initial clauses over $155$ surviving canonical orbit variables, and $753$
  LRAT steps) proving the analogous $33$-of-$37$ orbit barrier
  (`heule_rctFour_orbit_barrier_seventy_seven`) and $\le 128$-point overlap barrier
  (`heule_rctFour_point_overlap_barrier_seventy_seven`) on $\mathrm{Fin}\,77 \times \mathrm{Fin}\,77$.
- `Questions.lean`: `#frontier` registration of open targets (`D(75) = 150`, `D(75) ≥ 149`,
  `D(77) = 154`, `D(77) ≥ 153`) and settled theorems.

## References

- H. E. Dudeney, *Amusements in Mathematics*, Problem 317 (A Puzzle with Pawns), Thomas Nelson &
  Sons, 1917, pp. 94, 222.
- A. Flammenkamp, *Progress in the no-three-in-line problem*, J. Combin. Theory Ser. A **60**(2)
  (1992), 305–311; and *Progress in the no-three-in-line problem, II*, J. Combin. Theory Ser. A
  **81**(1) (1998), 108–113.
- R. K. Guy and P. A. Kelly, *The no-three-in-line problem*, Canad. Math. Bull. **11** (1968),
  527–531.
- M. J. H. Heule, *No-Three-In-Line Benchmark Page & Near-Quarter-Turn (`rct4`) Configurations up
  to $n = 76$* (August 2026), <https://www.cs.cmu.edu/~mheule/no-three-in-line/>.
- OEIS Foundation Inc., *Entry A000755: Maximum number of points on an $n \times n$ grid with no
  three in line*, <https://oeis.org/A000755>.
