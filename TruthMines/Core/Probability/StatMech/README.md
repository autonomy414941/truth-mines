# Bernoulli Percolation and its Phase Transition

## Scope and track alignment

This directory covers part of Target 1 (*Percolation & correlation inequalities*) of the approved
`lattice-statmech-critical` foundation track in [`FOUNDATIONS.md`](../../FOUNDATIONS.md), under the
namespace `TruthMines.Core.Probability.StatMech`: Russo's formula, the sharpness of the phase
transition for Bernoulli bond percolation, the Harris–FKG and van den Berg–Kesten inequalities, planar
duality on `ℤ²`, and the bounds `1 / (2 d) ≤ p_c(ℤ^d) ≤ 1 / 2` for `d ≥ 2`.

The percolation measure is Mathlib's `setBer(G.edgeSet, p)`, the law of a random set of edges in
which each edge of `G` is open independently with probability `p`.

## Modules

- [`BernoulliEvents.lean`](BernoulliEvents.lean): events of a Bernoulli random set depending on
  finitely many coordinates, independence over disjoint coordinate sets, traces along injective maps
  and complements of the law, probabilities as polynomials in `p`, **Russo's formula** for
  `0 < p < 1` (`russo_formula`), and monotonicity in `p` of the probability of an increasing event.
  Locality is Mathlib's `DependsOn`, applied to the
  event as a predicate on coordinates (`coordEvent`); `dependsOnCoords_iff_dependsOn` identifies it
  with `DependsOnCoords` of
  [`Combinatorics/LovaszLocalLemma.lean`](../../Combinatorics/LovaszLocalLemma.lean).
- [`CorrelationInequalities.lean`](CorrelationInequalities.lean): the **Harris–FKG inequality**
  (`harris_fkg`), the disjoint occurrence `A □ B` (`disjointOccurrence`), the **van den Berg–Kesten
  inequality** (`bk_inequality`), and the approximation of increasing events by increasing local
  events.
- [`Percolation/Basic.lean`](Percolation/Basic.lean): open paths (`ConnectedIn`, `Escapes`), open
  clusters, the percolation probability `theta`, the critical probability
  `criticalProbability = sup {p | θ(p) = 0}`, and the finite edge sets exploring these events.
- [`Percolation/Subcritical.lean`](Percolation/Subcritical.lean): the Duminil-Copin–Tassion
  functional `phi`, and exponential decay when `φ_p(S) < 1` for some finite `S ∋ o`.
- [`Percolation/Supercritical.lean`](Percolation/Supercritical.lean): the differential inequality
  `f' ≥ (1 - f) / (p (1 - p))` and its integration.
- [`Percolation/Sharpness.lean`](Percolation/Sharpness.lean): the theorem on connected, locally
  finite, vertex-transitive graphs.
- [`Percolation/BasePoint.lean`](Percolation/BasePoint.lean): on a connected, locally finite graph,
  the critical probability does not depend on the vertex.
- [`Percolation/Lattice.lean`](Percolation/Lattice.lean): the nearest-neighbour graph on `ℤ^d` and
  the theorem in its classical form.
- [`Percolation/PlanarDuality.lean`](Percolation/PlanarDuality.lean): the dual configuration on
  `ℤ²`, its law, the duality of rectangle crossings, and the crossing probability `1 / 2` of
  `[0, n + 1] × [0, n]` at `p = 1 / 2`.
- [`Percolation/PhaseTransition.lean`](Percolation/PhaseTransition.lean): monotonicity of `p_c`
  under graph embeddings, and the nontrivial phase transition on `ℤ^d` for `d ≥ 2`.

## Sharpness

For a connected, locally finite, vertex-transitive graph `G` and a vertex `o`:

1. if `p < p_c`, there is `c > 0` such that for all `n ≥ 1` the open cluster of `o` reaches
   distance `n` with probability at most `exp (-c n)` (`exp_decay_of_lt_criticalProbability`);
2. if `p > p_c`, then `θ(p) ≥ (p - p_c) / (p (1 - p_c))` (`le_theta_of_criticalProbability_lt`);
3. `p_c = sup {p | φ_p(S) < 1 for some finite S ∋ o}` (`criticalProbability_eq_sSup_phi`);
4. `p_c ≥ 1 / deg(o)`, so the subcritical phase is not empty if `deg(o) > 0`
   (`inv_degree_le_criticalProbability`).

`integerLattice_sharpness` states items 1 and 2 for `ℤ^d`, with the distance measured by the
largest coordinate. Item 2 is vacuous when `p_c = 1`, as for `d = 1`.

## Correlation inequalities

Let `P = setBer(u, p)` be the law of a random subset of `u` in any index type.

1. `P(A) P(B) ≤ P(A ∩ B)` for all measurable increasing events `A` and `B` (`harris_fkg`). The
   events may depend on infinitely many coordinates.
2. `P(A □ B) ≤ P(A) P(B)` for all increasing events `A` and `B`, if the index type is countable
   (`bk_inequality`). Here `A □ B` is the event that there are disjoint finite sets `K` and `L` of
   coordinates such that the values of the configuration on `K` force `A` and those on `L` force
   `B`.
3. On a connected, locally finite graph, `p ^ dist(x, y) θ_x(p) ≤ θ_y(p)` (`pow_dist_mul_theta_le`),
   so `p_c` does not depend on the vertex (`criticalProbability_eq_of_connected`).

## The phase transition on `ℤ^d`

1. The rectangle `[0, n + 1] × [0, n]` of `ℤ²` is crossed by an open path from left to right with
   probability exactly `1 / 2` at `p = 1 / 2` (`measureReal_crossing_half`).
2. `1 / (2 d) ≤ p_c(ℤ^d) ≤ 1 / 2` for every `d ≥ 2` (`latticeCriticalProbability_mem_Icc`).
3. `θ(p) ≥ (2 p - 1) / p` for every `d ≥ 2` and `p > 1 / 2` (`le_theta_of_half_lt`).

For `d = 2`, item 2 contains the upper bound in the Harris–Kesten theorem `p_c(ℤ²) = 1 / 2`. The
lower bound (Harris) is not proved here.

## Related formalizations

The Lean 4 repository [`zijie123123/Sharpness`](https://github.com/zijie123123/Sharpness)
(Apache-2.0) proves sharpness on `ℤ^d` for `d ≥ 2` in a finite-volume model. According to its README,
[`nitromannitol/Lattice-Probability`](https://github.com/nitromannitol/Lattice-Probability)
(Apache-2.0) covers sharpness, Russo's formula, the Harris–FKG and BK inequalities and Kesten's
theorem. [`tomhutchcroft/perclib`](https://github.com/tomhutchcroft/perclib) (Apache-2.0) contains the
BK inequality on countable index sets and results on `p_c(ℤ²)`. No code is taken from them.

## References

- H. Duminil-Copin, V. Tassion, *A new proof of the sharpness of the phase transition for Bernoulli
  percolation and the Ising model*, Comm. Math. Phys. 343 (2016) 725–745
  ([arXiv:1502.03050](https://arxiv.org/abs/1502.03050)).
- H. Duminil-Copin, V. Tassion, *A new proof of the sharpness of the phase transition for Bernoulli
  percolation on ℤ^d*, Enseign. Math. 62 (2016) 199–206
  ([arXiv:1502.03051](https://arxiv.org/abs/1502.03051)), Theorem 1.1.
- H. Duminil-Copin, *Sixty years of percolation*, Proc. ICM 2018
  ([arXiv:1712.04651](https://arxiv.org/abs/1712.04651)), Section 4.1.
- H. Kesten, *The critical probability of bond percolation on the square lattice equals 1/2*, Comm.
  Math. Phys. 74 (1980) 41–59.
- S. R. Broadbent, J. M. Hammersley, *Percolation processes. I. Crystals and mazes*, Proc. Cambridge
  Philos. Soc. 53 (1957) 629–641.
- M. V. Menshikov, *Coincidence of critical points in percolation problems*, Dokl. Akad. Nauk SSSR
  288 (1986) 1308–1311.
- M. Aizenman, D. J. Barsky, *Sharpness of the phase transition in percolation models*, Comm. Math.
  Phys. 108 (1987) 489–526.
- T. E. Harris, *A lower bound for the critical probability in a certain percolation process*, Proc.
  Cambridge Philos. Soc. 56 (1960) 13–20.
- C. M. Fortuin, P. W. Kasteleyn, J. Ginibre, *Correlation inequalities on some partially ordered
  sets*, Comm. Math. Phys. 22 (1971) 89–103.
- J. van den Berg, H. Kesten, *Inequalities with applications to percolation and reliability*, J.
  Appl. Probab. 22 (1985) 556–569.
- L. Russo, *On the critical percolation probabilities*, Z. Wahrsch. Verw. Gebiete 56 (1981)
  229–237.
