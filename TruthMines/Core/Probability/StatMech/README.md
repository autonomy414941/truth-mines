# Bernoulli Percolation and Sharpness of the Phase Transition

## Scope and track alignment

This directory covers part of Target 1 (*Percolation & correlation inequalities*) of the approved
`lattice-statmech-critical` foundation track in [`FOUNDATIONS.md`](../../FOUNDATIONS.md), under the
namespace `TruthMines.Core.Probability.StatMech`: Russo's formula and the sharpness of the phase
transition for Bernoulli bond percolation.

The percolation measure is Mathlib's `setBer(G.edgeSet, p)`, the law of a random set of edges in
which each edge of `G` is open independently with probability `p`.

## Modules

- [`BernoulliEvents.lean`](BernoulliEvents.lean): events of a Bernoulli random set depending on
  finitely many coordinates, independence over disjoint coordinate sets, probabilities as
  polynomials in `p`, **Russo's formula** for `0 < p < 1` (`russo_formula`), and monotonicity in `p`
  of the probability of an increasing event. Locality is Mathlib's `DependsOn`, applied to the
  event as a predicate on coordinates (`coordEvent`); `dependsOnCoords_iff_dependsOn` identifies it
  with `DependsOnCoords` of
  [`Combinatorics/LovaszLocalLemma.lean`](../../Combinatorics/LovaszLocalLemma.lean).
- [`Percolation/Basic.lean`](Percolation/Basic.lean): open paths (`ConnectedIn`, `Escapes`), open
  clusters, the percolation probability `theta`, the critical probability
  `criticalProbability = sup {p | θ(p) = 0}`, and the finite edge sets exploring these events.
- [`Percolation/Subcritical.lean`](Percolation/Subcritical.lean): the Duminil-Copin–Tassion
  functional `phi`, and exponential decay when `φ_p(S) < 1` for some finite `S ∋ o`.
- [`Percolation/Supercritical.lean`](Percolation/Supercritical.lean): the differential inequality
  `f' ≥ (1 - f) / (p (1 - p))` and its integration.
- [`Percolation/Sharpness.lean`](Percolation/Sharpness.lean): the theorem on connected, locally
  finite, vertex-transitive graphs.
- [`Percolation/Lattice.lean`](Percolation/Lattice.lean): the nearest-neighbour graph on `ℤ^d` and
  the theorem in its classical form.

## Main theorem

For a connected, locally finite, vertex-transitive graph `G` and a vertex `o`:

1. if `p < p_c`, there is `c > 0` such that for all `n ≥ 1` the open cluster of `o` reaches
   distance `n` with probability at most `exp (-c n)` (`exp_decay_of_lt_criticalProbability`);
2. if `p > p_c`, then `θ(p) ≥ (p - p_c) / (p (1 - p_c))` (`le_theta_of_criticalProbability_lt`);
3. `p_c = sup {p | φ_p(S) < 1 for some finite S ∋ o}` (`criticalProbability_eq_sSup_phi`);
4. `p_c ≥ 1 / deg(o)`, so the subcritical phase is not empty (`inv_degree_le_criticalProbability`).

`integerLattice_sharpness` states items 1 and 2 for `ℤ^d`, with the distance measured by the
largest coordinate. The strict inequality `p_c < 1` for `d ≥ 2` (Peierls) is not proved here, and
item 2 is vacuous when `p_c = 1`, as for `d = 1`.

## Related formalizations

The Lean 4 repository [`zijie123123/Sharpness`](https://github.com/zijie123123/Sharpness)
(Apache-2.0) proves sharpness on `ℤ^d` for `d ≥ 2` in a finite-volume model. No code is taken from
it.

## References

- H. Duminil-Copin, V. Tassion, *A new proof of the sharpness of the phase transition for Bernoulli
  percolation and the Ising model*, Comm. Math. Phys. 343 (2016) 725–745
  ([arXiv:1502.03050](https://arxiv.org/abs/1502.03050)).
- H. Duminil-Copin, V. Tassion, *A new proof of the sharpness of the phase transition for Bernoulli
  percolation on ℤ^d*, Enseign. Math. 62 (2016) 199–206
  ([arXiv:1502.03051](https://arxiv.org/abs/1502.03051)), Theorem 1.1.
- M. V. Menshikov, *Coincidence of critical points in percolation problems*, Dokl. Akad. Nauk SSSR
  288 (1986) 1308–1311.
- M. Aizenman, D. J. Barsky, *Sharpness of the phase transition in percolation models*, Comm. Math.
  Phys. 108 (1987) 489–526.
- L. Russo, *On the critical percolation probabilities*, Z. Wahrsch. Verw. Gebiete 56 (1981)
  229–237.
