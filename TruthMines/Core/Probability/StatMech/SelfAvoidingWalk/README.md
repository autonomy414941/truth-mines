# The Connective Constant of the Honeycomb Lattice

## Scope and track alignment

This directory covers a part of Target 3 (*Critical scaling limits & Loewner evolution*) of the
approved `lattice-statmech-critical` foundation track in
[`FOUNDATIONS.md`](../../../FOUNDATIONS.md): Smirnov's parafermionic observable, one of the
"classical 2D critical observables" of that target. The declarations are in
`TruthMines.Core.Probability.StatMech.SelfAvoidingWalk`, a part of the namespace of the track. The
theorems are classical, and no new result is claimed.

## Main results

Let `c_n` be the number of self-avoiding walks with `n` steps from a vertex `v` of a locally finite
graph `G` (`sawCount G v n`; on other graphs this number can be infinite, and then `sawCount` is
`0`).

1. On the honeycomb lattice, `c_n ^ (1 / n) → √(2 + √2)` (`tendsto_sawCount_honeycomb`). This is
   Theorem 1 of Duminil-Copin and Smirnov.
2. On the honeycomb lattice, `√(2 + √2) ^ n ≤ c_n` for every `n` (`pow_le_sawCount_honeycomb`).
3. On a locally finite graph `G`, the probability `θ(p)` that the open cluster of `v` is infinite
   satisfies `θ(p) ≤ c_n p ^ n` for every `n` (`theta_le_sawCount_mul_pow`). If
   `c_n ^ (1 / n) → μ` with `μ ≥ 1`, then the critical probability for bond percolation from `v` is
   at least `1 / μ` (`inv_le_criticalProbability`). So it is at least
   `1 / √(2 + √2) ≈ 0.541` on the honeycomb lattice
   (`inv_sqrt_le_criticalProbability_honeycomb`).

Here `G` is Mathlib's `SimpleGraph`, a self-avoiding walk is a `SimpleGraph.Walk` with
`Walk.IsPath`, and `theta` and `criticalProbability` are those of
[`Percolation/Basic.lean`](../Percolation/Basic.lean). The graph `honeycomb` has the integer points
`(x, y, z)` with `x + y + z ∈ {0, 1}` as vertices. Two of them are adjacent if and only if the
distance of their projections to the plane is `1` (`honeycomb_adj_iff_dist`).

## Outline of the proof

Let `x = 1 / √(2 + √2)`. The weight of a walk with `n` edges is `x ^ n exp (i π W / 8)`, where `W` is
the total turning of the reversed walk in units of `π / 3`. This is twice the complex conjugate of
the contribution of the walk to `(z - v) F(z)` in the paper, where `F` is the observable, `z` is the
middle of the last edge and `v` is the vertex before it.

1. **The contour integral** (`sum_exitWeight_add_domainWeight`). The weights of the two walks that
   extend a walk by one edge add up to its weight, because `2 x cos (π / 8) = 1`. If the new edge
   closes a loop, the walk that goes around the loop in the other direction has the opposite weight.
   So, in a domain which contains the first vertex and lies on the right of the source, the walks
   that leave the domain have total weight `1`, up to the walks that are still inside after `N`
   steps.
2. **The turning of a loop** (`winding_loop`). The cancellation needs the exact value of the turning
   of a loop at the end of a self-avoiding walk. It follows from a discrete form of Hopf's theorem
   of turning tangents (`turning_eq_view`): the turning of a simple polygonal path is the sum of the
   angles by which it moves as seen from its two end points.
3. **The strip.** In a strip of width `T`, let `A_T` and `B_T` be the generating functions of the
   walks that leave on the left and on the right, where the step which leaves the strip is counted.
   Without this step the walks are arches and bridges, so `B_T` is `x` times the generating function
   of the bridges. Then `B_T ≤ 1`
   (`mul_walkSum_isBridge_le_one`), and `cos (3 π / 8) A_T + B_T = 1` if the generating function of
   all self-avoiding walks is finite at `x` (`arch_add_bridge_eq_one`).
4. **Divergence at `x`** (`walkSum_isSelfAvoiding_eq_top`). By the second relation, `B_T` would be
   at least `c / T`, and the sum of the `B_T` is infinite.
5. **Convergence below `x`** (`walkSum_isSelfAvoiding_ne_top`). As in the work of Hammersley and
   Welsh, a self-avoiding walk is cut into two walks in half-planes, and each of these is cut into
   bridges of decreasing widths. Up to two edges between the pieces are left over. A width can occur
   once in each half, so the generating function of the walks is bounded by the square of a product
   over the widths, up to a constant. Below `x`, `B_T ≤ 1` gives exponential decay in `T`, and the
   product converges.

The proof differs from the paper in step 3. The paper takes limits of finite trapezoids and has a
third term `E_T` for their upper and lower sides. Here the walks are ordered by their number of
steps instead. If the generating function is finite, the weight of the walks that are still in the
strip after `N` steps tends to `0`, so there is no third term. If it is infinite, there is nothing
to prove in step 4.

## Modules

- [`Basic.lean`](Basic.lean): `sawCount` for a graph, and item 3 for locally finite graphs.
- [`PathTurning.lean`](PathTurning.lean): the turning of simple polygonal paths in the plane.
- [`Honeycomb.lean`](Honeycomb.lean): the lattice, its embedding in the plane, and the separation of
  disjoint edges.
- [`HoneycombWalk.lean`](HoneycombWalk.lean): walks as lists of edge labels, and their winding.
- [`Observable.lean`](Observable.lean): the weights and step 1.
- [`WalkSum.lean`](WalkSum.lean): generating functions with values in `[0, ∞]`.
- [`Strip.lean`](Strip.lean): bridges and arches, and the winding of walks that leave a strip.
- [`Bridges.lean`](Bridges.lean): steps 3 and 4.
- [`BridgeDecomposition.lean`](BridgeDecomposition.lean): step 5.
- [`ConnectiveConstant.lean`](ConnectiveConstant.lean): the main results.

## Not treated here

- The conjectured asymptotic behaviour `c_n ~ A n ^ (11 / 32) √(2 + √2) ^ n`, and the conjecture
  that the scaling limit is `SLE_{8/3}`.
- The subexponential upper bound of Hammersley and Welsh for `c_n`. Only the decomposition is used.
- The exact critical probability `1 - 2 sin (π / 18)` for bond percolation on the honeycomb lattice.

## References

- H. Duminil-Copin, S. Smirnov,
  [*The connective constant of the honeycomb lattice equals √(2+√2)*](https://arxiv.org/abs/1007.0575),
  Ann. of Math. 175 (2012) 1653–1665.
- J. M. Hammersley, D. J. A. Welsh, *Further results on the rate of convergence to the connective
  constant of the hypercubical lattice*, Quart. J. Math. Oxford 13 (1962) 108–110.
- H. Hopf, *Über die Drehung der Tangenten und Sehnen ebener Kurven*, Compositio Math. 2 (1935)
  50–62.
- S. R. Broadbent, J. M. Hammersley, *Percolation processes I. Crystals and mazes*, Proc. Cambridge
  Philos. Soc. 53 (1957) 629–641.
- B. Nienhuis, *Exact critical point and critical exponents of O(n) models in two dimensions*, Phys.
  Rev. Lett. 49 (1982) 1062–1065.

Another Lean formalization of the theorem of Duminil-Copin and Smirnov is
[`vbeffara/SAW`](https://github.com/vbeffara/SAW). The proof here was written independently of it.
