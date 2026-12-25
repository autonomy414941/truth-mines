# The Cluster Expansion for Polymer Systems

## Scope and track alignment

This directory covers the cluster expansion of Target 2 (*DLR Gibbs measures & cluster expansions*)
of the approved `lattice-statmech-critical` foundation track in
[`FOUNDATIONS.md`](../../../FOUNDATIONS.md), under the namespace
`TruthMines.Core.Probability.StatMech`: the theorem of Kotecký and Preiss for abstract polymer
systems, the decay of truncated correlations, and the hard-core lattice gas at small activity with
an analytic pressure on `ℤ^d`.

## Setting

The polymers are the elements of any type `P`, with a graph `G` on `P`. Two polymers are
incompatible if they are equal or adjacent in `G`. For weights `w : P → ℂ` and a finite set `Λ` of
polymers, `polymerPartition G Λ w` is the sum of `∏ x ∈ I, w x` over all sets `I ⊆ Λ` of pairwise
compatible polymers. For constant weights it is the independence polynomial of the graph induced on
`Λ`.

A cluster is a finite sequence `x₁, …, xₙ` of polymers, in which a polymer may occur more than once.
Its weight is `φ(x₁, …, xₙ) w(x₁) ⋯ w(xₙ) / n!`. The Ursell function `φ` is the sum of
`(-1) ^ (number of edges)` over the connected graphs on `{1, …, n}` whose edges join incompatible
polymers.

## Results

1. **Dobrushin's theorem** (`DobrushinCondition.partition_ne_zero`,
   `DobrushinCondition.norm_partition_sdiff_le`). If
   `|w x| exp (∑ y ∈ F, μ y) ≤ 1 - exp (-μ x)` for all finite sets `F` of neighbours of `x`, no
   partition function vanishes, and `|Z (Λ \ A)| ≤ exp (∑ x ∈ A, μ x) |Z Λ|` for all `Λ`.
2. **The theorem of Kotecký and Preiss** (`kotecky_preiss`). Suppose that `d ≥ 0` and that for every
   `x` the sum of `|w y| exp (a y + d y)` over the polymers `y` incompatible with `x` is at most
   `a x`. Then the sum of the weights of the clusters in a finite set `Λ` converges absolutely, and
   its exponential is `Z Λ`. The sum of `|weight| exp (∑ d)` over all clusters which are
   incompatible with `x` is at most `a x`, without a restriction to a finite volume. The same
   expansion holds under Dobrushin's condition, with the bound `μ x` for the clusters which contain
   `x` (`DobrushinCondition.exp_tsum_polymerClusterWeight`,
   `DobrushinCondition.tsum_norm_polymerClusterWeight_le`).
3. **Decay of truncated correlations** (`DobrushinCondition.exists_exp_mul_eq`). If the weights are
   at most `θ ≤ 1` times weights with Dobrushin's condition, then
   `Z Λ Z (Λ \ (A ∪ B)) = exp S Z (Λ \ A) Z (Λ \ B)` with
   `|S| ≤ θ ^ (dist(A, B) + 1) ∑ x ∈ A, μ x`, uniformly in `Λ`.
4. **The hard-core lattice gas.** Here the polymers are the vertices of a graph with degrees at most
   `Δ ≥ 1`, all with weight `z`. Let `ρ = Δ ^ Δ / (Δ + 1) ^ (Δ + 1)`.
   - `Z Λ z ≠ 0` for all complex `z` with `|z| ≤ ρ` and all finite `Λ` (`latticeGas_ne_zero`).
   - For `0 ≤ z < ρ` the truncated correlations decay exponentially, uniformly in `Λ`
     (`abs_latticeGas_truncated_le`).
   - On a vertex-transitive graph the pressure is analytic for `|z| < ρ`
     (`differentiableOn_latticeGasPressure`). For `|z| ≤ ρ`, the logarithm of `Z Λ z` given by the
     expansion differs from `|Λ|` times the pressure by at most `log (1 + 1 / Δ)` times the size of
     the outer boundary of `Λ` (`norm_tsum_sub_card_mul_pressure_le`).
   - On `ℤ^d`, `d ≥ 1`, the pressure is the limit of `log (Z z) / |[-n, n]^d|` over the cubes
     `[-n, n]^d` for `0 ≤ z ≤ ρ`, with `Δ = 2 d` (`integerLattice_latticeGasPressure`).

## Modules

- [`Ursell.lean`](Ursell.lean): the Ursell function of a finite graph, its sign, and its
  decomposition by the component of a vertex.
- [`PartitionFunction.lean`](PartitionFunction.lean): partition functions, the conditions of
  Dobrushin and of Kotecký and Preiss, and Dobrushin's theorem.
- [`Logarithm.lean`](Logarithm.lean): the Taylor series at `0` of the logarithm of an entire function
  without zeros in the closed unit disc converges at `1`.
- [`Recursion.lean`](Recursion.lean): sums of Ursell functions over sequences of polymers are the
  derivatives at `0` of the logarithm of the partition function.
- [`Convergence.lean`](Convergence.lean): the cluster expansion and the theorem of Kotecký and Preiss.
- [`Correlations.lean`](Correlations.lean): clusters with nonzero weight are connected, and the decay
  of truncated correlations.
- [`LatticeGas.lean`](LatticeGas.lean): the hard-core lattice gas.

## Proof

Dobrushin's theorem is an induction on `Λ` with `Z (Λ ∪ {x}) = Z Λ + w x Z (Λ \ N(x))`. For the
expansion, consider the weights `t w` for complex `t`. The partition function is a polynomial in `t`
without zeros for `|t| ≤ 1`, so the Taylor series of its logarithm converges at `t = 1`. The
decomposition of a graph by the component of a vertex identifies the coefficients with sums of Ursell
functions.

Absolute convergence needs no estimate for the number of trees. The Ursell function of a graph with
`n` vertices has the sign `(-1) ^ (n + 1)`. So for the weights `-|w|`, which satisfy the same
condition, all clusters have nonpositive weights, and the sum of their absolute values is
`-log Z`. The clusters in `Λ` which contain `x` have the total absolute weight
`log (Z (Λ \ {x}) / Z Λ) ≤ μ x` for these weights.

## Relation to classical gases

If `P` is countable and the weights have the form `z m(x)`, with `m(x) ≥ 0` and one complex number
`z`, the polymer system is a gas with a hard-core interaction in the sense of
[`ContinuousGas/`](../ContinuousGas/README.md), and the Mayer series of the gas is the cluster
expansion ([`PolymerSystems.lean`](../ContinuousGas/PolymerSystems.lean)).

## Not treated here

The larger radius `(Δ - 1) ^ (Δ - 1) / Δ ^ Δ` of Shearer for `Δ ≥ 2`, polymer systems with soft
interactions, Gibbs measures in infinite volume, and the expansions of the Ising model at high and
at low temperature.

## Related formalizations

The descriptions follow the READMEs of these projects. No code is taken from them.

- [`vltanh/lean4-cluster-expansion`](https://github.com/vltanh/lean4-cluster-expansion) (Lean 4,
  Apache-2.0) treats Mayer's cluster and virial expansions for particles in continuous space with a
  repulsive pair interaction, for real activities. It covers the virial expansion and the canonical
  ensemble, which are not treated here.
- [`Shariq81/yang-mills-mass-gap`](https://github.com/Shariq81/yang-mills-mass-gap) (Coq) contains
  the bounds of Kotecký and Preiss with the Penrose tree-graph inequality, and applications to
  lattice gauge theory at strong coupling.
- [`24high/cluster-expansion-lean`](https://github.com/24high/cluster-expansion-lean) (Lean 4)
  treats abstract polymer systems too: the criteria of Kotecký–Preiss, Dobrushin and
  Fernández–Procacci, the cluster series with the Penrose tree-graph bound, and thermodynamic
  limits.
- The open Mathlib pull request
  [#42888](https://github.com/leanprover-community/mathlib4/pull/42888) proposes the partition
  function over the independent sets of a graph and the criteria of Dobrushin and Kotecký–Preiss.

## References

- R. Kotecký, D. Preiss, *Cluster expansion for abstract polymer models*, Comm. Math. Phys. 103
  (1986) 491–498.
- R. L. Dobrushin, *Estimates of semi-invariants for the Ising model at low temperatures*, Amer.
  Math. Soc. Transl. (2) 177 (1996) 59–81.
- A. D. Scott, A. D. Sokal, *The repulsive lattice gas, the independent-set polynomial, and the Lovász
  local lemma*, J. Stat. Phys. 118 (2005) 1151–1261
  ([arXiv:cond-mat/0309352](https://arxiv.org/abs/cond-mat/0309352)), Proposition 2.8 and
  Corollaries 5.3 and 5.7.
- S. Friedli, Y. Velenik, *Statistical Mechanics of Lattice Systems: A Concrete Mathematical
  Introduction*, Cambridge University Press, 2017, Chapter 5.
