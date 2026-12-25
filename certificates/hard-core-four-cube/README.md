# The hard-core entropy constant in four dimensions

For the nearest-neighbor lattice at unit activity, write $Z_L$ for the number
of independent sets of $\{0,\ldots,L-1\}^4$ with free boundaries. We obtain

$$
\kappa_4=\lim_{L\to\infty} Z_L^{1/L^4} \le 1.41769852873.
$$

[Gamarnik and Katz, §4.2](https://arxiv.org/pdf/0807.1551#page=25) give
$1.417583 \le \kappa_4 \le 1.444713$.
[Butera and Pernici, p. 11](https://arxiv.org/pdf/1510.06172#page=11)
compare with the three-dimensional upper bound $1.43781634614$.
The earlier [48-site certificate](../hard-core-entropy/) on this repository
gives $1.4232804269$. With the same published lower bound, the new interval
has less than one forty-ninth of the previous width. The lower bound is
used for comparison only.

## Reduction in Lean

The modules in [HardCoreEntropy](../../TruthMines/Results/HardCoreEntropy/) prove
the lattice reduction from the definitions, including the existence of the
limit. The periodic cross-section estimate is the relevant special case of
[Friedland and Peled, Theorem 3.4](https://arxiv.org/pdf/math/0402009#page=8).

* `Statement.lean` defines the finite state space, symmetric compatibility (`Layer`), stacks, torus, and `Majorant` predicate; `Layers.lean` proves the closed-walk trace identity.
  A stack of length $n+1$ has $n$ joins and optionally one across the seam.
  Compatibility of two stacks holds at every position. Iteration from one
  Boolean site forbidding adjacent occupied sites gives exactly the lattice
  states. Cutting at the seam identifies periodic stacks with closed walks,
  so their count is $\operatorname{tr}(A^{n+1})$ for the compatibility matrix $A$.
* `Matrix.lean` bounds $\operatorname{tr}(A^{4m})$ by
  $\operatorname{tr}(A^4)^m$ for $m\ge1$. This follows by submultiplicativity
  of the Frobenius norm applied to $(A^2)^m$. It also proves that $Tv\le b v$
  with $v$ a strictly positive integer vector implies
  $\operatorname{tr}(T^L)\le |\mathcal S| b^L$ for a transfer on $\mathcal S$.
* `Boxes.lean` pads each side of a free box of length $4m-1$ with an empty
  layer, closing it into a torus. Shrinking three directions in turn and
  permuting coordinates gives $Z_{4m-1}\le (|\mathcal S| b^{4m})^{m^3}$.
  Here $\mathcal S$ is the set of independent sets of the periodic
  $4\times4\times4$ grid, and $T_{S,I}=1$ if $S\cap I=\varnothing$, zero otherwise.
* `Tiling.lean` and `Solution.lean` prove convergence of $L^{-4}\log Z_L$ to
  its infimum by cutting free boxes into padded blocks of arbitrary side.
  Passing to the limit in the periodic bound gives $\log\kappa_4\le(\log b)/64$.
  For $b=5027694421$, Lean checks $b\cdot 10^{11\cdot64}\le 141769852873^{64}$
  by exact arithmetic.

`kappa_four_le` has precisely one external premise,
`Majorant torus.transfer 5027694421`. The following finite computation
establishes it independently of Lean.

## Finite certificate

Each cyclic coordinate in the order $00,01,11,10$ is a square $Q_2$, hence
our cross-section is $Q_6$. The checker uses vertex flips and permutations
of the six bit coordinates. These preserve independence, inclusion and
disjointness, so $T$ maps invariant vectors to invariant vectors.

### Exhaustive orbit construction

In $Q_{d+1}$, the two halves must be independent in $Q_d$ and disjoint
from one another. The checker enumerates all $2^{16}$ masks of $Q_4$,
keeps the 743 independent ones, and pairs disjoint halves to get the
254,475 independent sets of $Q_5$. All $2^5 5!$ symmetries split these
into 288 orbits. For each labeled set the checker records every symmetry
taking its representative to it.

For $Q_6$ it suffices to visit the 288 representative left halves paired
with every disjoint **labeled** right half. Indeed, the same symmetry acts
on both halves. To register the orbit of such a pair, choose each of the
six axes and each of its two orientations as last coordinate. The remaining
freedom is exactly a simultaneous $Q_5$ symmetry. The inverses of the
recorded maps give every way of returning the new left half to its
representative, with the right half transported along with it. This marks
the complete orbit within the visited pairs. The checker rejects conflicting
or missing indices.

For any particular labeled left half, one fixed transport of it to the
representative bijects compatible right halves with the columns in that row.
Thus each visited pair contributes the orbit size of the left half to
the labeled count of its $Q_6$ orbit. The checker obtains **519,195** orbits
and **19,768,832,143** labeled sets. It uses these multiplicities for an
independent check of the empty-set row at every transfer.

### Applying the transfer without a dense matrix

On each representative enumerate the ways to insert one legal vertex and
the ways to erase one occupied vertex. Keep repetitions of an orbit index.
For an invariant input $f$, put $U_0=f$ and

$$
U_r(S)=\frac{1}{r}\sum_{x\notin S,\ S\cup\{x\}\in\mathcal S}
                 U_{r-1}(S\cup\{x\}).
$$

This counts every independent superset of $S$ of size $|S|+r$ with its
weight exactly once. Each such superset allows $r$ choices of first
insertion. The analogous deletion recurrence sums over subsets. A perfect
matching limits independent sets to size 32. In the increasing-size scan
for insertion, each larger neighbor still holds its value for the previous
depth. For deletion the scan goes in decreasing size. Only feasible ranks
are visited, and every division is checked.

Sum the insertion levels, change the signs at odd ranks, and sum the
deletion levels. The result is

$$
\sum_{U\subseteq S}(-1)^{|U|}\sum_{I\supseteq U} f(I)
=\sum_{I\in\mathcal S} f(I)\sum_{U\subseteq S\cap I}(-1)^{|U|}
=\sum_{I\cap S=\varnothing} f(I).
$$

### Witness and arithmetic

`vector.txt` specifies the step count, scale $a$ and integer bound $b$.
Start at $v_0=\mathbf 1$. For 17 steps take
$v_{t+1}(S)=\lceil a(Tv_t)(S)/(Tv_t)(\varnothing)\rceil$,
where $a=10^{13}$. The checker then directly tests positivity and
$Tv_{17}\le b v_{17}$ on every orbit. No convergence of this iteration
is assumed. No floating-point arithmetic is used.

Inputs to a transfer lie in $[1,a]$. The first subset transform is bounded
by $|\mathcal S|a$, and the second in absolute value by
$2^{32}|\mathcal S|a<2^{112}$. The checker enforces the latter bound
on intermediate levels and totals. There are at most 64 summands per
recurrence. It enforces $0<(Tv)(S)\le (Tv)(\varnothing)=\sum_I v(I)$
before normalization, so the rounding numerator is at most
$|\mathcal S|a(a+1)<2^{122}$. All these operations fit in signed 128-bit
integers. As a second check at the first step, the disjoint sets for a
whole parity class are exactly the $2^{32}$ subsets of the opposite class.

## Reproduction

From the repository root, using Lean and a C++20 compiler with signed 128-bit integers,

```sh
lake build TruthMines.Results.HardCoreEntropy.Solution
python3 -E -B tools/verify_lean.py --compiled --require-compiled TruthMines/Results/HardCoreEntropy/*.lean
python3 -E -B -O tools/verify_certificates.py certificates/hard-core-four-cube --tier standard
```

A positive replay takes about 13 seconds and 415 MiB on the development
machine. The negative tests reduce $b$ by one with the same vector, and
exceed the scale guard. Both must fail at the specified checks.
