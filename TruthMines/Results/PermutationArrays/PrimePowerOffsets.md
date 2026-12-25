# Permutation arrays just above prime powers

Write $M(n,d)$ for the largest number of permutations of $n$ symbols at
pairwise Hamming distance at least $d$. Both constructions below give
witnesses of [`HasArray`](Statement.lean), finite sets of permutations of
`Fin n` in which two different rows agree in at most one position.

## One new symbol above a prime

For every prime $p\ge 6561$,
[`prime_successor_bound`](Solution.lean) (proved in [PrimeSuccessor.lean](PrimeSuccessor.lean)) gives

$$
M(p+1,p)\ \ge\ p^{3/2}-2p^{5/4}-7p.
$$

This raises the leading coefficient from $1/2$ in the bound of Bereg,
Morales and Sudborough quoted by [Bereg, Miah and Islam, equation (3)](https://arxiv.org/pdf/2612.06826#page=2)
to $1$. The error grows as $p^{5/4}$ here, compared with $O(p)$ there. The latter paper also
[assigns slopes to progressions by matching](https://arxiv.org/pdf/2612.06826#page=13)
for individual lengths. The result above is uniform in the prime.

Let $s=\lfloor\sqrt p\rfloor$, $D=2(\lfloor\sqrt s\rfloor+3)$,
$k=s-D$ and $b=\lfloor p/k\rfloor$.
[`prime_successor_array`](Solution.lean) (proved in [PrimeSuccessor.lean](PrimeSuccessor.lean)) gives exactly $bk^2+p$
rows. Take $b$ disjoint intervals of length $k$, each with its own slope
$a$ in the prime field. In the block for interval $I$, for each
$(x,y)\in I^2$ take the line $f(u)=au+(y-ax)$. Replace its value at $x$
by the new symbol and move $y$ to the new position. The key is to get
$k^2$ different intercepts in every block.

* [FractionSlopes.lean](FractionSlopes.lean) takes an ordered coprime
  pair in $[1,D]^2$. Use the larger entry as the denominator $d$. Lift
  the smaller one modulo $d$ to $t\in(k,k+d]$. Use slope $t/d$ or
  $-t/d$ according to the order of the pair. Since $2(k+D)D<p$,
  comparing signed fractions modulo $p$ reduces to comparing them over
  the rationals. The slopes are distinct.
* Translate the interval to $[0,k-1]$. For the positive sign, a repeated
  intercept would give $dy+tu=dv+tx$ modulo $p$. Both sides are smaller
  than $p$ since $(k+2D)k\le p$. Reduction modulo $t$ now gives $y=v$ by
  coprimality, then $u=x$. Exchanging the two position coordinates handles
  the negative sign.
* [CoprimeGrid.lean](CoprimeGrid.lean) bounds the number of ordered
  coprime pairs below by $D^2/4$, enough for all $b$ intervals. In each
  block the old rows disagree everywhere and two different pairs share
  at most one coordinate. Between blocks the intervals are disjoint
  and distinct slopes give at most one old agreement.
  [IntervalInsertion.lean](IntervalInsertion.lean) also includes all $p$
  translations of slope $1$ fixing the extra symbol. This slope cannot
  separate a grid of width at least two.

## Any fixed positive number of new symbols

For a prime power $q$ and an integer $r\ge 1$ with $42r\le\lfloor\sqrt q\rfloor$,
[`prime_power_offset_bound`](Solution.lean) (proved in [PrimePowerOffsets.lean](PrimePowerOffsets.lean)) proves

$$
M(q+r,q+r-1)\ \ge\ \frac{3r}{(8r)^{2r}} q^{3/2}.
$$

In particular, this gives exponent $3/2$ at every fixed offset $r\ge 2$
even above primes and other nonsquare prime powers. The coefficient
decreases rapidly with $r$. For square prime powers and $r\ge 2$, the existing
[quadratic extension](Quadratic.lean) gives a stronger bound over a wider
range of offsets. For two insertions, the parallel construction in
[Bereg, Mojica, Morales and Sudborough, Theorem 7](https://arxiv.org/pdf/1804.08252#page=13)
would require distance $q+1$ within an old block of length $q$ at this
target. Here the old distance within a block is $q$.

The finite result [`prime_power_offset_insertion`](Solution.lean) (proved in [PrimePowerOffsets.lean](PrimePowerOffsets.lean))
allows any $k\ge 1$ and $b\ge 0$ satisfying
$bk\le q-1$ and $32r^2(k+1)^2\le q-1$. It gives $m$ fully inserted rows with

$$
2q^r m\ \ge\ bq k^{2r}.
$$

Use $b$ distinct nonzero slopes in the field of order $q$. Give each
block a disjoint set of $k$ nonzero labels. A candidate chooses a block,
an intercept $B$, and a label in that block for each of $2r$ columns.
The columns come in pairs, one position and one value per new symbol.
Scale the labels by a nonzero factor per column, common to all candidates.
Write $X_j,Y_j$ for a candidate's scaled pair and $a$ for its slope.
Its required offsets are $h_j=aX_j+B-Y_j$.

**Selecting the candidates.** Weight position columns by $a$ and value
columns by $1$. For each candidate and each column, take both signs of the
weighted difference from its chosen label to any label in its block or
to zero. Retain the candidate if different columns have no common
nonzero scaled difference. Only differences from the chosen label matter.
For a collision of two given nonzero differences in distinct columns,
one scalar is forced once the other is fixed. The fraction of bad choices is at most
$(2r\cdot 2(k+1))^2/(q-1)\le 1/2$ by a union bound.
[ScaledDifferences.lean](ScaledDifferences.lean) averages over the scalar
vectors, then chooses a largest class of survivors with the same $h$.
There are at most $q^r$ classes.

**Checking the distance.** [OffsetInsertion.lean](OffsetInsertion.lean)
inserts at $X_j$ and moves $Y_j+h_j$ to the new position. Comparison
with zero ensures the positions of one row are distinct. Within a block,
two surviving candidates satisfy

$$
a\,\Delta X_j + \Delta B = \Delta Y_j.
$$

If $\Delta B=0$, separation forces both differences to vanish for every
$j$, so the candidates coincide. Otherwise each agreement forces either
$\Delta Y_j=\Delta B$ or $a\,\Delta X_j=-\Delta B$. Two agreements would
give a forbidden collision between columns. Across blocks, scaling and
common offsets preserve disjointness in each column, leaving at most
one agreement from the original lines.

Taking $s=\lfloor\sqrt q\rfloor$, $k=\lfloor s/(6r)\rfloor-1$ and
$b=6r(s+1)$ gives the displayed bound since $8rk\ge s+1$.

## Scope of the upper bound

For $r\ge 1$, [`parallel_insertion_sqrt_bound`](Solution.lean) (via `HasParallelInsertion.sqrt_bound` in [InsertionBound.lean](InsertionBound.lean))
gives $m\le q^{3/2}$ in the [parallel insertion model](Parallel.lean).
In a block with $u$ rows, the position and displaced value for a single
symbol determine the row. If their support sizes sum to $c$, then
$4u\le c^2$. Distinct translates give $u\le q$, hence
$2u\le c\sqrt q$. Summing uses disjointness of the supports across blocks.

Thus the exponent is sharp for fully inserted rows in this model at
each fixed positive offset. The one-symbol prime construction also
attains the leading coefficient asymptotically. The extra $p$ translations
are counted separately. The unrestricted maximum remains open in general.
