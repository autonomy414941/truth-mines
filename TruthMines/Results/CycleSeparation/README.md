# A strict capacity advantage for unrestricted pairs

For every sufficiently large odd $n$ we prove

$$\Theta(C_n) < \frac n2-\frac{23}{20n}\ \le\ \Theta(T_n).$$

See [separation and cycle_lt_triangular](Solution.lean) (stated in [Statement.lean](Statement.lean)).
Both sides use [Shannon capacity via strong graph powers](../../Core/Combinatorics/StrongProductCapacity.lean).
Here $T_n$ is the [triangular graph](../TriangularCapacity/Statement.lean),
the intersection graph of pairs of an $n$-set. Using all pairs
instead of just consecutive pairs gives a strict advantage in the
exponential growth rate of disjoint box packings. For even widths
a perfect matching already attains the common volume bound.

## External problem and comparison

[Mathew, Östergård and Popa](https://doi.org/10.37236/3214) compare
connected and unrestricted boxes. The induced cycle gives
$\Theta(T_n)\ge\Theta(C_n)$. Their fourth-power packing of size 27
at width five gives a strict inequality there. They give lower
bounds at specific larger odd widths.
[Jurkiewicz, §8.4, Conjecture 8.4.1 and (8.37)](https://repozytorium.biblos.pk.edu.pl/redo/resources/25729/file/suwFiles/GancarzewiczG_SelectedTopics.pdf#page=126)
records the conjectural value $n/2$ for the pair case of complements
of Kneser graphs, and the induced-cycle comparison.

The earlier [inverse-linear bound](../TriangularCapacity/README.md)
leaves a gap of $128/n$. It gives no strict comparison, since even
the [Lovász bound](https://doi.org/10.1109/TIT.1979.1055985) for
$C_n$ has gap asymptotic to only $\pi^2/(8n)$. The new construction
crosses that bound for **all sufficiently large odd widths**.
It leaves the exact odd-width capacities open. The threshold
implicit in the proof is large.

## The construction

At width $N+1$, with $N$ a large power of two, a letter is either
exceptional or an ordinary pair in $G\times V$, where $G,V$ are
binary vector spaces, $|G|=M=N/8$ and $|V|=8$. We call the two
components high and low. Group coordinates in threes.

We use the [rate framework](../TriangularCapacity/Rates.lean).
A rate $r$ in a region means at least $c r^k$ boxes in its $k$th
power for every length $k$, with $c>0$ independent of length. This
lets us add rates on disjoint regions by assigning coordinates to
the regions in all possible ways. Within a region every side of
each box must have two distinct letters.

### Local patterns

Reserve high triples of sum zero. At each triple, the region
consists of the ordinary words with **nonzero** low sum, and all
words with one exceptional letter. With one high label erased,
the other two determine it. A [regular pattern](Regular.lean)
packs this region with 80 boxes.

Select a transversal of $M$ high triples of sum zero, with each
high label occurring once on each axis. These triples also receive
the words with **two** exceptional letters. One surviving high
label determines the triple. Its region now has $640+24$ points.
The [central pattern](Central.lean) gives 34 boxes and 96 pieces
of shape $1\times2\times2$ in various orientations. They occupy
$34\cdot8+96\cdot4=656$ points. Each short side is ordinary,
and at most one other side contains the exceptional letter.
The lists are witnesses, with membership, dimensions and pairwise
separation [checked](Check.lean) [in Lean](CheckTips.lean).

### Lengthening the short sides

Use $L=2^{20}$ exchanges per short piece. Each of the $J=96L$
jobs gets a different nonzero shift $h$ in $G$. Reserve the
ordinary words with high sum $h$ as well. Normally each such high
triple gives 64 boxes.

At a central triple $p$, orient the axes so the singleton is first,
and the third side avoids the exceptional letter. Change the
first high label by $h$, then change the second by $h$. This gives
one ordinary block of sum $h$ and one regular block of sum zero.
The two blocks together can supply **143 boxes** and two more
sections of the short piece. The exchange works in both cases for
the second side, [with](PatchTrue.lean) or [without](PatchFalse.lean)
the exceptional letter. The checked patterns use standard low labels.
[Linear changes and translations](Recolor.lean) place the third pair
as desired while preserving the zero-sum condition. The second high
label has two copies and its extra copy can use an independent
relabeling. See [Trade](Trade.lean) and [Exchange](Exchange.lean).

Across central triples all these assignments are disjoint.
On two equal factors of $G$ use the triples
$((x,y),(y,x+y),(x+y,x))$. Erasing the first component still
reveals the central triple. Put every shift in that component.
An optional extra three-bit factor handles the other parity of
the binary exponent. See [Powers](Powers.lean) and [Plan](Plan.lean).

Each short piece now has width $2L+1$. The earlier bound gives
rate $L+1/2-e$ on that side with $e=1/10000$. Each exchange costs
one box, so relative to an ordinary regular pattern the net gain
per central triple is

$$34+96(143L+L+1/2-e)-144J-80=2-96e.$$

This step recovers most of the volume lost to double exceptions.
It is essential to the strict inequality.

### Recursion and the comparison

The remaining ordinary words have $m=N-7-8J$ possible total sums.
Any two sum layers tile jointly by toggling their difference on
each axis. A code on the pairs of these $m$ labels with rate
$m/2-u$ therefore gives rate $(N/2)^2(m/2-u)$ in this region.
Adding the rates above gives the [block rate](BlockRate.lean)

$$\frac{(N+1)^3-(N+1)}8-12Ne-\frac{N^2u}4.$$

If $c/n$ bounds the deficit at all sufficiently large odd widths,
use $u=(c+1/100)/N$ for the smaller alphabet. Take the cube root
and pad by pairs from $N+1$ to the desired width, choosing
$N\le n-1<2N$. This [improves](Estimate.lean) the coefficient to
$(2c+1.1)/3$. [Twenty iterations](Iterate.lean) from 128 suffice.

On the other side, [Orthogonal](Orthogonal.lean), [Wave](Wave.lean)
and [Cycle](Cycle.lean) prove the Lovász upper bound
$n\cos(\pi/n)/(1+\cos(\pi/n))$ directly. The weighted Fourier
kernel vanishes at nonzero displacements other than the two cycle
steps. On a code its tensor power is diagonal. Keeping the constant
Fourier component gives the bound, and an elementary cosine
estimate finishes the strict comparison.
