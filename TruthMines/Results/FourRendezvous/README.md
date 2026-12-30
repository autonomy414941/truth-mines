# Subquadratic four-state rendezvous

Let $T_4(A)$ be the minimum length of a word taking some four distinct
states of a synchronizing deterministic automaton $A$ to a common state.
Both the starting states and the destination are free. For $n\ge4$ states
and arbitrary alphabets, [Solution.lean](Solution.lean) (specified in [Statement.lean](Statement.lean)) proves

$$
T_4(A)=O(n^{63/32}).
$$

The theorem `four_rendezvous_subquadratic` gives an absolute constant
$C$ such that $T_4(A)^{32}\le C n^{63}$. The finite version
`four_rendezvous_at_scale` gives $T_4(A)\le2048N^{63}$ whenever
$N\ge2^{60}$ and $n\le N^{32}$. The constants are large. The gain
over the earlier quadratic bounds is asymptotic.

[Su's rank-cut bound](https://arxiv.org/abs/2612.02493) gives
$(81/242)n^2+3n+1$. The [earlier result below](#the-earlier-quadratic-bound)
gives $(2/9+o(1))n^2$. The new exponent gives a power saving toward
[Szykuła, §2.5, Conjecture 11](https://doi.org/10.4204/EPTCS.451.3)
at $k=4$. A linear bound remains open, as does the sharper question
of [Zhang, supplement §S1.6](https://arxiv.org/abs/2609.19173v2)
for strongly connected binary automata.

## Proof of the power saving

We may work in a strongly connected automaton. In general we work
in the sink component if it has at least four states. Otherwise four
inputs can be absorbed there and reset in linear time.

Assume that no four inputs meet through $2048N^{63}$ letters. Call a
nonempty set of at most three states a cell. Write $F_w$ for the
preimage of $F$ under $w$, and $\mu(F)$ for the shortest time to
merge $F$. Thus $|F_w|\le3$ when $\mu(F)+|w|$ fits in the assumed
interval. The graph $E_t$ joins distinct states merging by time $t$.

The proof uses three successive fractional covers. The first finds
a cell that cannot be avoided for a long time. This gives short
words omitting all neighbors of a prescribed state at once. The second
finds a cell with the same protection and a faster merging time.
The third produces a linear equation of exponential accuracy for a
whole family of short preimages. A determinant argument propagates
the equation up to a reset, where it must fail.

### Fractional covers and charges

The empty set costs zero. Charge each nonempty set a base price $L$
and three nonnegative fees. Cells of cost $c(F)<3L$ are eligible.
We arrange that every point belongs to an eligible cell of price $L$.

[FractionalCover.lean](FractionalCover.lean) uses minimax with payoff
$\mathbf 1_{x\in F}/c(F)$ to construct state masses $0\le p_x\le L$
and cell weights $\lambda_i\ge0$. With $p(F)=\sum_{x\in F}p_x$,

$$
p(F)\le c(F)\quad (|F|\le3),\qquad
\sum_i\lambda_i c(F_i)=L,\qquad
\sum_i\lambda_i p((F_i)_w)\ge L
$$

for every word $w$. The weights sum to at most one, and some weight
is at least $1/(3n^3)$ since triples with repetitions can index all cells.

Prepend letters one at a time. Let $G(w)$ sum the positive increments
of each fee separately, weighted by $\lambda_i$. While all preimages
have size at most three, the total price cannot fall below $L$.
Consequently $G(uw)$ pays for all positive drops of any one fee or
the first two together when we prepend $u$ to $w$. Also

$$
\lambda_i | p((F_i)_w)-c(F_i) |\le G(w).
$$

See [PriceAccounts.lean](PriceAccounts.lean). A fee grows by at most
$(1+\text{fee})/b$ per letter. If every positive increment of a fee
has at least $D$ prefixes among a common list of $n$ which each
remove its old value from a specified subtotal, then its weighted
increment $\delta$ satisfies

$$
Db\,\delta\le D+n\max_u G(uw).
$$

[Charging.lean](Charging.lean) sums over all cells for each prefix
before applying the drop bound. [LevelFees.lean](LevelFees.lean)
constructs a nondecreasing fee on integer levels, skipping an arbitrary
set of levels. Between its zero and full cutoffs it needs at most
$b(k+2)$ unskipped steps to reach $2L$ when $L\le2^k$.

### Paying for pair times

Use a word $u_x$ of length at most $h$ missing every $E_B$-neighbor
of $x$. Let $s(F)$ be the largest pair time in $F$, and $a(F)$ the
smallest pair time when $F$ is a triple. Use zero for missing values.
Both increase by at most one per letter. The pair fees are
$f(s(F))$ and $f(a(F)+h)$, where $f$ vanishes through at least $2h+1$,
reaches $2L$ by $B$, and skips times incident to vertices of degree
below $D$ and their shifts by $h$. This costs at most $2nD$ levels.

For a rising diameter fee choose a diameter endpoint whose deletion
leaves a pair of minimum time or a singleton. At least $D$ of the
words $u_x$ omit that endpoint. The new diameter is at most $a(F)+h$
and the new minimum is at most $h$. Thus the combined drop pays
the entire diameter fee. For a rising minimum fee, missing one endpoint
of a minimum pair suffices. See [PairGeometry.lean](PairGeometry.lean)
and [PairCharges.lean](PairCharges.lean).

### Obtaining two mandatory cells

In the first two covers the third fee tracks $\mu(F)$. Start charging
only beyond the diameter cutoff plus enough time for all extensions.
Any rise then starts at a triple. For each $x$ we have a word $v_x$
of length at most $n$ with two inputs arriving at $x$. It must miss
some other member of every jointly fast triple containing $x$.
Deleting a member leaves at most a pair, so the joint fee vanishes.

Draw an arrow from $x$ to each state missed by $v_x$. Every fast
triple has an outgoing arrow inside it from each member. If all three
indegrees are below $D'$, choose the target of an arrow, then its
source, then the third point, which points to one of the first two.
There are at most $2n(D')^2$ choices. Skipping those merging times
suffices for the third fee. See [JointLevels.lean](JointLevels.lean)
and [JointCharges.lean](JointCharges.lean).

A cell is mandatory through $H$ if every preimage through $H$ is
nonempty and has size at most three. The first cover uses
$L=N^{180}$, $b=N^{62}$, $D=N^{31}$ and $D'=N^4$.
The [triple bound](../TripleRendezvous/Solution.lean) lets us
steer three inputs to any $x$ in at most $H/2$ letters for
$H=2^{22}N^{57}$. This omits all its fast neighbors by the no-four
assumption. The shorter $v_x$ are essential for the joint fee.

[TwoHorizons.lean](TwoHorizons.lean) handles these two lengths.
Given a bound $R$ on $G$ through $rH$ with $r\ge2$, iterate the
increment estimates on lengths $30n$ down to $n$ to get
$G(w)\le 1+129(1+R)/N^{29}$ for $|w|\le n$. Every initially
positive joint fee can be removed by at least one $v_x$. Their
weighted sum is thus bounded by $n$ times this last estimate.
Over the entire interval of interest, one plus each joint fee grows
by a factor of at most two. This yields a new bound
$N^{30}+(1+R)/(2N)$ through $(r-1)H$. Starting from the crude
per-letter bound $6L$ gives $G\le2N^{30}+1$ through $H$.
By the imbalance bound a heavy cell is mandatory through $H$.

[ShortOmissions.lean](ShortOmissions.lean) reduces $h$ to $4n$.
If a triple is already available in $2n$ letters, steer it.
Otherwise every singleton is avoidable within $2n$ letters by
[Avoidance.lean](../../Core/Automata/SubsetReset/Avoidance.lean). Some preimage of
the mandatory cell through $n$ letters has size at most two, since
a constant size of three would persist by linear span stabilization
and contradict a reset. Avoid one point if necessary, leaving just
one possible arrival, then steer it to the desired state. If a fast
neighbor were present too, a long omission word aimed at one of its
inputs would remove every possible input to the unique arrival.

[SecondCover.lean](SecondCover.lean) now uses $D=D'=N^{10}$ and
$b=512N^{55}$ to lower the joint cutoff to $2^{19}N^{56}$.
[GrossDiscount.lean](GrossDiscount.lean) uses the rate $1/(2s)$
for $s=8N^{33}$. A bound of the form
$(1+2^j)((1+1/(2s))^{|w|}-1)$ improves by decreasing $j$ by one
at the cost of $s$ letters of horizon. This gives $G\le2$ through
$s$ and hence another mandatory cell.

Here is why its protection lasts much longer. Steer its merged
output into the first mandatory cell. The resulting preimage contains
the new cell. An extra point would let its short omission word avoid
the entire new cell, since all pairs in that preimage are fast enough.
Thus the new cell is itself a short preimage of the first, so inherits
a long interval of protection.

### A third fee with fewer excluded levels

The final cover uses $B=2^{17}N^{57}$, $M=2^{20}N^{57}$ and
$W=3000N^{50}$. Define $d(F)$ as the first length of a word whose
preimage has more than three members, or at most two with a common
neighbor in $E_M$. This includes the empty set. Charge on the level
$B-d(F)$ truncated below at zero. One letter can raise it by at most
one. The cap excludes cells with $d(F)\le W+20n$.

[Deadlines.lean](Deadlines.lean) uses the preceding identification
argument with the second mandatory cell. Any sufficiently fast
jointly mergeable set with $d(F)>4n$ is a short preimage of that
cell, giving $d(F)\ge B$. Indeed a common neighbor would provide
a short omission. Steering a point into the second cell supplies
price-$L$ coverage. A rising third fee must start at a triple.
Omitting one member leaves a jointly fast set which still survives
the short omissions, so that fee drops to zero.

To pay for the rise we need a vertex of high degree. Only $n+nD$
levels need be skipped for triples with all degrees below $D$ and
diameter at most $B+W$. Consider two such triples sharing a pair.
Until the earlier deadline, either both remaining states occur in
a word's image or neither does. Otherwise the smaller preimage has
at most two members, with a common neighbor supplied by the larger.

At a witnessing word for a triple, choose a pair accounting for
all preimages if there are at most two, or for at least three
otherwise. This is possible in the latter case by choosing two
inputs with the same image and a third input. Any other completion
of that pair with a later deadline must now differ in presence of
the remaining state. Thus either the deadline is the last one for
that pair, or the partition of states by presence on all images up
to this length strictly refines. There are at most $nD$ relevant
ordered pairs and at most $n$ strict refinements. See
[Presence.lean](Presence.lean), [DeadlinePairs.lean](DeadlinePairs.lean)
and [MixedLevels.lean](MixedLevels.lean).

This allows $D=N^{25}$, $b=512N^{40}$ and $L=2^{128N^{17}}$.
The same discount estimate gives $G\le2$ through $s$ letters.
[LastCover.lean](LastCover.lean) obtains a cell $F$ of price $P\ge L$
with $|p(F_w)-P|\le 6n^3$ throughout that interval.

### Why the short equation cannot persist

In dimension $m=n+1$ take the binary columns $(\mathbf 1_{F_w},1)$
for $|w|\le s$ and the coordinate vectors. Let $D_0=2^{32N}$ and
$J=N^{16}$. Maximize the absolute determinant of a frame of $m$
columns times the product of column weights. A test has weight
$D_0^j 2^{-\max(0,|w|-m)}$ and a coordinate vector has weight one.

With the factors $D_0^j$ removed, the optimal weighted volume lies
between one and $m^m$. For the lower bound one can shorten the
tests to length at most $m$ preserving nonsingularity by span
stabilization, then use integrality. The upper bound follows from
the determinant expansion. These bounds leave room for every
chosen test to extend by one letter. Moreover, some frame is optimal
at both $j$ and $j+1$ for $J\le j<2J$. Each forced change increases
the number of tests and divides the volume by at least $D_0^J$,
whereas $D_0^{J^2}>m^m$.
See [DiscountedFrames.lean](DiscountedFrames.lean).

By Cramer's rule at the lower scale, a vector of supremum norm at
most two has coefficient at most $2m$ times the column weight in
absolute value. At the higher scale a one-letter extension of a
test of old weight $a$ is within $2m/(D_0a)$ of the test span,
by dropping its coordinate-vector coefficients. The weights cancel,
so pulling a bounded vector in this span back one letter costs at
most $4m^3/D_0$ in supremum norm. Pullback is nonexpanding, so
these errors add along the word.
See [FrameApproximation.lean](FrameApproximation.lean).

Reset outside $F$ in at most $n^3+n$ letters. At the resulting column
$(0,1)$ the row $(p,-P)$ takes value $-P$. The approximation error
and the amplified short discrepancies together give absolute value
strictly below $P$, a contradiction. [ShortBalance.lean](ShortBalance.lean)
proves the general estimate. [FrameScales.lean](FrameScales.lean)
and [CoverContradiction.lean](CoverContradiction.lean) apply it here.

## The earlier quadratic bound

[Solution.lean](Solution.lean) proves

$$
T_4(A) \le (2/9+o(1))n^2.
$$

The error is uniform over all automata and alphabets. More precisely,
`four_rendezvous_finite` gives for each positive integer $k$ a constant
$C_k$ such that $18kT_4(A)\le(4k+5)n^2+C_k n$ for every $n\ge4$.
The constants grow very quickly. The improvement is asymptotic.

### Proof of the quadratic estimate

Work first in a strongly connected automaton. Let $E_t$ be the symmetric
graph of distinct pairs merging within $t$ letters and let $F_t$ be its
complement **including loops**. We use ordered edge counts.

Choose a short word $v$ attaining maximum corank $c$ among all words of
length at most $L$. Put $R=Qv$ and $m=|R|=n-c$. Geometric pigeonholing
gives a scale $L=O(n)$ such that no word of length at most $6L$ increases
the corank by more than $e$, a small fraction of $n$. All constants in
the linear time allowances may depend on the target accuracy.

#### Why use rectangles?

Suppose no four inputs meet through time $T$. After a shortest word
producing a triple, of length $j$, append $v$. When $j+|v|\le T$, write
$X_i\subseteq R$ for the outputs with at least $i$ preimages. We have

$$
|X_1|+|X_2|+|X_3|=n.
$$

At the remaining horizon, all pairs in $X_1\times X_3$ and in
$X_2\times X_2$ belong to $F$. Both rectangles are nonempty. At least
one has sum of side lengths at least $2n/3$. The choice of *two different*
sides allows a single triple to supply a large rectangle even when the
number of outputs with multiple inputs is small. See [Fibers.lean](Fibers.lean).

#### The slow degree estimate

Suppose $X,Y\subseteq R$ are nonempty and $X\times Y\subseteq F$.
After reducing the horizon by $O(n)$, every vertex in every short image
$Ru$ has at least $\min(m,|X|+|Y|)-o(n)$ neighbors in that image in $F$.
This extends the clique estimate of [Gu, §§4–5](https://doi.org/10.5281/zenodo.25196201)
to rectangles. The new ingredient is the following uncrossing argument.

1. With $q$ a large fixed integer, maximize
   $qn(a+b)+a^2+b^2$ over slow rectangles in $R$ with side sizes $a,b$.
   The maximum is nonincreasing with the horizon. Choose an interval
   where it drops very little. Every short return mapping $R$ into itself
   loses at most $e$ points on each side. Thus the translates of a maximizer
   at the end of the interval are near-maximizers at the start.
2. Suppose the maximum closed degree $D$ in $R$ falls short of both $m$
   and $|X|+|Y|$ by $8p$, where $p=\lfloor n/q\rfloor+1$.
   Ordering the maximizing sides so $a\le b$ gives
   $a+b\ge D+6p$, $a\ge6p$. If two translates of the smaller side
   intersect, the two larger sides lie in one closed neighborhood and
   must also intersect.
3. For such translates $U\times V,U'\times V'$, the rectangles
   $(U\cap U')\times(V\cup V')$ and $(U\cup U')\times(V\cap V')$
   are available. The sum of their scores increases by
   $2|U\setminus U'||U'\setminus U|+2|V\setminus V'||V'\setminus V|$.
   The score slack bounds this expression. With the choices in
   [Stability.lean](Stability.lean), any intersecting translates of the
   smaller side overlap in at least $a-2\lfloor n/q^2\rfloor$ points.
4. Intersection is now transitive on these translates. Short returns
   cannot merge different classes, since that would produce a large
   intersection while losing very few points. A transversal of the
   classes would therefore remain a transversal under all returns $uv$
   with $|u|\le n+1$. A linear equation counting hits in one class would
   extend to all words by stabilization of the orbit span. A reset word
   precludes two or more classes. See [Labels.lean](Labels.lean) and
   [Overlap.lean](Overlap.lean).
5. Every vertex of $R$ can be reached from the larger side by a short
   return. It therefore has at least $a-2\lfloor n/q^2\rfloor$ neighbors
   on the original smaller side. Counting from both sides gives
   $m(a-2\lfloor n/q^2\rfloor)\le aD$, contrary to the two margins above.
   Finally, steer a vertex of high degree to any prescribed point of
   $Ru$ along a word taking $R$ into $Ru$. At most $e$ neighbors are lost.
   See [Degree.lean](Degree.lean).

#### Counting and balancing

Below we suppress the linear time allowances and the arbitrarily small
quadratic errors. Write $t$ for the time left after the first triple and
the allowances. A slow distinct pair in the rectangle supplies at least
$2t$ ordered fast pairs appearing in images of $R$ by following a shortest
merging word. [PairBounds.lean](PairBounds.lean) gives two cases.

* If the sum of side lengths is below $m$, then $3c\le n$. Every state
  lies in a short image, so each has at least $2n/3$ slow neighbors.
  This gives $6t\le n^2$.
* Otherwise the fast graph within every short image has small maximum
  degree. Apply the [sparse reachable-pair count](../../Core/Automata/ReachablePairs/Bounds.lean)
  to obtain $2t\le c^2$. Here $3c\le2n$ since $v$ has no fiber of size four.

At this same corank the [low-corank](../../Core/Automata/ReachablePairs/NoTripleBound.lean) and [high-corank](../../Core/Automata/SubsetReset/HallPlateau.lean) triple estimates
give $2j\le c^2$ and either $j\le L$ or $4j+4c^2\le n^2$.
The first case of the pair count yields $j+t\le n^2/18+n^2/6$.
In the second, a short first triple costs only linear time and
$t\le 2n^2/9$. For a later first triple,
$2(j+t)\le\min(2c^2,n^2/2-c^2)\le n^2/3$.

[Balance.lean](Balance.lean) retains the finite errors, and
[Uniform.lean](Uniform.lean) chooses parameters uniformly. Finally, use
the sink component if it is large enough. A bounded sink can absorb four
chosen inputs and reset internally in linear time.
