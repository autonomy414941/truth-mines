# Subcubic synchronization with boundedly many permutation orbits and bounded letter fibers

For every fixed pair of integers $r,d$, the worst reset threshold is
$o(n^3)$ over synchronizing complete deterministic automata on $n$
states satisfying both of the following conditions.

* The permutation letters generate a group with at most $r$ orbits
  on points.
* For every letter $a$ and destination $y$, at most $d$ states map
  to $y$ under $a$.

[Reset.lean](Reset.lean) proves `TruthMines.OrbitReset.orbit_subcubic`.
For every positive integer $m$ there is $N(r,d,m)$ such that
$m\,\mathrm{rt}(A)\le n^3$ for all such automata with $n\ge N$.
There are no restrictions on the alphabet size, group diameter or
relative sizes of the orbits. The cutoff is existential, through
Dickson's lemma.

We use the [complete deterministic automaton model](../CernyCubicResetBound/AutomataAndCorank.lean).
[FewOrbits](Means.lean) asks for a coloring by $r$ colors in which
two states have the same color exactly when one can be taken to
the other by a word of injective letters. On a finite state set
these letters are permutations and positive words realize the group.
Unused colors are allowed. [BoundedFibers](Transport.lean) counts
predecessors for **one** letter at a time. Words can have arbitrarily
large fibers. In particular a reset word has a fiber of size $n$.

## External problem and scope

[Černý's conjecture, Conjecture 1 in Szykuła](https://arxiv.org/abs/2608.24245)
asks for $(n-1)^2$ in general. The result here improves the cubic
order for a class with multiple permutation orbits. The quadratic
conjecture and the general subcubic problem remain open.

* [Araújo, Cameron and Steinberg, Problem 12.37](https://arxiv.org/abs/1511.03184)
  singles out the transitive case. [Zhu](https://doi.org/10.4230/LIPIcs.FSTTCS.2024.34)
  obtains a quadratic bound under transitivity and defect at most
  one per letter. Defect counts states missing from the image.
  [The transitive subcubic theorem](../SubcubicSynchronization/README.md)
  allows arbitrary other letters when $r=1$. With several orbits,
  equal mass need no longer force equal cardinality, even for
  exactly invariant weights.
* [The bounded-cycle theorem](../BoundedCycleReset/README.md)
  applies if some letter has boundedly many cycles. Here **every**
  letter can have linearly many fixed points, and the defect can
  be linear even at $d=2$.

For example, take two rows of $2s$ states numbered from $0$ to $2s-1$.
Include each adjacent transposition within a row, two letters sending
the first state of one row to the first of the other (one direction
per letter, fixing all other states), and one letter sending odd indices
in both rows to the preceding even index while fixing even indices.
There are two permutation orbits and all fibers have size at most two.
The last letter misses half the states. Every letter fixes at least
half the states. Any pair from different rows can be merged by moving
both members to the first positions and using a crossing letter. Any
pair in one row can be moved to positions zero and one and then merged.
Thus the automaton synchronizes by successive pair mergers. Even words
of bounded length leave all but a bounded number of even positions fixed.

## Proof

Work first in a strongly connected automaton. Fix $k>0$. As in
[the transitive argument](../SubcubicSynchronization/README.md), a set
$S$ is slow if $n^2(|S|-|Su|)\le k|u|$ for every word $u$.
Ruling out slow sets of size at least $n/k$ gives
$k\,\mathrm{rt}(A)\le 2n^3$ by paying for each loss and then using
ordinary pair mergers at low rank.

Assume there is such a slow set. [Balance](../SubcubicSynchronization/Balanced.lean)
supplies a set $F$ of size at most $10k$, a nonnegative mass on states
and a positive target. At any prescribed constant accuracy, the mass
of the full preimage $Fv^{-1}$ is within that accuracy of the target
for **every** word up to a sufficiently small fixed fraction of $n^2$.
The target is between $1/2$ and $1000k+1/2$. Steering any state to
$F$ in at most $n$ steps bounds individual masses.

### From approximate balance to exact equations

Fix a size budget $b$ independent of $n$. For every preimage $I$ of
size at most $b$ attained in at most $n+r(n+1)$ letters, we can still
prepend short permutation words and retain the estimates.

1. [Grouping](Grouping.lean) and [Placement](Placement.lean) extend
   [support elimination](../SubcubicSynchronization/README.md) to
   intransitive actions. Between two scales with no intermediate
   subset orbit size, take a partition of the test with the fewest
   parts having small orbits. A union of two or more whole parts has
   large orbit by minimality. It suffices to track nonempty unions
   of whole parts. [Incidence counting](Means.lean) expresses the
   average of an additive cost as a sum of point-orbit means. Thus
   upper and lower bounds on short translates give the corresponding
   bounds on that sum with additive error $4^b$ for bounded costs,
   once $n$ is sufficiently large.
2. [Quantization](Quantization.lean) first scales the point masses by
   a large fixed factor and rounds down. The sum of orbit means on
   $I$ then differs from the rounded target $Z$ by at most
   $E=4^b+b+2$. Choose the scale so that $Z\ge 4(2b+2)^r E$.
3. [Simultaneous rounding](Rounding.lean) of the means divided by $Z$
   gives an integer multiplier $1\le j\le(2b+2)^r$ and nonnegative
   integer weights $h_i$ on colors, with rounding error at most
   $1/(2b+2)$ per color after multiplication. The total error on
   any test is strictly less than one. Hence
   $\sum_{x\in I} h_{o(x)}=j$ **exactly**, where $o(x)$ is the
   color of $x$.

### Why zeros in the weights cause no escape

[Transport](Transport.lean) pushes these weights forward by a letter
and averages the resulting mass over each orbit. This preserves the
equations at the cost of dividing the size budget by $d$ and reducing
the length budget by $n+1$. Indeed the inverse letter expands any
test by at most $d$. To average, first test permutation words of
length at most $n$. Stabilization of the linear span of variations
extends the exact equalities to all permutation words. One may now
average over the entire orbit of the test, regardless of diameter.

If some occupied color still has zero weight, strong connectivity
gives a letter taking a positive state to a zero state. Add the
transported solution to the current one and double the target.
This enlarges the positive support. After at most $r$ steps every
occupied color has positive weight.

### Bounding the preimages

A profile counts the points of a test in each color. Two profiles of
different total sizes that are comparable coordinatewise cannot
have equal cost under the positive weights. [Dickson's lemma](Antichain.lean)
gives $B\ge 10k$ depending only on $r,d,k$ such that a collection of
profiles with a size in $(a,da]$ for every integer $10k\le a\le B$
has a comparable pair of different sizes. The uniformity follows
by well-founded induction on downward closed sets of profiles,
with finitely many choices for the first profile.

Start with budget $b=d^r(dB)$, enlarging $d$ to a positive bound if
needed. After transport we have the exact equations up to size $dB$
and length $n$. If a word of length at most $n$ gives a preimage
larger than $B$, read it backwards from $F$. For every $a$ as above,
the first crossing of $a$ has size at most $da$. These crossings
give the forbidden pair. Consequently [all preimages](Profiles.lean)
through length $n$ satisfy the equations. Linear span extends them
to all words. A reset followed by a path outside $F$ gives the empty
preimage, contradicting the positive target.

[Connected.lean](Connected.lean) assembles the estimates.
[Sink.lean](Sink.lean) shows that the hypotheses pass to the sink
component, even if extra letters become permutations there. The
quadratic cost of entering the sink and the ordinary cubic bound on
a sink below the cutoff are absorbed in [Reset.lean](Reset.lean).

## Dense transfers without a bound on letter fibers

[DenseTransfer.lean](DenseTransfer.lean) proves
`TruthMines.OrbitReset.dense_orbit_subcubic`. Fix positive integers
`d` and `r`. There are at most `r` point orbits of the group generated
by the permutation letters. Draw an arc from orbit I to orbit J if some
letter maps I onto a set containing at least `1/d` of the **distinct
points of J**. The theorem assumes that every occupied orbit can reach
every other along at most `r` such arcs. The reset threshold of
synchronizing automata satisfying this condition is uniformly o(n³);
there is no bound on the size of a one-letter fiber or on the alphabet.
The occupancy requirement concerns distinct destinations, not the
number of transitions into J. Sparse connections remain outside this
theorem.

The small variational test gives a uniformly bounded short-fiber
contribution from one orbit: take a fixed-size subset of an oversized
fiber and apply short permutation placement to its scaled mass.
If fibers restricted to I are bounded by C and there is a dense
arc I to J, a fixed-size subset X of an oversized fiber in J can
be translated backwards by a short permutation word until more
than C points of X meet the image of I under the arc letter.
These points have distinct predecessors in I, contradicting the
bound at a slightly longer horizon. Iterate over the dense paths.
This yields an upper bound on all single-letter fibers **under the
slow-set hypothesis**, after which the bounded-fiber theorem above
applies with its own potentially smaller accuracy budget.

For example, take two linear rows of the same length, with adjacent
transpositions within each row. Include both letters copying an entire
row bijectively onto the other while fixing the receiving row, and a
letter collapsing an arbitrarily growing proper subset of one row to
one of its points. The automaton synchronizes: place the whole image
in that row, then position and merge pairs within it. The arc condition
holds with d=1, the largest letter fiber can grow, and each letter has
linearly many fixed points if the collapsed subset has size at most
half a row. Thus the hypotheses allow both unbounded fibers and no
letter with a bounded number of cycles. This example illustrates the
assumptions rather than a hard reset-threshold family.
