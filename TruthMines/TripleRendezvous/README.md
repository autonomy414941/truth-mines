# A bound of $(1/12+o(1))n^2$ for triple rendezvous

Let $T_3(A)$ be the minimum length of a word that sends **some** three distinct
states of a synchronizing deterministic automaton $A$ to a common state. The
word, starting triple and target can all depend on the automaton.

[OneTwelfth.lean](OneTwelfth.lean) proves
`TruthMines.TripleRendezvous.triple_rendezvous`. Given any $\varepsilon>0$,
there is an $N$ such that every such automaton with $n\ge N$ states satisfies

$$T_3(A)\le (1/12+\varepsilon)n^2.$$

The theorem exhibits the conclusion as the existence of a word and a fiber
of size at least three. It uses the repository's [total transition function
model](../CernyCubicResetBound/AutomataAndCorank.lean). Neither strong
connectivity nor a bound on the alphabet is assumed. The finite version,
`triple_rendezvous_finite`, gives for each positive integer $k$ a constant
$C_k$ such that $12kT_3(A)\le (k+1)n^2+C_kn$ for all $n\ge 3$. The constants
grow very quickly. The improvement is asymptotic.

## Comparison

* [Gonze and Jungers, SIAM J. Discrete Math. 30 (2016)](https://doi.org/10.1137/15M1024603),
  [preprint, Definition 3.1 and Theorem 3.13](https://arxiv.org/abs/1410.4034),
  give the previous leading coefficient $(\sqrt{5}-1)/8\approx 0.154508$
  in the strongly connected case. The same sink reduction as below suffices
  for the general case.
* [Szykuła, *Synchronizing Automata: Open Problems*, §2.5](https://arxiv.org/abs/2608.24245)
  lists that bound as Theorem 10. This advances the $k=3$ case of Conjecture
  11 on the easiest $k$-subset. The conjectured linear bound for triples
  remains open. [Zhang](https://arxiv.org/abs/2609.19173) gives examples
  with $T_3=\lfloor 4n/3\rfloor$.
* The use of a bounded family of sets closed under letter images up to
  containment is inspired by [Gu, §6](https://doi.org/10.5281/zenodo.25196201)
  on the reset threshold. Here the sets record choices in two-element fibers.
  No reset-threshold estimate from that paper is assumed.

## Proof

Work first in a strongly connected automaton on $Q$. Suppose no triple has
met through time $T$. Write $E_t$ for the symmetric graph on distinct states
that can be merged in at most $t$ steps. Count edges with both orientations.
Let $D(L)$ be the maximum corank at length at most $L$, and fix a word $v$
attaining $d=D(L)$. Put $R=Qv$. There are exactly $d$ two-element fibers
of $v$, and every other nonempty fiber is a singleton.

### The cost of the remaining deficiency levels

[Deficiency.lean](Deficiency.lean) and [Plateau.lean](Plateau.lean) give a
discrete proof of the estimate from the synchronizing probability method of
Gonze and Jungers. For $t\le T$, maximize the total nonnegative mass on $Q$
subject to a cap of two on each vertex and on the sum at each edge of $E_t$.
By the fiber bound, this is equivalent to requiring that every pushforward by
a word of length at most $t$ have mass at most two at each vertex.

The optimum is $n+s_t$, where $s_t=\max_S(|S|-|N_t(S)|)$ is the Hall
deficiency. An extremizing set $S$ gives masses
$1+\mathbf{1}_S-\mathbf{1}_{N_t(S)}$. For the reverse inequality match a left
copy of $Q$ into a right copy with $s_t$ extra dummy vertices, using edges
of $E_t$ and all dummy edges. Give dummies mass zero. The sum of the matched
constraints and the caps at unmatched right vertices proves the upper bound.
Every matched constraint is tight at every optimum.

If $s_t=s_{t+r}$ and $t+r\le T$, pushing an optimizer at $t+r$ by any word
of length at most $r$ gives an optimizer at $t$. The differences from the
original optimizer span a space of dimension at most $(n-s_t)/2$. Indeed,
a varying coordinate has an opposite variation at its matched neighbor,
and together they have two units of unused capacity. Killing the first
coordinate kills both at a cost of at most one dimension. The dimension must
grow at every step up to $r$, since a stationary span would contain the
difference for a reset word, violating a tight equation. Hence
$2r\le n-s_t$. Summing over levels, starting with $n+s_L\le 2(n-d)$,
gives, for $L\le T$,

$$4T+4d^2\le n^2+4L+6n.\qquad (1)$$

### Projecting reachable edges onto fibers

Choose $P$ a large constant times $n$. Geometric pigeonholing gives $L$,
also at most a constant times $n$, with $L\ge 2P+n$ and
$D(2L+n+2P)\le d+r$ for a prescribed small fraction $r/n$ (rounded down).
Let $t=T-(2L+n+3P)$, treating negative values separately by a linear bound.
Write $m$ for the involution interchanging the two inputs in each double
fiber and fixing the singletons.

[ShortImages.lean](ShortImages.lean) proves that each $X=Ru$ for
$|u|\le 2P$ satisfies two bounds, with $e=2r$.

1. At most $e$ states have their entire fiber disjoint from $X$, by applying
   the corank bound to $vuv$.
2. Every $x\in X$ has at most $e$ neighbors in $X$ in $E_{t+P}$. Steer a
   doubled output of $v$ to an input of $vu$ that reaches $x$, by a word $b$
   of length at most $n$. Then $Qvbvu\subseteq X$ misses at most $r$
   points of $X$. Since $x$ is doubled in this smaller image, any edge from
   $x$ to another point of it would yield a triple by time $T$.

[ReachablePairs.lean](ReachablePairs.lean) counts only the edges $G$ of
$E_t$ whose endpoints lie together in some $Rw$, allowing **arbitrary**
length for $w$. A doubled output and another point of $R$ need more than
$t$ steps to meet. Following a shortest merger gives an edge of $G$ at
each distance from 1 to $t$, so $2t\le |G|$.

Project $(x,y)\in G$ to $(xv,yv)$. If $(x,m(y))$ is also in $G$, charge
this edge to a short $X$ containing $x$. Either that fiber is missed or
one of its members is an internal neighbor of $x$. This costs at most
$3en$ edges, and likewise at the other endpoint. This also accounts for
singleton fibers. The only other possible collision sends both endpoints
to their mates. Call the edges with $(m(x),m(y))\in G$ *complementary*.
[Projection.lean](Projection.lean) bounds the remaining edges by $d^2$,
one per ordered pair of double fibers.

### Why there are few complementary edges

By [EdgeCounts.lean](EdgeCounts.lean), we can discard at most $4hn$ ordered
complementary edges and retain an induced core $C$ of minimum complementary
degree $2h$. Choose $5e<h$. Say $X$ and $Y$ agree if there is no $x\in C$
with $x\in X$ and $m(x)\in Y$. [Agreement.lean](Agreement.lean) proves
that this is an equivalence relation on the short images. In fact, a single
disagreement forces at least $h$ reverse disagreements. Among the $2h$
core neighbors of $x$, outside the missed fibers and the internal neighbors
in the two sets, each $y$ must belong to $Y$ and have $m(y)\in X$.
An intermediate set agreeing with both would have to miss all these fibers.
Each such $y$ has at least $h$ neighbors in $X$ by the same argument.
Thus disagreement forces at least $h^2$ cross edges of $E_t$.

Choose $b$ with $bh^2\ge 4n^2$ and require $2b^2e\le n$.
[Packing.lean](Packing.lean) bounds by $K=b^b$ the size of any family of
short images pairwise separated by at least $h^2$ cross edges of $E_{t+P}$.
At each step retain the sets containing a common vertex of degree greater
than $n/b$ in the remaining ground set, then delete its neighbors. The
cross counts guarantee a choice retaining at least a $1/b$ fraction. Each
retained set loses at most $e$ points per step.

[Containers.lean](Containers.lean) compares words of length at most $P$
by agreement of their images after **every** common continuation of length
at most $P-i$. For $i=0$ there are at most $K$ classes, since disjoint
records force $h^2$ cross edges after some continuation, and these pull
back to distinct $E_{t+P}$ edges before the continuation. Fix representatives.
For each one, take the union of images of words of length at most $i$ with
its current record. These unions grow with $i$. For $P>Kn$ there is a step
where all are unchanged. Appending a letter at this step maps each nonempty
union into another, since one letter of the continuation budget was released.
Consequently every $Rw$ is contained in some union. Inside $C$ each such
union differs from a short member by at most $e$ points, since it never
contains opposite choices on a core fiber. Its internal edge count on $C$
is at most $3en$. Altogether,

$$2t\le |G|\le d^2+(6e+4h+3Ke)n.\qquad (2)$$

### Balance and reduction

[Balance.lean](Balance.lean) chooses $h/n$ small first, then $b$ and $K$,
then $e/n$ sufficiently small in terms of these constants. With four times
(2) added to (1), the terms in $d^2$ cancel and the leading left side is
$12T$. The choice of scale costs only a uniform linear error for each
fixed precision.

Finally, if the sink component has at least three states, apply the result
there. Otherwise absorb three chosen states into it in at most $3n$ steps
and synchronize the component in at most one further step.
