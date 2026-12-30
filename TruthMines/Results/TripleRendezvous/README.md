# Subquadratic triple rendezvous

Let $T_3(A)$ be the minimum length of a word that sends **some** three distinct
states of a synchronizing deterministic automaton $A$ to a common state. The
word, starting triple and target can all depend on the automaton.

[Solution.lean](Solution.lean) (specified in [Statement.lean](Statement.lean)) proves
`TruthMines.Results.TripleRendezvous.triple_rendezvous_subquadratic`. For every
synchronizing automaton on $n\ge 3$ states,

$$
T_3(A)^2\le 74^2 n^3 (1+\lfloor\log_2 n\rfloor).
$$

Thus $T_3(A)=O(n^{3/2}\sqrt{\log n})$. The bound is uniform over all
alphabets and does not assume strong connectivity. The Lean conclusion
exhibits a word and a state with at least three preimages in the
[total transition function model](../CernyCubicResetBound/AutomataAndCorank.lean).

[Szykuła, §2.5, Theorem 10 and Conjecture 11](https://arxiv.org/abs/2608.24245)
records a quadratic upper bound and asks for $O(kn)$ time to merge
some $k$ states. The argument here improves the order for $k=3$.
[Gonze and Jungers, Theorem 3.13](https://arxiv.org/abs/1410.4034)
give leading coefficient $(\sqrt{5}-1)/8$ in the strongly connected case.
The [earlier result below](#the-earlier-quadratic-bound) gives
$(1/12+o(1))n^2$. The new estimate has a large absolute constant.
[Zhang](https://arxiv.org/abs/2609.19173) constructs examples with
$T_3=\lfloor 4n/3\rfloor$. The conjectured linear upper bound remains open.

## Why a weighted cover helps

Assume first that $A$ is strongly connected. Suppose no word of length
at most $T$ has a fiber of size three or more. We shall use a graph
$E_B$ joining distinct states mergeable in at most $B$ letters, where
$B+2n\le T$. For a cell $F\subseteq Q$, let $t(F)$ be the shortest time
to map $F$ to a single state. Write $F_v$ for the preimage of $F$ under
$v$, so $(F_v)_u=F_{uv}$ and $t(F_v)\le t(F)+|v|$.

**Short avoidance.** [Avoidance.lean](../../Core/Automata/SubsetReset/Avoidance.lean) shows that each cell of
time at most $B$ can be avoided in at most $2n$ letters. In fact, a word
of length at most $n$ can place two inputs at any prescribed state $x$.
Use a noninjective letter, then steer its doubled output. Every neighbor
of $x$ in $E_{B+n}$ must be absent from that word's image, as in the
steering argument of Gonze and Jungers, Lemma 3.11.

Suppose $F$ cannot be avoided in $2n$ letters. For $|v|\le n$, the cell
$F_v$ has one or two elements. If it has just one, that element is isolated
in $E_{B+n}$, since otherwise prepending a word doubling a neighbor would
erase it. If it has two, they form an edge of $E_{B+n}$. Giving weight
two to isolated vertices and one to the others makes every such preimage
have weight two. Differences of translates of this weight vector through
time $n$ span the differences for all words
([Plateau.lean](Plateau.lean)). A reset into $F$ gives weight at least
$n>2$, a contradiction.

**Prices.** Pick positive integers $D,b,m$ satisfying

$$
n\le 2^m,\qquad b\ge n,\qquad Db\ge16n^2,\qquad
B\ge n+nD+b(m+7).
$$

For each integer $t\ge 0$, let $r(t)$ count the levels $0\le i<t$
after skipping $0,\ldots,n-1$ and every merging time of an edge of
$E_B$ incident to a vertex of degree less than $D$. This excludes at
most $n+nD$ levels. [PairPrices.lean](PairPrices.lean) sets

$$
f(t)=\min\{64n,(1+1/b)^{r(t)}-1\}.
$$

Thus $f$ vanishes through time $n$ and equals $64n$ from time $B$ on,
by $(1+1/b)^b\ge 2$. Charge a nonempty cell $F$ the price
$c(F)=64n+f(t(F))$, and charge the empty set zero.

[CellCovers.lean](CellCovers.lean) minimizes the total price of a cover
$C$ of $Q$ by nonempty cells of time at most $B$. Overlaps are allowed.
The singleton cover gives $|C|\le n$. For $B+|v|\le T$, every $F_v$
with $F\in C$ has size at most two. A pair of time greater than $B$
costs exactly as much as the two singletons that replace it. Consequently

$$
\sum_{F\in C}c(F_v)\ge\sum_{F\in C}c(F).
$$

**Charging positive increments.** Read $v$ from right to left, pulling
back every cell at each letter. Let $G(v)$ be the sum of all positive
price increments over the cells and steps. For $B+|uv|\le T$,

$$
\sum_{F\in C}[c(F_v)-c(F_{uv})]_+\le G(uv).
$$

Indeed the larger of each intermediate and final price is at most its
initial price plus all of its positive increments. Sum, then subtract the
final total price and use minimality. In particular short avoidance
gives some $|v|\le2n$ with $G(v)\ge64n$.

For each $y$ choose $u_y$ of length at most $n$ doubling $y$.
Suppose the price of $F_v$ increases by $s>0$ upon prepending a letter.
Then $F_v$ is a pair, both endpoints have degree at least $D$ in $E_B$,
and $bs\le1+f(t(F_v))$. This follows from the skipped levels and the
fact that its merging time can increase by at most one. For each
neighbor $y$ of one endpoint, $u_y$ misses that endpoint. Hence
$F_{u_yv}$ is merged by $u_y$ itself and its surcharge vanishes.
The price drops by at least $f(t(F_v))$ for at least $D$ choices of $y$.
Summing first over cells and then over these common prefixes gives
[PriceGrowth.lean](PriceGrowth.lean)'s key inequality for each letter $a$,

$$
Db\big(G(av)-G(v)\big)\le nD+\sum_{y\in Q}G(u_yv)
\qquad(B+|v|+n\le T).
$$

## Shortening the horizon

[Discount.lean](Discount.lean) takes $q=1+1/(2n)$, so $q^n\le2$,
and $R_j=(8+2^j)n$. If $T\ge B+(2m+10)n$, descending induction
from $j=2m+8$ to zero gives

$$
G(v)\le R_j(q^{|v|}-1)\qquad (|v|\le(j+2)n).
$$

Initially each letter contributes at most $128n^2\le R_{2m+8}/(2n)$.
For the induction step the bound at $j+1$ gives
$G(u_yv)\le4R_j q^{|v|}$. In the key inequality this yields

$$
G(av)-G(v)\le \frac{n}{b}+\frac{4nR_j q^{|v|}}{Db}
\le \frac{R_j}{2n}q^{|v|}.
$$

Sum this geometric series along the suffixes. At $j=0$ we obtain
$G(v)\le27n$ through length $2n$, contradicting the lower bound $64n$.

Finally take $m=1+\lfloor\log_2 n\rfloor$, the least positive $a$ with
$n\le a^2m$, and $b=na$, $D=16am$, $B=n+nD+b(m+7)$.
Then $B+(2m+10)n\le37nam$ and $a^2m\le4n$.
For a sink component of size at least three use the same parameters
$a,m$ and the smaller state count. For a smaller sink, steer three
states into it and synchronize it in at most $4n$ letters in total.

## The earlier quadratic bound

[Solution.lean](Solution.lean) proves
`TruthMines.Results.TripleRendezvous.triple_rendezvous`. Given any $\varepsilon>0$,
there is an $N$ such that every such automaton with $n\ge N$ states satisfies

$$T_3(A)\le (1/12+\varepsilon)n^2.$$

The theorem exhibits the conclusion as the existence of a word and a fiber
of size at least three. It uses the repository's [total transition function
model](../CernyCubicResetBound/AutomataAndCorank.lean). Neither strong
connectivity nor a bound on the alphabet is assumed. The finite version,
`triple_rendezvous_finite`, gives for each positive integer $k$ a constant
$C_k$ such that $12kT_3(A)\le (k+1)n^2+C_kn$ for all $n\ge 3$. The constants
grow very quickly. The improvement is asymptotic.

### Comparison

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

### Proof

Work first in a strongly connected automaton on $Q$. Suppose no triple has
met through time $T$. Write $E_t$ for the symmetric graph on distinct states
that can be merged in at most $t$ steps. Count edges with both orientations.
Let $D(L)$ be the maximum corank at length at most $L$, and fix a word $v$
attaining $d=D(L)$. Put $R=Qv$. There are exactly $d$ two-element fibers
of $v$, and every other nonempty fiber is a singleton.

#### The cost of the remaining deficiency levels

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

#### Projecting reachable edges onto fibers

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

[The shared reachable merge relation](../../Core/Automata/ReachablePairs/Basic.lean) counts only the edges $G$ of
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

#### Why there are few complementary edges

By [FiniteRelationCounting.lean](../../Core/Combinatorics/FiniteRelationCounting.lean), we can discard at most $4hn$ ordered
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
[FiniteRelationPacking.lean](../../Core/Combinatorics/FiniteRelationPacking.lean) bounds by $K=b^b$ the size of any family of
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

#### Balance and reduction

[The shared scale selection](../../Core/Automata/ReachablePairs/Scales.lean) chooses $h/n$ small first, then $b$ and $K$,
then $e/n$ sufficiently small in terms of these constants. With four times
(2) added to (1), the terms in $d^2$ cancel and the leading left side is
$12T$. The choice of scale costs only a uniform linear error for each
fixed precision.

Finally, if the sink component has at least three states, apply the result
there. Otherwise absorb three chosen states into it in at most $3n$ steps
and synchronize the component in at most one further step.
