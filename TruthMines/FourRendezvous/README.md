# A two-ninths bound for four-state rendezvous

Let $T_4(A)$ be the minimum length of a word taking some four distinct
states of a synchronizing deterministic automaton $A$ to a common state.
Both the four inputs and their destination are free. Write $n$ for the
number of states. [TwoNinths.lean](TwoNinths.lean) proves

$$
T_4(A) \le (2/9+o(1))n^2.
$$

The error is uniform over all automata and alphabets. More precisely,
`four_rendezvous_finite` gives for each positive integer $k$ a constant
$C_k$ such that $18kT_4(A)\le(4k+5)n^2+C_k n$ for every $n\ge4$.
The constants grow very quickly. The improvement is asymptotic.

## Comparison

[Su, *A rank-cut bound for the four-state rendezvous time*](https://arxiv.org/abs/2612.02493)
proves $T_4\le(81/242)n^2+3n+1$ for arbitrary finite alphabets. The leading
coefficient here is about 0.22222, down from about 0.33471.
[Szykuła, §2.5, Conjecture 11](https://doi.org/10.4204/EPTCS.451.3)
asks for a linear bound for each fixed subset size. In the strongly
connected binary case [Zhang, supplement §S1.6, Question S1.2](https://arxiv.org/abs/2609.19173v2)
asks whether the maximum for four inputs equals $2n+1$. Both questions
remain open.

## Proof guide

Work first in a strongly connected automaton. Let $E_t$ be the symmetric
graph of distinct pairs merging within $t$ letters and let $F_t$ be its
complement **including loops**. We use ordered edge counts.

Choose a short word $v$ attaining maximum corank $c$ among all words of
length at most $L$. Put $R=Qv$ and $m=|R|=n-c$. Geometric pigeonholing
gives a scale $L=O(n)$ such that no word of length at most $6L$ increases
the corank by more than $e$, a small fraction of $n$. All constants in
the linear time allowances may depend on the target accuracy.

### Why use rectangles?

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

### The slow degree estimate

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

### Counting and balancing

Below we suppress the linear time allowances and the arbitrarily small
quadratic errors. Write $t$ for the time left after the first triple and
the allowances. A slow distinct pair in the rectangle supplies at least
$2t$ ordered fast pairs appearing in images of $R$ by following a shortest
merging word. [PairBounds.lean](PairBounds.lean) gives two cases.

* If the sum of side lengths is below $m$, then $3c\le n$. Every state
  lies in a short image, so each has at least $2n/3$ slow neighbors.
  This gives $6t\le n^2$.
* Otherwise the fast graph within every short image has small maximum
  degree. Apply the [sparse reachable-pair count](../CompressWithAnother/Reachable.lean)
  to obtain $2t\le c^2$. Here $3c\le2n$ since $v$ has no fiber of size four.

At this same corank the [triple estimates](../TripleRendezvous/README.md)
give $2j\le c^2$ and either $j\le L$ or $4j+4c^2\le n^2$.
The first case of the pair count yields $j+t\le n^2/18+n^2/6$.
In the second, a short first triple costs only linear time and
$t\le 2n^2/9$. For a later first triple,
$2(j+t)\le\min(2c^2,n^2/2-c^2)\le n^2/3$.

[Balance.lean](Balance.lean) retains the finite errors, and
[Uniform.lean](Uniform.lean) chooses parameters uniformly. Finally, use
the sink component if it is large enough. A bounded sink can absorb four
chosen inputs and reset internally in linear time.
