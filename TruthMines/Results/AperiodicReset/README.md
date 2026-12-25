# Reset thresholds of aperiodic automata

For every synchronizing complete deterministic automaton $A$ on $n$
states such that every cyclic point of every word is fixed by that word,

$$9\,\mathrm{rt}(A)\le 4n^2.$$

[Statement.lean](Statement.lean) states this as `Claim.aperiodic_reset_bound`, and [Solution.lean](Solution.lean) proves
`TruthMines.Results.AperiodicReset.aperiodic_reset_bound` (via [Bound.lean](Bound.lean)). It uses the project
[automaton model](../../Core/Automata/Basic.lean).
The hypothesis quantifies over every word, state and positive number of
iterations. There is no connectivity or alphabet size restriction.

## Comparison

[Trahtman, Theorem 10](https://dmtcs.episciences.org/articles/395/download)
gives $n(n-1)/2$ for the same class. [Volkov, B2](https://arxiv.org/abs/2508.15655)
lists this general bound and the linear lower bound $n+\lfloor n/2\rfloor-2$.
The new estimate improves the leading coefficient from $1/2$ to $4/9$
and gives a strictly smaller real upper bound for $n>9$.

[Trahtman 2008, Lemma 9 and Theorem 4](https://u.cs.biu.ac.il/~trakhta/jcst08.pdf#page=5)
also gives $(n-1)^2/2$ for $n>2$. The new real bound improves on this
for $n\ge18$. Lemma 9 already uses letter powers to collapse occupied
edges and allows a charge of $i$ at $i$ holes. Here we retain a fixed
cap on the cost of each such collapse and use the resulting independent
set to bound all subsequent exit distances.

The improvement comes from the states outside the sink component.
[Volkov, Theorem 1](https://doi.org/10.1016/j.tcs.2009.03.021) already gives
$\lfloor n(n+1)/6\rfloor$ in the strongly connected case. The $n-1$
conjecture for that case remains open.

## Absorbing the transient states

Let $U$ be the $r$ states outside the sink component. They can all reach
the component, which they cannot leave. Keep only the distinct occupied
points in $U$. Call an unoccupied point in $U$ a hole. This part of the
proof needs only that **each letter** has no nontrivial cycle.

1. Let $m$ be the maximum number of points of $U$ moved by any letter.
   After $m$ copies of any letter $a$, every trajectory still in $U$
   is at a fixed point of $a$. Otherwise it would visit $m+1$ distinct
   moved points. For a letter attaining the maximum, this opens at least
   $m$ holes. See [Powers](Powers.lean).
2. As long as two distinct occupied points are joined by an edge
   $x\to xa$, use $a^m$. Their trajectories coalesce or leave $U$.
   At termination the occupied set $X$ is independent after discarding
   loops. Write $h=r-|X|$. The total cost so far is at most
   $m(1+h-m)\le (h+1)^2/4$. See [Packing](Packing.lean).
3. From now on, send a nearest occupied point into the sink component.
   With $j$ holes this costs at most $j+1$, since a shortest exit path
   visits no other occupied point. There is a second bound $2h+1$
   valid throughout this phase. Pair off the successive vertices of a
   shortest path before the exit. Every pair contains a point outside
   the **original** independent set $X$, and the vertices are distinct.
   See [Routes](Routes.lean).

Writing $z=\max(0,r-2h-1)$ and $a$ for the total length, we obtain

$$
\begin{aligned}
4a &\le (h+1)^2 + 4\sum_{j=h}^{r-1}\min(j+1,2h+1)\\
   &= 2r(r+1)+1-h^2-2z(z+1).
\end{aligned}
$$

The inequality $2(2h+z)^2\le 9h^2+18z^2$ follows by squaring $h-4z$.
Since $r\le 2h+z+1$, this gives $36a\le16r^2+22r+9$.
[Cost](Cost.lean) proves the estimate by telescoping the capped charges.

## Checking the strongly connected part

For completeness the proof derives the sufficient auxiliary estimate
$8b+6\le3k^2+3k$ for a strongly connected aperiodic automaton on $k$
states, using a version of the invariant order argument in Volkov.
Here $b$ is the length of the constructed reset word.

* Choose a distinct ordered pair $(p,q)$ in a terminal component of
  the graph of distinct pairs. Among words separating $p,q$, take $v$
  of least rank. Every surviving pair in their orbit maps under $v$
  to the same ordered pair $(pv,qv)$. Indeed, take $t$ returning
  $(pv,qv)$ to $(p,q)$. If $pwv\ne qwv$, then $vtwv$ still separates
  $p,q$. Hence $twv$ permutes the image of $v$ and by aperiodicity
  fixes it pointwise.
* The cut given by the preimage of $qv$ under $v$ is monotone on the
  surviving edges, and its pullbacks separate the endpoints of every
  such edge. Inclusion of the sets of satisfied tests gives a preorder.
  Counting predecessors gives a strictly increasing height along edges.
  See [Orientation](Orientation.lean).
* Pass to the [quotient by weak components](Components.lean) and use
  induction to send all states into a single component. If there is a
  singleton component, reach one by a shortest path. Otherwise move to
  a smallest component and orient it so at most half its points are
  sources. Every image with at least two points has no isolated vertex.
  A source lifts to a source by minimizing height in its fiber. Sending
  one of the $i$ current sources to a global maximum costs at most $k-i$
  and removes at least one source or finishes the reset.
  [Sources](Sources.lean), [Linked](Linked.lean) and
  [BlockCost](BlockCost.lean) give the accounting for [Core](Core.lean).

Finally $r+k=n$ and $k\ge1$. Combining the bounds gives
$72(a+b)\le32n^2$, using $5k^2+36\ge27k$ for positive integers $k$.
