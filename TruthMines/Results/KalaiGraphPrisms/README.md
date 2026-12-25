# Kalai’s face bound for graph prisms

For a finite simple graph $G=(V,E)$ on $n$ vertices, let

$$
A(G)=\{x\in[0,1]^V : x_i+x_j\le 1\text{ for }ij\in E\},
\qquad T(A)=\operatorname{conv}\bigl((\{1\}\times A)\cup(\{-1\}\times(-A))\bigr).
$$

[Solution.lean](Solution.lean) (claims in [Statement.lean](Statement.lean), proof in [Bound.lean](Bound.lean)) proves that $T(A(G))$ has at least $3^{n+1}$ nonempty faces.
It is centrally symmetric and has dimension $n+1$, since $A(G)$ contains zero and the
coordinate unit vectors. This proves [Kalai’s conjectured face bound](https://gilkalai.wordpress.com/2021/01/10/open-problem-session-of-huji-combsem-problem-5-gil-kalai-the-3%E1%B5%88-problem/)
for this family. For bipartite graphs it gives the bound for the Hansen polytope.
For graphs with odd cycles the edge relaxation can be strictly larger than the stable-set
polytope. The general Hansen case and the unrestricted conjecture remain outside the result.

| Lean theorem | Statement |
|---|---|
| `kalai_fractionalStable` | Face bound for the twisted prism over the edge relaxation of any finite simple graph |
| `kalai_hansen_bipartite` | Face bound for the twisted prism over the stable-set polytope of any finite bipartite graph |

The definitions follow [Freij, Henze, Schmitt and Ziegler, Definitions 2.1–2.3](https://arxiv.org/abs/1201.5790).
Their Theorem 4.6 covers Hansen polytopes of split graphs. The bipartite case includes
induced even cycles of arbitrarily large length, which admit no split partition.
Reflecting the coordinates of one color class identifies the bipartite base with an
order polytope of a poset of height at most two. [Chappell, Theorem 5.1](https://www.tojahech.com/twisted-polytopes.pdf)
establishes the two-level property for twisted prisms of order polytopes.

## Counting faces

The proof counts distinct subsets of the convex hull satisfying mathlib’s
`IsExposed` and `Set.Nonempty`. All polytope faces are exposed, and the zero
functional includes the whole prism. [Hull.lean](Hull.lean) gives a finite
generating set by threshold rounding coordinates together with their complements.
For bipartite graphs it also proves integrality by rounding after the reflection
above. Each exposed face is the convex hull of its maximizing generators, so
the face family is finite.

The input is an ordered pair of disjoint sets $S,C\subseteq V$ and one of three
choices. Each vertex can be in $S$, in $C$, or in neither. We describe how the
face determines this input.

For a coordinate or edge sum $r$, the prism satisfies $|2r(x)-t|\le 1$. Equality
at the positive bound requires $r=1$ on the top copy of the base and $r=0$ on
the bottom copy, using the original nonnegative coordinates on each copy.
Negative equality exchanges the roles. [Exposure.lean](Exposure.lean) builds
exposed faces by intersecting these equalities and, for caps, fixing the height.

On a set $S$, the standard equations fix every isolate of $G[S]$ to one and
every induced edge sum to one. The point that assigns one to isolates, one
half to the other vertices of $S$, and zero elsewhere satisfies the equations.
Every active coordinate can be positive, and setting it to zero from a positive
value destroys membership. Inactive coordinates can be decreased freely.
Outside $S$, neighbors of the isolates are **blocked**, meaning they are
forced to zero. Each remaining coordinate can individually be raised to one
half. Thus extra zero requirements on unblocked coordinates are detectable.
[Patterns.lean](Patterns.lean) and [Rows.lean](Rows.lean) formalize this recovery.

## The three choices

The first choice imposes the standard equations for $S$ upstairs and for $C$
downstairs. The other choices are a face and its negative. To construct the
face, let $N$ be the vertices in $C$ blocked by $S$.

* If $N$ is empty, take the upper cap, impose the standard equations for $S$,
  and set $C$ to zero.
* If $N$ is nonempty and $C$ is independent, remove from $S$ the set $R$ of
  isolates with a neighbor in $C$. Use active sets $P=S\setminus R$ and $T=C$.
* If $N$ is nonempty and independent but $C$ has an edge, take an endpoint
  in $N$ of an edge in $C$ if possible, otherwise any endpoint. Its nonempty
  neighborhood $R$ in $C$ avoids $N$. Use $P=S$ and $T=C\setminus R$.
* If $N$ contains an edge, move its endpoints from $C$ to $S$ and mark that edge
  in the top pattern as described below. Keep the bottom pattern standard.

In the two middle cases use standard equations on $P,T$ and force $R$ to zero
upstairs. Each vertex in $R$ has a neighbor isolated in $T$, so a negative
edge equality does this without restricting the bottom layer further.
The set $R$ is detectable upstairs. Some vertex in $T$ is blocked by $P$ exactly
in the third case. Hence we know which set to put $R$ back into.
[Assignment.lean](Assignment.lean) gives a common decoder for the four cases.

## Marking the moved edge

In the enlarged active set $Y$, each endpoint of the moved edge has a neighbor
whose only neighbors in $Y$ are among the two endpoints. Call a vertex a
center if it has degree at least two in $Y$ and a leaf neighbor there.

[Levels.lean](Levels.lean) sets chosen low vertices to $1/3$. Among the other
vertices, isolates get one, those with only low neighbors get $2/3$, and the
rest get $1/2$. In each use every low vertex has a neighbor at $2/3$. This
ensures every nonisolated vertex lies on a tight edge. Impose exactly the
tight edges of this witness, along with the isolate equations. The witness
shows that every omitted edge is slack somewhere on the face.

[Markers.lean](Markers.lean) uses two patterns.

* For edges joining two centers, reserve one edge for the pattern with all
  centers low. For each other such edge make all centers except its endpoints
  low. The tight edges between centers are respectively empty or just the
  specified edge. In each case at least one edge between centers is slack.
* If an endpoint is not a center, the endpoints share a degree-two neighbor.
  Make just the endpoints low. The two legs to that neighbor are tight and
  the base of the triangle is slack at the witness. These conditions force
  both endpoints of the base below one half. This recovers the marked edge
  and distinguishes it from the patterns with only centers low.

A missing universal edge equality identifies the marked layer. In the other
cases the extra zeros or the missing height layer identify the orientation.
Thus the three choices for all $3^n$ ordered pairs give distinct faces.
