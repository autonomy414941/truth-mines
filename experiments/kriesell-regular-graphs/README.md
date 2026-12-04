# Kriesell's conjecture for cubic and 4-regular graphs, and atoms of regular 1-tough graphs

Kriesell's conjecture says that every minimally 1-tough graph has a vertex of degree 2.
This directory proves it for regular graphs of degree at most 4 with at least three
vertices: no cubic graph and no 4-regular graph is minimally 1-tough. The proof rests on a
theorem about *atoms* of regular 1-tough graphs, which also restricts the shape of any
regular counterexample of higher degree. A computer search with a test that looks at one
side of a small edge cut shows that a 5-regular counterexample has at least 28 vertices and
a 6-regular one at least 27.

The conjecture itself stays open, also for regular graphs of degree 5 or more. See
[Limits](#limits).

## Definitions

All graphs are finite and simple and have at least one vertex. For a vertex set `S`,
`c(G - S)` is the number of components of `G - S`. A graph `G` is *1-tough* if
`c(G - S) <= |S|` for every `S` with `c(G - S) >= 2`. An edge `e` of a 1-tough graph is
*critical* if `G - e` is not 1-tough, and `G` is *minimally 1-tough* if it is 1-tough and
every edge is critical.
This is the convention of `TruthMines/KriesellMinimallyTough/Defs.lean` (`IsUnitTough`,
`IsMinimallyUnitTough`). The papers define a minimally 1-tough graph as a graph of toughness
exactly 1 in which every edge deletion lowers the toughness. Such a graph is 1-tough and all
its edges are critical, so a graph that is not minimally 1-tough in the sense used here is
not minimally 1-tough in the sense of the papers either. In the sense used here the complete
graphs with one and with two vertices are minimally 1-tough. They have no vertex of degree
2, so the statements about Kriesell's conjecture below ask for at least three vertices.

For a vertex set `X`, `d(X)` is the number of edges with exactly one end in `X`, and
`e(X, Y)` is the number of edges between disjoint sets `X` and `Y`.

Let `G` be `r`-regular. A *small set* is a nonempty proper vertex set `X` with `d(X) < r`.
An *atom* is a small set none of whose nonempty proper subsets is small; so every nonempty
proper subset `X` of an atom has `d(X) >= r`. Every small set contains an atom. The
*attachment vertices* of an atom are its vertices with a neighbour outside it, and its
*boundary edges* are the `d(A)` edges leaving it.

### Sides and patterns

These notions describe one side of a cut without the rest of the graph. They are used only
in Proposition G and Corollary 7.

Fix `r`. A *side* is a graph `A` in which every vertex has degree at most `r`. A vertex `v`
of `A` carries `r - deg(v)` *ports*. Let `k` be the number of ports, and number them
`1, ..., k`. The side is an *atom side* if `0 < k < r` and every nonempty proper vertex
subset `X` of `A` has `e(X, A - X) + p(X) >= r`, where `p(X)` is the number of ports at
vertices of `X`. If `A` is an atom of a connected `r`-regular graph `G`, then `G[A]` is an
atom side: the ports are the boundary edges of `A`, each at its end in `A`, and
`e(X, A - X) + p(X)` is `d(X)`.

A *pattern* on `k` ports marks some ports as *deleted* and partitions the other ports into
*blocks*. Let `A'` be a side or a side with one edge removed, with the ports of the side,
and let `Z` be a set of its vertices. The pattern `pat(Z)` deletes the ports at vertices of
`Z` and puts two other ports into the same block when their vertices lie in the same
component of `A' - Z`. The *value* of `Z` is `val(Z) = q - |Z|`, where `q` is the number of
components of `A' - Z` without a port.

For two patterns `P` and `K` on the same ports, `join(P, K)` is the number of components of
the following graph. Its vertices are the blocks of `P` and the blocks of `K`, taken as
different objects. For every port that is deleted in neither pattern, the block of the port
in `P` is joined to the block of the port in `K`.

Let `A` be an atom side and `K` a pattern. Then `F(K)` is the maximum of
`val(Z) + join(pat(Z), K)` over all vertex sets `Z` of `A`, the empty set and the whole
vertex set included. For an edge `xy` of `A`, `F_xy(K)` is the maximum of
`val(Z) + join(pat(Z), K)`, with `val` and `pat` taken in `A - xy`, over all vertex sets `Z`
that contain neither `x` nor `y` and for which `x` and `y` lie in different components of
`(A - xy) - Z`. If there is no such `Z`, `F_xy(K)` is minus infinity.

The edge `xy` *passes the side test* if one of the following holds.

1. Some pattern `K` has `F_xy(K) > F(K)`.
2. Some pattern `K` without deleted ports has `F_xy(K) >= 1` and
   `val(Z) + join(pat(Z), K) <= 0` for every nonempty vertex set `Z` of `A`.

## Results

Throughout, `r >= 3` and `G` is an `r`-regular 1-tough graph.

**Theorem A (atom theorem).** Let `A` be an atom, and let `xy` be an edge with both ends in
`A` such that at most one vertex of `A` other than `x` and `y` is an attachment vertex. Then
`G - xy` is 1-tough.

**Theorem B (no small set).** If `G` has no small set, then `G - e` is 1-tough for every
edge `e`. (This needs only that `G` is `r`-regular with `r >= 3`; 1-toughness of `G`
follows.)

**Theorem 1.** If no vertex set `X` satisfies `2 < d(X) < r`, then `G` has an edge `e` such
that `G - e` is 1-tough. So `G` is not minimally 1-tough.

**Corollary 2.** No cubic graph is minimally 1-tough.
For `r = 3` no integer lies strictly between 2 and 3.

**Corollary 3.** No 4-regular graph is minimally 1-tough.
In a 4-regular graph `d(X) = 4|X| - 2 e(X)` is even, so `d(X) = 3` never happens.

**Corollary 4.** Kriesell's conjecture holds for regular graphs of degree at most 4: a
regular minimally 1-tough graph of degree at most 4 with at least three vertices has degree 2.
A regular graph of degree 0 or 1 with at least three vertices is disconnected, hence not
1-tough.

**Proposition C (witnesses of critical edges inside atoms).** Let `xy` be a critical edge
with both ends in an atom `A`, and let `S` be a vertex set such that `(G - xy) - S` has at
least two components and more than `|S|`. Let `t` be the number of boundary edges of `A`
whose end in `A` lies in `S`. Then one of the following holds.

1. `S` contains at least two attachment vertices of `A`. The components `C` of
   `(G - xy) - S` that lie outside `A` satisfy `sum of (r - d(C)) >= r - d(A) + t - 2`,
   which is positive. So one of them is a small set, and it contains an atom other than `A`.
2. `S` is a subset of `A` without attachment vertices, `G - A` is disconnected, `A` has at
   least four attachment vertices, and `d(A) >= r - 2`.

Both alternatives occur. In the cubic graph made of two copies of `K_4` minus an edge joined
by two edges, the middle edge of a copy is critical through the set of its two attachment
vertices. For the second alternative there is a 6-regular graph on 29 vertices, described in
`test_verify_atom_theorem.py`, with an atom of four boundary edges and four attachment
vertices whose removal leaves two components; one of its inside edges is critical through a
single vertex of the atom. In a variant of this graph, in the same test file, the critical
edge joins two of the four attachment vertices. So Theorem A does not hold for edges that
leave two attachment vertices aside, even when both ends of the edge are attachment
vertices.

**Proposition F (two atoms).** If `A` and `V - A` are both atoms and `d(A) >= 3`, then no
edge with both ends in `A` is critical.

**Corollary 6 (local test).** Let `A` be an atom such that `G - A` is connected or `A` has at
most three attachment vertices, and let `xy` be a critical edge with both ends in `A`. Then
there is a set `S_A` of vertices of `A` other than `x` and `y` that contains `j >= 2`
attachment vertices and such that `(G[A] - xy) - S_A` has at least `|S_A| + 2 - j`
components.

**Lemma D.** If `G` has a small set, it has an atom `A` such that `G - A` is connected.

**Lemma E.** A vertex of an atom `A` has at most `d(A) / 2` neighbours outside `A`. So an
atom has at least two attachment vertices, and an atom with three boundary edges has three.

**Corollary 5 (shape of a regular counterexample).** Let `G` be a regular minimally 1-tough
graph of degree `r >= 3`. Then `r >= 5` and `G` has an atom. Every atom `A` has at least
three boundary edges, its complement `V - A` is not an atom, and for every edge `xy` inside
`A` at least two attachment vertices of `A` are different from `x` and `y`. In particular
every atom has at least three attachment vertices, and if it has exactly three, no two of
them are adjacent. For `r = 6` every atom has exactly four boundary edges.

**Proposition G (side test).** Let `xy` be a critical edge with both ends in an atom `A`.
Then `xy` passes the side test in the atom side `G[A]`. The test depends only on the graph
`G[A]`, on `r` and on the vertices at which the boundary edges start, and not on the rest
of `G`.

**Corollary 7 (order of a counterexample of degree 5 or 6, computer-assisted).** No atom
side with at most 12 vertices and with three or four ports for `r = 5`, or with four ports
for `r = 6`, has all its edges passing the side test. So every atom of a minimally 1-tough
5-regular or 6-regular graph has at least 13 vertices, a minimally 1-tough 5-regular graph
has at least 28 vertices, and a minimally 1-tough 6-regular graph has at least 27 vertices.
The first sentence is the result of the computation described in
[Checks](#checks); it is not proved by hand and not formalized in Lean.

## Proofs

**Lemma 0.** Every nonempty proper vertex set `X` has `d(X) >= 2`.

*Proof.* If `d(X) = 0`, then `G` is disconnected and `S = {}` breaks 1-toughness. If
`d(X) = 1`, let `xy` be the edge leaving `X`, with `x` in `X`. The vertex `x` has `r >= 3`
neighbours and only `y` is outside `X`, so `X - x` is not empty. In `G - x` no edge joins
`X - x` to the complement of `X`, so `G - x` has at least two components, more than
`|{x}|`. ∎

### Proof of Theorem A

Let `B = V - A`, `k = d(A)`, and let `T` be the set of attachment vertices of `A`. By
Lemma 0, `k >= 2`, so `B` and `T` are not empty. Put `H = G - xy`. Suppose that some vertex
set `S` has `w = c(H - S) >= 2` and `w > |S|`.

**Reduction.** The vertices `x` and `y` are outside `S` and lie in different components of
`H - S`. Otherwise `H - S` and `G - S` have the same components, and `w <= |S|` because `G`
is 1-tough. So `xy` is the only edge of `G` that joins two different components of `H - S`.

Put `S_A = S ∩ A`, `S_B = S ∩ B` and `T_S = T ∩ S`. By the hypothesis on `xy`,
`|T| <= 3` and `|T_S| <= 1`. A component of `H - S` is of *type A* if it meets `A` and of
*type B* if it lies in `B`. The *piece* of a type A component `C` is `C ∩ A`. Let `m` be the
number of type A components and `b` the number of type B components, so `w = m + b`. Let `t`
be the number of boundary edges of `A` whose end in `A` lies in `S`.

**Step 0.** `S_A` is not empty. Suppose it is empty, and let `P` be the piece of the
component of `x`. Then `y` is in `A - P`, and `A - P` is a union of pieces, so `xy` is the
only edge between `P` and `A - P`. Hence `d(P) + d(A - P) = k + 2 <= r + 1 < 2r`. But `P`
and `A - P` are nonempty proper subsets of the atom `A`, so each has `d >= r`.

**Step 1.** `r m <= r |S_A| + k + 2 - 2t`. The set `A - S_A` is the disjoint union of the
`m` pieces. By Step 0 every piece is a nonempty proper subset of `A`, so `d(P) >= r`. The
only edge between two pieces is `xy`, so the sum of `d(P)` over the pieces is
`d(A - S_A) + 2`. An edge leaving `A - S_A` ends in `B` or in `S_A`. There are `k - t` of
the first kind. There are at most `r |S_A| - t` of the second kind, because the vertices of
`S_A` have degree `r` and `t` of their edges go to `B`. So
`r m <= d(A - S_A) + 2 <= r |S_A| + k - 2t + 2`.

Two consequences. Since `k + 2 <= r + 1 < 2r`, always `m <= |S_A| + 1`. If `T_S` is not
empty, then `t >= 1` and `k + 2 - 2t <= k < r`, so `m <= |S_A|`.

**Step 2.** If `b >= 1`, then `b + 1 <= |S_B| + |T_S|`. Let `C` be a type B component. A
neighbour in `G` of a vertex of `C` lies in `C` or in `S`, because the edge is not `xy`. If
it lies in `S ∩ A`, it is an attachment vertex, so it lies in `T_S`. Hence `C` is a
component of `G - (S_B ∪ T_S)`. The vertex `x` is a vertex of `G - (S_B ∪ T_S)` outside all
type B components. So `c(G - (S_B ∪ T_S)) >= b + 1 >= 2`, and 1-toughness of `G` gives
`b + 1 <= |S_B| + |T_S|`.

**Step 3.** If `T_S` and `S_B` are empty and `B ∪ T` lies in one component `C_0` of
`H - S`, then `m <= |S_A|`. Let `R` be the piece of `C_0`, so `T` lies in `R`. Put
`W = A - R`. Then `W` contains `S_A`, which is not empty by Step 0, and misses `T`. So `W`
is a nonempty proper subset of `A` and `d(W) >= r`. No boundary edge
of `A` starts in `W`, so every edge leaving `W` ends in `R`. Such an edge starts in `S_A`,
or it is `xy`. Hence `e(S_A, R) >= r - a_R`, where `a_R = 1` if `xy` joins `R` to another
piece and `a_R = 0` otherwise. Let `P` be a piece other than `R`. It has `d(P) >= r` and no
attachment vertex, so every edge leaving `P` ends in `S_A` or is `xy`. Hence
`e(P, S_A) >= r - a_P`, where `a_P = 1` if `P` contains `x` or `y` and `a_P = 0` otherwise.
The numbers `a_R` and `a_P` add up to at most 2. Counting the edges at the vertices of
`S_A` gives `r |S_A| >= e(S_A, R) + sum of e(P, S_A) >= r m - 2`, and `r >= 3` gives
`m <= |S_A|`.

**Step 4.** If `T_S` and `S_B` are empty, and `G - A` is connected or `|T| <= 3`, then
`B ∪ T` lies in one component of `H - S`. Let `D` be a component of `G - A` and `N(D)` the
set of attachment vertices with a neighbour in `D`. All neighbours of `D` outside `D` are in
`N(D)`, so `D` is a component of `G - N(D)`. Suppose `|N(D)| <= 1`. An atom has more than
one vertex, so some vertex of `A` is outside `N(D)`, and `G - N(D)` has at least two
components, more than `|N(D)|`. Hence `|N(D)| >= 2`. No vertex of `D ∪ N(D)` is in `S`, and the
edges between `D` and `N(D)` are boundary edges, not `xy`. So `D ∪ N(D)` lies in one
component of `H - S`. If `G - A` is connected, `D = B` and `N(D) = T`. If `|T| <= 3`, any
two of the sets `N(D)` have a common vertex, so all sets `D ∪ N(D)` lie in the same
component, and every attachment vertex belongs to one of them.

**The count.** `w = m + b`.

| case | bound on `w` |
| :--- | :--- |
| `T_S` empty, `b >= 1` | `(|S_A| + 1) + (|S_B| - 1) = |S|` by Steps 1 and 2 |
| `T_S` empty, `b = 0`, `S_B` not empty | `|S_A| + 1 <= |S|` by Step 1 |
| `T_S` empty, `b = 0`, `S_B` empty | `|S_A| = |S|` by Steps 3 and 4 |
| `|T_S| = 1` | `|S_A| + |S_B| = |S|` by Step 1, and by Step 2 or `b = 0` |

In every case `w <= |S|`, a contradiction. ∎

### Proof of Theorem B

Let `e = xy` and suppose `c((G - e) - S) = w > |S|` with `w >= 2`. Every component `K` of
`(G - e) - S` is a nonempty proper vertex set, so `d(K) >= r`. If `S` is empty, the only
edge leaving `K` can be `e`, so `d(K) <= 1`. So `S` is not empty. Every edge leaving `K`
ends in `S`, except `e` when it joins `K` to another component. So the sum of `e(K, S)`
over the components is at least `r w - 2`, and it is at most `r |S|`. With `r >= 3` this
gives `w <= |S|`. The same count without `e` shows that `G` is 1-tough. ∎

### Proof of Proposition C

The Reduction and Steps 0, 1, 2 and 3 use only that `A` is an atom, and Step 4 states its
own hypothesis.

Suppose `|T_S| <= 1`. The count leaves only one case without a contradiction: `T_S` empty,
`b = 0`, `S_B` empty and `m = |S_A| + 1`. Then `S` is a subset of `A` without attachment
vertices. Step 1 with `t = 0` gives `r <= k + 2`. By Step 3, `B ∪ T` does not lie in one
component of `H - S`. By Step 4, `G - A` is disconnected and `|T| >= 4`. This is the second
alternative.

Suppose `|T_S| >= 2`. Every edge leaving a type B component ends in `S_B` or in `T_S`, as
in Step 2. At most `r |S_B|` edges start in `S_B`, and exactly `t` edges join `T_S` to `B`.
So the sum of `d(C)` over the type B components is at most `r |S_B| + t`. From
`m + b = w >= |S| + 1` and Step 1,
`r b >= r |S| + r - r m >= r |S_B| + r - k - 2 + 2t`. Hence the sum of `r - d(C)` over the
type B components is at least `r - k + t - 2`. Each attachment vertex in `S` is the end of a
boundary edge, so `t >= 2`, and `k < r`. So the sum is positive, and some type B component
`C` has `d(C) < r`. It is a small set inside `B`, and it contains an atom, which is disjoint
from `A`. ∎

### Proof of Proposition F

Suppose `xy` is a critical edge inside `A`, with `S` as in Proposition C. The atom `B = V - A`
induces a connected graph (see the proof of Lemma D), so the second alternative of
Proposition C is excluded. In the first alternative some type B component `C` is a small
set. It is a subset of the atom `B`, so `C = B`. Then `S_B` is empty, `B` is the only type B
component, and all attachment vertices of `A` are in `S`, so `t = k`. The inequality of
Proposition C reads `r - k >= r - k + k - 2`, that is, `k <= 2`. ∎

### Proof of Corollary 6

Take `S` as in Proposition C and put `S_A = S ∩ A` and `j = |T_S|`. The second alternative
of Proposition C is excluded by the hypothesis, so `j >= 2`. Step 2 gives
`b <= |S_B| + j - 1`, also when `b = 0`. With `m + b = w >= |S| + 1` this gives
`m >= |S_A| + 2 - j`. Every piece is a union of components of `(G[A] - xy) - S_A`, so that
graph has at least `m` components. ∎

### Proof of Proposition G

Let `B = V - A`, and let the boundary edges of `A` be `a_i b_i` with `a_i` in `A` and `b_i`
in `B`, for `i = 1, ..., k`. For a set `Y` of vertices of `B` define `pat_B(Y)` and
`val_B(Y)` as for `A`, with the vertices `b_i` in place of the vertices `a_i`.

*Gluing.* Let `A'` be `G[A]` or `G[A] - xy`, let `G'` be `G` or `G - xy` accordingly, and
let `S` be a vertex set with `Z = S ∩ A` and `Y = S ∩ B`. A component of `G' - S` that
contains no end of a boundary edge is a component of `A' - Z` without a port or a component
of `G[B] - Y` without a vertex `b_i`. The other components of `G' - S` are unions of
components of `A' - Z` that contain a port and of components of `G[B] - Y` that contain a
vertex `b_i`. Two of these are joined by the boundary edge `a_i b_i` when neither end is in
`S`, and in no other way. So their number is `join(pat(Z), pat_B(Y))`, and

`c(G' - S) - |S| = val(Z) + val_B(Y) + join(pat(Z), pat_B(Y))`.

*The test.* By the Reduction in the proof of Theorem A there is a set `S` that contains
neither `x` nor `y`, such that `x` and `y` lie in different components of `(G - xy) - S`
and `c((G - xy) - S) - |S| >= 1`. Put `Z = S ∩ A`, `Y = S ∩ B` and `K = pat_B(Y)`. The
vertices `x` and `y` lie in different components of `(G[A] - xy) - Z`, so `Z` is one of the
sets in the definition of `F_xy`, and gluing gives `F_xy(K) >= 1 - val_B(Y)`.

Since `G` is 1-tough, `c(G - S') <= |S'|` for every nonempty vertex set `S'`.

Suppose `Y` is not empty. For every vertex set `Z'` of `A` the set `Z' ∪ Y` is nonempty, so
gluing gives `val(Z') + join(pat(Z'), K) <= -val_B(Y)`. Hence `F(K) <= -val_B(Y)` and
`F_xy(K) >= 1 + F(K)`. This is the first alternative of the test.

Suppose `Y` is empty. Then `K` has no deleted port. Every component of `G[B]` contains a
vertex `b_i`, because `G` is connected, so `val_B(Y) = 0`. For every nonempty vertex set
`Z'` of `A`, gluing gives `val(Z') + join(pat(Z'), K) <= 0`, and `F_xy(K) >= 1`. This is the
second alternative. ∎

The proof uses only that `G` is 1-tough. It does not use that `G` is regular or that `A` is
an atom, so the same statement holds for every nonempty proper vertex set `A` of a 1-tough
graph, with the edges leaving `A` as ports.

*The empty set.* An atom side is connected and has no bridge. Otherwise a component, or one
side of a bridge, would be a nonempty proper vertex set `X` with `e(X, A - X) <= 1`, so
`p(X) >= r - 1` and `p(A - X) >= r - 1`, and `k >= 2r - 2 >= r`. So in an atom side the empty
set is never one of the sets `Z` in the definition of `F_xy`, and for the empty set in the
definition of `F` the value is 0 and the pattern has one block.

### Proof of Corollary 7

*The search.* Let `A` be an atom side with `a` vertices and `k` ports. A side with one
vertex has `r` ports, so `a >= 2`. The side `A` is connected, as shown at the end of the
proof of Proposition G, and it has `(r a - k) / 2` edges. For a vertex `v` the set
`X = A - v` gives `deg(v) + k - (r - deg(v)) >= r`, so `deg(v) >= r - k / 2`. So `A` is one
of the candidates of `run_side_checks.sh`. For `r = 5` the number `a` is odd when `k = 3`
and even when `k = 4`. A graph on `a` vertices has at most `a (a - 1) / 2` edges, which
excludes `a <= 5` for `r = 5` and `a <= 6` for `r = 6` with four ports. The computation
runs over all candidates with at most 12 vertices that remain, and finds no atom side all
of whose edges pass. This is the first sentence.

*The bounds.* Let `G` be minimally 1-tough and `r`-regular with `r = 5` or `r = 6`, and let
`A` be an atom with `k = d(A)` boundary edges. By Corollary 5, `k` is 3 or 4 for `r = 5` and
`k = 4` for `r = 6`. The graph `G[A]` is an atom side with `k` ports. Every edge inside `A`
is critical, so by Proposition G all edges of `G[A]` pass the side test. Hence `A` has at
least 13 vertices.

By Corollary 5, `V - A` is not an atom. It is a small set, so it has a nonempty proper
subset that is small, and this subset contains an atom `A'`. Then `G` has at least
`|A| + |A'| + 1 >= 27` vertices. A 5-regular graph has an even number of vertices. ∎

### Proof of Lemma E

Let `a` be a vertex of the atom `A` with `j` neighbours outside `A`. A single vertex has
`d = r`, so `A` has another vertex and `A - a` is a nonempty proper subset. Hence
`r <= d(A - a) = d(A) - j + (r - j)`, that is, `2j <= d(A)`. ∎

### Proof of Lemma D

An atom `A` induces a connected graph: if `A` split into nonempty parts `A_1`, `A_2`
without an edge between them, then `d(A_1) + d(A_2) = d(A) < r`, while both are at least
`r`. Among all pairs `(A, C)` of an atom `A` and a component `C` of `G - A`, choose one with
`|C|` minimum. If `G - A` is connected, we are done. Otherwise `G` is connected, so every
component of `G - A` sends an edge to `A`, and `d(C) < d(A) < r`. So `C` is a small set and
contains an atom `A'`. In `G - A'` the set `V - C` is connected, because `A` is connected
and every other component of `G - A` is joined to `A`. A second component of `G - A'` would
lie in `C - A'` and be smaller than `C`. So `G - A'` is connected. ∎

### Proof of Theorem 1 and of Corollaries 2 to 5

If `G` has no small set, Theorem B applies to any edge. Otherwise `G` has an atom `A`. By
Lemma 0 and the hypothesis, `d(A) = 2`. By Lemma E the two boundary edges start at two
different vertices `p` and `q` of `A`. The vertex `p` has `r - 1 >= 2` neighbours in `A`;
let `u` be one of them. The only attachment vertex other than `p` is `q`, so Theorem A
applies to the edge `pu`.

Corollaries 2 and 3 follow as stated. For Corollary 4, degree 3 and 4 are excluded by
Corollaries 2 and 3.

For Corollary 5, let `G` be minimally 1-tough and `r`-regular with `r >= 3`. By Corollaries
2 and 3, `r >= 5`. By Theorem B, `G` has a small set, hence an atom. An atom `A` with two
boundary edges would give a non-critical edge as in the proof of Theorem 1, so every atom
has at least three. An atom `A` has an attachment vertex `v` by Lemma 0, and by Lemma E `v`
has fewer than `r / 2` neighbours outside `A`, so it has a neighbour `u` in `A`. The edge
`vu` lies inside `A` and is critical, so `V - A` is not an atom, by Proposition F. If `xy`
is an edge inside an atom `A`, Theorem A shows that at least two attachment vertices lie
outside `{x, y}`. For the edge `vu` these two make three with `v`. If there are exactly
three and two of them were adjacent, the edge between them would leave only one aside. For
`r = 6`, `d(X) = 6|X| - 2 e(X)` is even, and an atom has `2 < d(A) < 6`. ∎

## Lean

`TruthMines/KriesellMinimallyTough/RegularGraphs.lean` formalizes the following statements
in Lean 4 with Mathlib, on top of `IsUnitTough` and `IsMinimallyUnitTough` of `Defs.lean`.

| Statement | Lean name |
| --- | --- |
| Theorem A | `isUnitTough_deleteEdges_of_atom` |
| Theorem B | `isUnitTough_deleteEdges_of_no_small_cut` |
| Theorem 1 | `exists_edge_deleteEdges_isUnitTough_of_regular`, `not_isMinimallyUnitTough_of_regular` |
| Corollary 2 | `not_isMinimallyUnitTough_of_isRegularOfDegree_three` |
| Corollary 3 | `not_isMinimallyUnitTough_of_isRegularOfDegree_four` |
| Corollary 4 | `minDegree_eq_two_of_regular_of_isMinimallyUnitTough` |
| Theorem 1 for an atom with two boundary edges | `exists_edge_deleteEdges_isUnitTough_of_two_edge_atom` |
| Corollary 5, `r >= 5` and a set `X` with `2 < d(X) < r` | `regular_isMinimallyUnitTough_dichotomy` |
| Lemma 0 | `two_le_boundaryCard` |
| Lemma E, first sentence | `two_mul_card_neighborFinset_sdiff_le_of_isAtom` |

The Lean statements differ from the text in these points.

- `boundaryCard G X` is the number of pairs `(x, y)` with `x` in `X`, `y` outside `X` and `x`
  adjacent to `y`, which is `d(X)`.
- `IsAtom G r A` also holds for the whole vertex set when the vertex type is nonempty,
  `r > 0` and the graph has no small set. Theorem A in Lean then contains Theorem B for
  1-tough graphs. Theorem B is proved separately because it needs no toughness hypothesis.
- Theorem A in Lean does not assume that `x` and `y` are adjacent. If they are not, deleting
  `xy` changes nothing.
- The vertex type is nonempty in Theorem 1 and in Corollaries 2 and 3, and has at least three
  elements in Corollary 4 and in the dichotomy.
- The dichotomy states the existence of a vertex set `X` with `2 < d(X) < r`, not of an atom.
  An inclusion-minimal small set inside `X` is an atom.

The Lean proof does not count components directly. It works with families of pairwise
disjoint nonempty vertex sets that avoid the cut and are closed under adjacency outside the
cut (`IsClosedFamily`), and shows that the components form such a family and that every such
family has at most as many members as there are components.

Propositions C and F, Corollary 6, Lemma D, the second sentence of Lemma E and the claims of
Corollary 5 about atoms are not formalized. They have the proofs above and the computer
checks below.
[Results of the checks](#results-of-the-checks) says what was built and audited.

## Checks

`check_atom_theorem.cpp` reads graphs in graph6 format. For every regular 1-tough graph of
degree at least 3 it computes all critical edges and all atoms by brute force over all
vertex subsets, and checks Theorem A, Theorem B, Propositions C and F, Corollary 6 and
Lemmas D and E. With the argument `steps` it also checks Steps 0 to 4 and the final count
for every atom, every edge inside it and every vertex set avoiding the ends of the edge.

`planted_cut_graphs.py` makes random regular graphs with a prescribed number of edges
between blocks of prescribed sizes. Regular graphs of degree 5 or more on few vertices
almost never have atoms, so these graphs are what exercises atoms with three or more
boundary edges. With three blocks and four edges between them, the middle block is an atom
whose removal disconnects the graph.

`verify_atom_theorem.py` is a second implementation in Python for small graphs. It finds the
critical edges from the definition, by testing whether `G - e` is 1-tough.
`independent_check.py` is a third implementation. Another model (GPT, through the Codex
command line tool) wrote it from the Definitions and Results sections of this file alone. It
was given neither the proofs nor the other programs. It is kept as it was delivered.

`run_checks.sh GENG OUTDIR full` runs `check_atom_theorem` on all orders listed below and
records the exit status of the generator and of the checker for every stage.
`run_checks.sh GENG OUTDIR cross` runs the three implementations on the same graphs and
compares their counts with `compare_summaries.py`. Tests are in
`test_verify_atom_theorem.py`.

`check_atom_sides.cpp` reads graphs in graph6 format as sides for a degree `R`. For every
atom side it decides for every edge whether it passes the side test of Proposition G, by
brute force over all vertex sets and all patterns. `verify_atom_sides.py` is a second
implementation in Python. Its mode `graphs` checks Proposition G against brute force on the
atoms of regular graphs: every critical edge inside an atom must pass. Its mode `cuts` does
the same for every vertex set with at most four leaving edges in graphs that need not be
regular. `independent_side_check.py` is a third implementation. Another model (GPT, through
the Codex command line tool) wrote it from the subsection
[Sides and patterns](#sides-and-patterns) alone, together with a description of the output
format. It was given neither the proof nor the other programs. It is kept as it was
delivered.

`run_side_checks.sh GENG OUTDIR full` runs `check_atom_sides` on all candidates for atom
sides with at most 12 vertices for the degrees 5 and 6. The candidates for `k` ports are the
connected graphs with `(r a - k) / 2` edges on `a` vertices whose degrees lie between
`r - k / 2` and `r`. It also lets the three implementations list the passing edges of the
smaller candidates, which must give identical lists, and runs the modes `graphs` and `cuts`.
It exits with a nonzero status if some atom side has all its edges passing. Tests are in
`test_verify_atom_sides.py`.

`summarize_checks.py OUTDIR` prints the tables of
[Results of the checks](#results-of-the-checks) from the outputs of `run_checks.sh` and of
`run_side_checks.sh`.

Results are in [Results of the checks](#results-of-the-checks).

## Results of the checks

Three runs produced the numbers of this section: `run_checks.sh GENG OUT full`,
`run_checks.sh GENG OUT cross` and `run_side_checks.sh GENG OUT full`, with `geng` of nauty
2.9.3. Each script exited with status 0, so every stage had status 0 for its generator and
its programs. No program and no stage list was changed after the run that used it; after
the full mode ran, `run_checks.sh` changed in one stage of the cross mode only.
`summarize_checks.py OUT` prints the tables from the output directory of a run.

A stage named `planted` can hold fewer graphs than it asks for, because
`planted_cut_graphs.py` gives up on a graph after a fixed number of swap attempts. The
tables count the graphs that were read.

### Atom theorem, full mode

A stage `regular-dR-nN` reads all connected `R`-regular graphs on `N` vertices. A stage
`planted-dR-pSIZES-cK` reads random `R`-regular graphs with blocks of the given sizes and
`K` edges between the blocks. Stages whose name ends in `steps` also check Steps 0 to 4 and
the count for every atom, every edge inside it and every vertex set that avoids the ends of
the edge.

- `graphs`: graphs read. `checked`: those that are 1-tough.
- `atoms`: atoms of the checked graphs. `disc.`: atoms whose removal disconnects the graph.
- `covered`: edges to which Theorem A applies. None of them is critical. `covered disc.`:
  those in atoms whose removal disconnects the graph.
- `critical`: critical edges. `inside`: critical edges with both ends in one atom.
- `max`: the largest number of critical edges in one graph.
- `all critical`: graphs in which every edge is critical, that is, minimally 1-tough graphs.
- `step triples`: triples of an atom, an edge and a vertex set for which the steps were
  checked.

| stage | graphs | checked | atoms | disc. | covered | covered disc. | critical | inside | max | all critical | step triples |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `regular-d3-n4-steps` | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `regular-d3-n6-steps` | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `regular-d3-n8-steps` | 5 | 5 | 2 | 0 | 8 | 0 | 4 | 2 | 4 | 0 | 640 |
| `regular-d3-n10-steps` | 19 | 18 | 8 | 0 | 32 | 0 | 17 | 7 | 6 | 0 | 12544 |
| `regular-d3-n12-steps` | 85 | 81 | 49 | 0 | 196 | 0 | 108 | 43 | 8 | 0 | 364544 |
| `regular-d3-n14-steps` | 509 | 479 | 280 | 0 | 1120 | 0 | 634 | 241 | 10 | 0 | 9875456 |
| `regular-d3-n16-steps` | 4060 | 3869 | 2113 | 0 | 8452 | 0 | 4807 | 1772 | 12 | 0 | 344440832 |
| `regular-d3-n18` | 41301 | 39831 | 18968 | 0 | 75872 | 0 | 42211 | 15068 | 15 | 0 | 0 |
| `regular-d4-n5-steps` | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `regular-d4-n6-steps` | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `regular-d4-n7-steps` | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `regular-d4-n8-steps` | 6 | 6 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `regular-d4-n9-steps` | 16 | 16 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `regular-d4-n10-steps` | 59 | 59 | 2 | 0 | 12 | 0 | 2 | 0 | 2 | 0 | 4608 |
| `regular-d4-n11-steps` | 265 | 264 | 4 | 0 | 23 | 0 | 4 | 0 | 2 | 0 | 20480 |
| `regular-d4-n12-steps` | 1544 | 1542 | 20 | 0 | 114 | 0 | 20 | 0 | 2 | 0 | 225280 |
| `regular-d4-n13-steps` | 10778 | 10768 | 84 | 0 | 481 | 0 | 85 | 1 | 3 | 0 | 2064384 |
| `regular-d4-n14` | 88168 | 88126 | 422 | 0 | 2420 | 0 | 427 | 3 | 4 | 0 | 0 |
| `regular-d5-n6-steps` | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `regular-d5-n8-steps` | 3 | 3 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `regular-d5-n10-steps` | 60 | 60 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `regular-d5-n12-steps` | 7848 | 7848 | 14 | 0 | 22 | 0 | 2 | 0 | 2 | 0 | 188416 |
| `regular-d5-n14` | 3459383 | 3459379 | 758 | 0 | 717 | 0 | 42 | 0 | 2 | 0 | 0 |
| `regular-d6-n7-steps` | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `regular-d6-n8-steps` | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `regular-d6-n9-steps` | 4 | 4 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `regular-d6-n10-steps` | 21 | 21 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `regular-d6-n11-steps` | 266 | 266 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `regular-d6-n12-steps` | 7849 | 7849 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `regular-d6-n13` | 367860 | 367860 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `regular-d7-n8-steps` | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `regular-d7-n10-steps` | 5 | 5 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `regular-d7-n12-steps` | 1547 | 1547 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `planted-d5-p7-7-c3-steps` | 2000 | 1984 | 3968 | 0 | 4650 | 0 | 969 | 0 | 2 | 0 | 248139776 |
| `planted-d5-p6-8-c4-steps` | 2000 | 2000 | 4000 | 0 | 1838 | 0 | 50 | 0 | 2 | 0 | 253448192 |
| `planted-d5-p7-9-c3-steps` | 1000 | 992 | 1984 | 0 | 2129 | 0 | 460 | 0 | 2 | 0 | 578748416 |
| `planted-d5-p8-8-c4-steps` | 1000 | 1000 | 2000 | 0 | 1039 | 0 | 37 | 0 | 2 | 0 | 588005376 |
| `planted-d5-p6-6-6-c6-steps` | 300 | 277 | 678 | 0 | 1416 | 0 | 307 | 0 | 3 | 0 | 587661312 |
| `planted-d5-p7-7-6-c5` | 100 | 71 | 188 | 0 | 346 | 0 | 91 | 0 | 4 | 0 | 0 |
| `planted-d6-p7-7-c4-steps` | 2000 | 2000 | 4000 | 0 | 1339 | 0 | 0 | 0 | 0 | 0 | 311296000 |
| `planted-d6-p8-8-c4-steps` | 1000 | 1000 | 2000 | 0 | 1255 | 0 | 24 | 0 | 1 | 0 | 719716352 |
| `planted-d6-p7-7-7-c6` | 36 | 32 | 81 | 0 | 172 | 0 | 30 | 0 | 2 | 0 | 0 |
| `planted-d7-p8-8-c4-steps` | 999 | 999 | 1998 | 0 | 588 | 0 | 0 | 0 | 0 | 0 | 851116032 |
| `planted-d7-p8-8-c6-steps` | 1000 | 1000 | 2000 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 819200000 |
| `planted-d7-p9-9-c3-steps` | 52 | 52 | 104 | 0 | 138 | 0 | 26 | 0 | 2 | 0 | 195952640 |
| `planted-d7-p9-9-c5-steps` | 300 | 300 | 600 | 0 | 46 | 0 | 0 | 0 | 0 | 0 | 1136394240 |
| `planted-d5-p6-6-6-c4-steps` | 300 | 191 | 573 | 191 | 3108 | 52 | 764 | 0 | 4 | 0 | 513212416 |

In total the run read 4003759 graphs and checked 4001815 of them. It found 46898 atoms and
107533 edges to which Theorem A applies, 52 of them in atoms whose removal disconnects the
graph. It found 51121 critical edges, 17137 of them inside atoms. Every one of the 20174
pairs of a critical edge inside an atom and a vertex set as in Proposition C falls under the
first alternative, and the inequality of Proposition C and the statement of Corollary 6 hold
for it. The second alternative did not occur in this run. It occurs in the graph on 29
vertices of the tests. 36702 atoms have a complement that is also an atom, and Proposition F
was checked on those with at least three boundary edges. The steps were checked for
7160087936 triples. No check failed, and no graph has all its edges critical.

The atoms by degree and by number of boundary edges, and how many of them have all their
inside edges critical:

| degree | boundary edges | atoms | all inside edges critical |
| ---: | ---: | ---: | ---: |
| 3 | 2 | 21420 | 0 |
| 4 | 2 | 532 | 0 |
| 5 | 2 | 588 | 0 |
| 5 | 3 | 4692 | 0 |
| 5 | 4 | 8883 | 0 |
| 6 | 2 | 15 | 0 |
| 6 | 4 | 6066 | 0 |
| 7 | 3 | 78 | 0 |
| 7 | 4 | 1998 | 0 |
| 7 | 5 | 585 | 0 |
| 7 | 6 | 2041 | 0 |

### Atom theorem, three implementations

In every stage of the cross mode `check_atom_theorem`, `verify_atom_theorem.py` and
`independent_check.py` read the same graphs. Each of the three programs reports the six
counts of the table and the number of checked graphs without a small set, and
`compare_summaries.py` found these seven counts equal in the three outputs of every stage.
It compares the counts of a stage, not the result for each graph. The columns are as above;
the last one counts the atoms whose complement is an atom.

| stage | checked | atoms | covered | critical | inside | complement is an atom |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| `cross-regular-d3-n4` | 1 | 0 | 0 | 0 | 0 | 0 |
| `cross-regular-d3-n6` | 2 | 0 | 0 | 0 | 0 | 0 |
| `cross-regular-d3-n8` | 5 | 2 | 8 | 4 | 2 | 2 |
| `cross-regular-d3-n10` | 18 | 8 | 32 | 17 | 7 | 6 |
| `cross-regular-d3-n12` | 81 | 49 | 196 | 108 | 43 | 34 |
| `cross-regular-d3-n14` | 479 | 280 | 1120 | 634 | 241 | 194 |
| `cross-regular-d4-n5` | 1 | 0 | 0 | 0 | 0 | 0 |
| `cross-regular-d4-n6` | 1 | 0 | 0 | 0 | 0 | 0 |
| `cross-regular-d4-n7` | 2 | 0 | 0 | 0 | 0 | 0 |
| `cross-regular-d4-n8` | 6 | 0 | 0 | 0 | 0 | 0 |
| `cross-regular-d4-n9` | 16 | 0 | 0 | 0 | 0 | 0 |
| `cross-regular-d4-n10` | 59 | 2 | 12 | 2 | 0 | 2 |
| `cross-regular-d4-n11` | 264 | 4 | 23 | 4 | 0 | 4 |
| `cross-regular-d4-n12` | 1542 | 20 | 114 | 20 | 0 | 20 |
| `cross-regular-d5-n6` | 1 | 0 | 0 | 0 | 0 | 0 |
| `cross-regular-d5-n8` | 3 | 0 | 0 | 0 | 0 | 0 |
| `cross-regular-d5-n10` | 60 | 0 | 0 | 0 | 0 | 0 |
| `cross-regular-d5-n12` | 7848 | 14 | 22 | 2 | 0 | 14 |
| `cross-regular-d6-n7` | 1 | 0 | 0 | 0 | 0 | 0 |
| `cross-regular-d6-n8` | 1 | 0 | 0 | 0 | 0 | 0 |
| `cross-regular-d6-n9` | 4 | 0 | 0 | 0 | 0 | 0 |
| `cross-regular-d6-n10` | 21 | 0 | 0 | 0 | 0 | 0 |
| `cross-regular-d6-n11` | 266 | 0 | 0 | 0 | 0 | 0 |
| `cross-regular-d7-n8` | 1 | 0 | 0 | 0 | 0 | 0 |
| `cross-regular-d7-n10` | 5 | 0 | 0 | 0 | 0 | 0 |
| `cross-planted-d5-p6-6-c4` | 200 | 400 | 172 | 0 | 0 | 400 |
| `cross-planted-d5-p6-8-c4` | 100 | 200 | 104 | 0 | 0 | 198 |
| `cross-planted-d5-p7-7-c3` | 100 | 200 | 240 | 46 | 0 | 112 |
| `cross-planted-d6-p7-7-c4` | 100 | 200 | 57 | 0 | 0 | 200 |
| `cross-planted-d5-p6-6-6-c4` | 4 | 12 | 64 | 16 | 0 | 0 |

### Side test

A stage `sides-rR-kK-aA` runs `check_atom_sides` on all candidates with `A` vertices and `K`
ports for the degree `R`. The two stages with 12 vertices ran in the mode `first`. In this
mode the program leaves a side at its first edge that does not pass, and it does not count
edges. No atom side has all its edges passing. This is the computation behind Corollary 7.

| stage | candidates | atom sides | edges | passing edges | sides with all edges passing |
| :--- | ---: | ---: | ---: | ---: | ---: |
| `sides-r5-k3-a7` | 3 | 3 | 48 | 0 | 0 |
| `sides-r5-k3-a9` | 178 | 178 | 3738 | 5 | 0 |
| `sides-r5-k3-a11` | 38156 | 38139 | 991614 | 174 | 0 |
| `sides-r5-k4-a6` | 2 | 2 | 26 | 1 | 0 |
| `sides-r5-k4-a8` | 68 | 65 | 1170 | 25 | 0 |
| `sides-r5-k4-a10` | 8435 | 8321 | 191383 | 1732 | 0 |
| `sides-r5-k4-a12` | 2830273 | 2814159 | not counted | not counted | 0 |
| `sides-r6-k4-a7` | 2 | 2 | 38 | 0 | 0 |
| `sides-r6-k4-a8` | 12 | 12 | 264 | 0 | 0 |
| `sides-r6-k4-a9` | 146 | 146 | 3650 | 2 | 0 |
| `sides-r6-k4-a10` | 3230 | 3230 | 90440 | 24 | 0 |
| `sides-r6-k4-a11` | 114103 | 114103 | 3537193 | 215 | 0 |
| `sides-r6-k4-a12` | 5271490 | 5271490 | not counted | not counted | 0 |

In the stages `cross-rR-kK-aA` the three implementations listed the passing edges of the
same candidates, 11989 atom sides in all, and the three lists are identical in every stage.

| stage | candidates | atom sides | edges | passing edges | sides with all edges passing |
| :--- | ---: | ---: | ---: | ---: | ---: |
| `cross-r5-k3-a7` | 3 | 3 | 48 | 0 | 0 |
| `cross-r5-k3-a9` | 178 | 178 | 3738 | 5 | 0 |
| `cross-r5-k4-a6` | 2 | 2 | 26 | 1 | 0 |
| `cross-r5-k4-a8` | 68 | 65 | 1170 | 25 | 0 |
| `cross-r5-k4-a10` | 8435 | 8321 | 191383 | 1732 | 0 |
| `cross-r6-k4-a7` | 2 | 2 | 38 | 0 | 0 |
| `cross-r6-k4-a8` | 12 | 12 | 264 | 0 | 0 |
| `cross-r6-k4-a9` | 146 | 146 | 3650 | 2 | 0 |
| `cross-r6-k4-a10` | 3230 | 3230 | 90440 | 24 | 0 |
| `cross-r7-k4-a8` | 2 | 2 | 52 | 0 | 0 |
| `cross-r7-k5-a9` | 23 | 23 | 667 | 0 | 0 |
| `cross-r7-k6-a8` | 5 | 5 | 125 | 1 | 0 |

The mode `graphs` of `verify_atom_sides.py` compares Proposition G with brute force on whole
graphs. `inside` counts the edges inside atoms, `critical inside` those that are critical,
and `passing` the edges inside atoms that pass the side test. A failure is a critical edge
that does not pass.

| stage | graphs | checked | atoms | inside | critical inside | passing | failures |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `graphs-regular-d3-n8` | 5 | 5 | 2 | 10 | 2 | 2 | 0 |
| `graphs-regular-d3-n10` | 19 | 18 | 8 | 49 | 7 | 7 | 0 |
| `graphs-regular-d3-n12` | 85 | 81 | 49 | 356 | 43 | 43 | 0 |
| `graphs-regular-d3-n14` | 509 | 479 | 280 | 2411 | 241 | 241 | 0 |
| `graphs-regular-d4-n9` | 16 | 16 | 0 | 0 | 0 | 0 | 0 |
| `graphs-regular-d4-n10` | 59 | 59 | 2 | 18 | 0 | 0 | 0 |
| `graphs-regular-d4-n11` | 265 | 264 | 4 | 40 | 0 | 0 | 0 |
| `graphs-planted-d5-p7-7-c3` | 40 | 40 | 80 | 1232 | 0 | 11 | 0 |
| `graphs-planted-d5-p6-8-c4` | 40 | 40 | 80 | 1240 | 0 | 35 | 0 |
| `graphs-planted-d6-p7-7-c4` | 40 | 40 | 80 | 1520 | 0 | 0 | 0 |

The mode `cuts` does the same for every vertex set with at most four leaving edges, in all
connected graphs with `N` vertices and minimum degree at least 2. `cuts` counts the pairs of
a 1-tough graph and such a vertex set with a critical edge inside it.

| stage | graphs | checked | cuts | critical edges inside | failures |
| :--- | ---: | ---: | ---: | ---: | ---: |
| `cuts-n5` | 11 | 8 | 80 | 135 | 0 |
| `cuts-n6` | 61 | 48 | 567 | 1184 | 0 |
| `cuts-n7` | 507 | 387 | 4081 | 9866 | 0 |

### Lean and tests

`lake build TruthMines.KriesellMinimallyTough.RegularGraphs` ended with status 0 and without
an error (1117 jobs). Its log has eight warnings from Lake about Mathlib imports, seven for
`Defs.lean` and one for `RegularGraphs.lean`, and no warning about the Lean code.
`tools/verify_lean.py --compiled` passed for `RegularGraphs.lean`: it lists 37 statements,
the 33 theorems and lemmas of the file and the four fields of the structure
`IsClosedFamily`, and none of them uses `sorry` or an axiom other than `propext`,
`Classical.choice` and `Quot.sound`.

`python3 -m unittest discover -p "test_*.py"` in this directory ran 47 tests, and all of
them passed.

## What is taken from other work

- The conjecture and its attribution are as stated in arXiv:2412.12659, arXiv:2505.08131
  and arXiv:2607.07239, read in the arXiv HTML versions. `literature-notes.md` quotes the
  sentences.
- Theorem B for graphs of toughness exactly 1 is "theorem v10" of the public repository
  `zhoeever/bitgraph-hunt` (created 2026-12-02), which also reports a computer check of all
  cubic graphs up to 20 vertices. That repository also proves that the edges of a 2-edge cut
  are critical. Its notes, as far as read, contain no proof for all cubic graphs.
- A referee run with another model (GPT, through the Codex command line tool) pointed out
  that Theorem A does not need `G - A` to be connected, which is Step 4, and supplied the
  graph on 29 vertices for the second alternative of Proposition C. The variant with the
  critical edge between two attachment vertices was made from that graph in this project.
- Theorem A, Propositions C, F and G and Lemmas D and E were found in this project. The
  sources read for this work do not contain a proof that no cubic graph or no 4-regular
  graph is minimally 1-tough. `prior-work.md` and `literature-notes.md` say what was
  searched and what was not. That search is the limit of the novelty claim. Nothing was
  searched for Proposition G in particular; describing one side of a small cut by the
  partitions it induces on the cut edges is a standard device.

## Limits

- Regular graphs of degree `r >= 5` are open here. Theorem A needs an edge inside an atom
  that leaves at most one attachment vertex aside. An atom with three boundary edges has
  three attachment vertices, and when no two of them are adjacent Theorem A does not apply.
  Propositions C and F and Corollary 6 are necessary conditions on a regular counterexample.
  They do not exclude one. The computer checks found no regular graph of degree 5 or more in
  which all edges inside some atom are critical, and they cover only the orders listed in
  [Results of the checks](#results-of-the-checks).
- Corollary 7 is computer-assisted. Its bounds rest on the search of `run_side_checks.sh`,
  on the programs, on the proof of Proposition G, and on the proof of the claims of
  Corollary 5 about atoms, which uses Proposition F. None of these proofs is formalized in
  Lean. The side test is a necessary condition only: an atom side whose edges all pass
  would not have to occur in a counterexample. No such side was found, so the line of
  `check_atom_sides` that reports one was never printed in a real run; a test with a
  replaced edge test exercises the corresponding line of `verify_atom_sides.py`. The search
  covers atom sides with at most 12 vertices: those with three or four ports for the degree
  5, and those with four ports for the degree 6. It covers nothing beyond. The sides with 11
  and 12 vertices were tested by `check_atom_sides` alone; the three implementations were
  compared on the sides with at most 10 vertices.
- The comparison of Proposition G with brute force on whole graphs met critical edges
  inside atoms only in cubic graphs, where an atom has two boundary edges. For more ports
  the comparison rests on the mode `cuts`, on graphs with at most 7 vertices.
- Nothing is proved about Kriesell's conjecture for graphs that are not regular. The
  definition of an atom refers to the degree `r`, and the counts in Step 1, Step 3, Lemma E
  and Theorem B use that every vertex has degree `r`. Only the side test of Proposition G
  holds without regularity, as the remark after its proof says.
- The computer checks of Propositions C and F, of Corollary 6 and of Lemmas D and E cover
  small graphs only, and on these graphs critical edges inside atoms with three or more
  boundary edges are rare or absent. The checks of Steps 0 to 4 run over all vertex sets and
  do not need a critical edge to be present.
