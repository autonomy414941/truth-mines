# Kriesell's conjecture for cubic and 4-regular graphs, and atoms of regular 1-tough graphs

Kriesell's conjecture says that every minimally 1-tough graph has a vertex of degree 2.
This directory proves it for regular graphs of degree at most 4: no cubic graph and no
4-regular graph is minimally 1-tough. The proof rests on a theorem about *atoms* of regular
1-tough graphs, which also restricts the shape of any regular counterexample of higher
degree.

The conjecture itself stays open, also for regular graphs of degree 5 or more. See
[Limits](#limits).

## Definitions

All graphs are finite and simple and have at least one vertex. For a vertex set `S`, `c(G - S)` is the number of
components of `G - S`. A graph `G` is *1-tough* if `c(G - S) <= |S|` for every `S` with
`c(G - S) >= 2`. An edge `e` of a 1-tough graph is *critical* if `G - e` is not 1-tough,
and `G` is *minimally 1-tough* if it is 1-tough and every edge is critical. This is the
convention of `TruthMines/KriesellMinimallyTough/Defs.lean` (`IsUnitTough`,
`IsMinimallyUnitTough`). The papers define a minimally 1-tough graph as a graph of toughness
exactly 1 in which every edge deletion lowers the toughness. Such a graph is 1-tough and all
its edges are critical, so a graph that is not minimally 1-tough in the sense used here is
not minimally 1-tough in the sense of the papers either.

For a vertex set `X`, `d(X)` is the number of edges with exactly one end in `X`, and
`e(X, Y)` is the number of edges between disjoint sets `X` and `Y`.

Let `G` be `r`-regular. A *small set* is a nonempty proper vertex set `X` with `d(X) < r`.
An *atom* is a small set none of whose nonempty proper subsets is small; so every nonempty
proper subset `X` of an atom has `d(X) >= r`. Every small set contains an atom. The
*attachment vertices* of an atom are its vertices with a neighbour outside it, and its
*boundary edges* are the `d(A)` edges leaving it.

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
single vertex of the atom.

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
`|T| <= 3` and `|T_S| <= 1`. A component of `H - S` is of *type A* if it meets `A` and of *type B* if it
lies in `B`. The *piece* of a type A component `C` is `C ∩ A`. Let `m` be the number of
type A components and `b` the number of type B components, so `w = m + b`. Let `t` be the
number of boundary edges of `A` whose end in `A` lies in `S`.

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
`W = A - R`. Then `W` contains `S_A`
and misses `T`, so `W` is a nonempty proper subset of `A` and `d(W) >= r`. No boundary edge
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
of Proposition C is excluded by the hypothesis, so `j >= 2`. Step 2 gives `b <= |S_B| + j - 1`, also when `b = 0`. With
`m + b = w >= |S| + 1` this gives `m >= |S_A| + 2 - j`. Every piece is a union of components
of `(G[A] - xy) - S_A`, so that graph has at least `m` components. ∎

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
different vertices `p` and `q` of `A`. The vertex `p` has `r - 1 >= 2` neighbours in `A`; let `u` be one of them. The
only attachment vertex other than `p` is `q`, so Theorem A applies to the edge `pu`.

Corollaries 2 and 3 follow as stated. For Corollary 4, degree 3 and 4 are excluded by
Corollaries 2 and 3.

For Corollary 5, let `G` be minimally 1-tough and `r`-regular with `r >= 3`. By Corollaries
2 and 3, `r >= 5`. By Theorem B, `G` has a small set, hence an atom. An atom `A` with two
boundary edges would give a non-critical edge as in the proof of Theorem 1, so every atom
has at least three. Then `V - A` is not an atom, by Proposition F. If `xy` is an edge inside
an atom `A`, Theorem A shows that at least two attachment vertices lie outside `{x, y}`. An
atom has an attachment vertex `v` by Lemma 0, and by Lemma E `v` has fewer than `r / 2`
neighbours outside `A`, so
it has a neighbour `u` in `A`. The edge `vu` leaves two attachment vertices aside, which
makes three with `v`. If there are exactly three and two of them were adjacent, the edge
between them would leave only one aside. For `r = 6`, `d(X) = 6|X| - 2 e(X)` is even, and an
atom has `2 < d(A) < 6`. ∎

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

Results are in [Results of the checks](#results-of-the-checks).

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
  graph on 29 vertices for the second alternative of Proposition C.
- Theorem A, Propositions C and F and Lemmas D and E were found in this project. The sources read
  for this work do not contain a proof that no cubic graph or no 4-regular graph is
  minimally 1-tough. `prior-work.md` and `literature-notes.md` say what was searched and
  what was not. That search is the limit of the novelty claim.

## Limits

- Regular graphs of degree `r >= 5` are open here. Theorem A needs an edge inside an atom
  that leaves at most one attachment vertex aside. An atom with three boundary edges has
  three attachment vertices, and when no two of them are adjacent Theorem A does not apply.
  Propositions C and F and Corollary 6 are necessary conditions on a regular counterexample.
  They do not exclude one. The computer checks found no regular graph of degree 5 or more in
  which all edges inside some atom are critical, and they cover only the orders listed in
  [Results of the checks](#results-of-the-checks).
- Nothing is proved for graphs that are not regular. Lemma 0, Lemma E, Steps 0, 1 and 3 and
  Theorem B use that all vertices have the same degree.
- The computer checks of Propositions C and F, of Corollary 6 and of Lemmas D and E cover
  small graphs only, and on these graphs critical edges inside atoms with three or more
  boundary edges are rare or absent. For such atoms the checks of Steps 0 to 4 over all
  vertex sets are the stronger evidence.
