# Well-covered Cartesian squares

A graph is *well-covered* when all its maximal independent sets have the same size.
This experiment proves which graphs have a well-covered Cartesian square.

**Theorem 1.** Let `G` be a finite simple graph. The Cartesian product `G □ G` is
well-covered if and only if every connected component of `G` is a complete graph.

**Corollary 2.** Let `G` be a finite connected graph. Then `G □ G` is well-covered if
and only if `G` is complete.

**Corollary 3.** Let `G` be a finite connected graph. Every power of `G □ G` is
well-covered if and only if `G` is complete.

Here the `d`-th power of a graph, for `d ≥ 1`, joins two distinct vertices when their
distance is at most `d`. Corollary 3 answers Question 1.2 of Ma, Vu, and Zhang
(arXiv:2611.03956): "Suppose that `G` is connected and that `G □ G` has the
well-covered powers property. Must `G` be complete?" The answer is yes. The first
power of a graph is the graph itself, so the "only if" part of Corollary 3 follows
from Corollary 2. Conversely, if `G` is complete then `G □ G` is well-covered by
Theorem 1, and its higher powers are complete graphs because two vertices of `G □ G`
are at distance at most two.

The proof below is formalised in Lean 4; see the section "Formal proof".

## What was known

[literature-notes.md](literature-notes.md) lists what was read and where.

- Topp and Volkmann (1992) showed that the Cartesian product of two complete graphs is
  well-covered, as Hartnell, Rall, and Wash report. This gives the "if" direction of
  Theorem 1, block by block.
- Hartnell and Rall (2013, Theorem 2) showed that if `G □ H` is well-covered then `G`
  or `H` is well-covered.
- Hartnell, Rall, and Wash (2018, Corollary 3.6) showed that if `G` and `H` are
  nontrivial connected graphs of girth at least 4 and `G □ H` is well-covered, then
  `G` or `H` is `K_2`. This gives Corollary 2 for triangle-free graphs.
- Ma, Vu, and Zhang (2026, Theorems 3.2 and 3.7) proved Corollaries 2 and 3 for
  connected chordal graphs and for connected Cayley graphs of abelian groups, and
  asked the general case as Question 1.2. Their Proposition 5.2 says that every power
  of `K_m □ K_n` is well-covered, which is the "if" part of Corollary 3.
- Kuenzel and Rall (arXiv:2306.04105, read in abstract only) showed that a connected
  Cartesian product with factors of order at least 2 is well-dominated if and only
  if it is `P_3 □ K_3` or `K_n □ K_n`. A graph is well-dominated when all its minimal
  dominating sets have the same size, and such a graph is well-covered. So this is
  the statement of Corollary 2 under a stronger hypothesis.

As far as the search described in [literature-notes.md](literature-notes.md) shows,
the new part is the "only if" direction for graphs that contain triangles and are
neither chordal nor abelian Cayley graphs. The proof below covers all graphs and does
not use the 2013 and 2018 results.

## Notation

`G` is a finite simple graph with vertex set `V`. `N(v)` is the set of neighbours of
`v`, and `N[v] = N(v) ∪ {v}`. For a set `S` of vertices, `N[S]` is the union of the
`N[v]` with `v` in `S`, and `G - S` is the subgraph induced by `V \ S`.

The vertices of `F = G □ G` are the pairs `(u, v)`. Two pairs are adjacent when they
agree in one coordinate and their other coordinates are adjacent in `G`.

An *induced path* `(x, y, z)` consists of three distinct vertices with `x ~ y`,
`y ~ z` and `x ≁ z`. A *cluster graph* is a graph with no induced path. In a cluster
graph every component is complete, and conversely.

## Lemmas

All graphs are finite.

**Lemma 1 (removal).** Let `S` be an independent set of a graph `H`, and let `M` be a
maximal independent set of `H - N[S]`. Then `S ∪ M` is a maximal independent set of
`H`. Therefore, if `H` is well-covered, so is `H - N[S]`.

*Proof.* No vertex of `M` lies in `N[S]`, so `S ∪ M` is independent. A vertex outside
`S ∪ M` lies in `N[S]`, or it lies in `H - N[S]` and has a neighbour in `M`. ∎

**Lemma 2 (swap).** Let `B` be an independent set of a graph `H`, let `p ∈ B`, and
let `q_1 ≠ q_2` be non-adjacent neighbours of `p`. Suppose that every neighbour of
`q_1` or `q_2` other than `p` has a neighbour in `B`. Then `H` is not well-covered.

*Proof.* Let `O` be a maximal independent set that contains `B`. A neighbour `n ≠ p`
of `q_1` or `q_2` is adjacent to a vertex of `B ⊆ O`, so `n ∉ O`. Also `q_1, q_2 ∉ O`
because they are adjacent to `p`. Hence `(O \ {p}) ∪ {q_1, q_2}` is an independent
set with `|O| + 1` vertices, and a maximal independent set that contains it is
larger than `O`. ∎

The next three lemmas apply Lemma 2 to `F = G □ G`. In each of them the pairs of `B`
that share a coordinate are listed, and all other pairs of `B` differ in both
coordinates.

**Lemma 3 (pendant vertex).** Suppose that `N(ℓ) = {s}` and that `s` has a neighbour
`t ≠ ℓ`. Then `F` is not well-covered.

*Proof.* Apply Lemma 2 with

    p = (s, ℓ),   q_1 = (ℓ, ℓ),   q_2 = (s, s),
    B = { (s, ℓ), (ℓ, t) } ∪ { (w, w) : w ∈ N(s), w ≠ ℓ }.

`B` is independent: the only pairs of `B` that share a coordinate are `(ℓ, t)` and
`(t, t)`, and `ℓ ≁ t`. `q_1` and `q_2` differ in both coordinates, and both are
neighbours of `p`. The neighbours of `q_1` are `p` and `(ℓ, s)`, and
`(ℓ, s) ~ (ℓ, t)`. The neighbours of `q_2` are the pairs `(w, s)` and `(s, w)` with
`w ∈ N(s)`. For `w = ℓ` these are `(ℓ, s) ~ (ℓ, t)` and `p`. For `w ≠ ℓ` both are
adjacent to `(w, w)`. ∎

**Lemma 4 (twins).** Suppose that `x_0 ~ y_0`, that `N(x_0)` and `N(y_0)` are
independent sets, and that there are vertices `x_1 ≠ x_0` and `y_1 ≠ y_0` with
`N(x_0) ⊆ N(x_1)` and `N(y_0) ⊆ N(y_1)`. Then `F` is not well-covered.

*Proof.* `y_0 ∈ N(x_0) ⊆ N(x_1)` and `x_0 ∈ N(y_0) ⊆ N(y_1)`, so `x_1 ∈ N(y_0)` and
`y_1 ∈ N(x_0)`. Apply Lemma 2 with

    p = (x_0, y_0),   q_1 = (x_0, x_0),   q_2 = (y_0, y_0),
    B = { p } ∪ { (w, x_0) : w ∈ N(y_0), w ≠ x_0 } ∪ { (y_0, w) : w ∈ N(x_0), w ≠ y_0 }.

`q_1` and `q_2` differ in both coordinates, and both are neighbours of `p`.
`B` is independent: two pairs `(w, x_0), (w', x_0)` have `w, w' ∈ N(y_0)`, which is
independent; two pairs `(y_0, w), (y_0, w')` have `w, w' ∈ N(x_0)`; all other pairs
of `B` differ in both coordinates, because `w ≠ y_0` for `w ∈ N(y_0)` and `w ≠ x_0`
for `w ∈ N(x_0)`. The neighbours of `q_1` are the pairs `(w, x_0)` and `(x_0, w)`
with `w ∈ N(x_0)`. The pair `(w, x_0)` is adjacent to `(x_1, x_0) ∈ B`, because
`w ∈ N(x_1)`. The pair `(x_0, w)` is `p` or is adjacent to `(y_0, w) ∈ B`. The
neighbours of `q_2` are the pairs `(w, y_0)` and `(y_0, w)` with `w ∈ N(y_0)`. The
pair `(w, y_0)` is `p` or is adjacent to `(w, x_0) ∈ B`. The pair `(y_0, w)` is
adjacent to `(y_0, y_1) ∈ B`, because `w ∈ N(y_1)`. ∎

**Lemma 5 (two adjacent vertices of degree two).** Suppose that `N(u) = {a, v}` and
`N(v) = {u, b}` with `a ≠ v`, `b ≠ u` and `a ≠ b`, and that `a` has a neighbour
`a' ≠ u`. Then `F` is not well-covered.

*Proof.* `a ≁ v` and `a' ≠ v`, because the neighbours of `v` are `u` and `b`. Apply
Lemma 2 with

    p = (u, u),   q_1 = (v, u),   q_2 = (u, v),
    B = { (u, u), (v, b), (b, a), (a', v) }.

`q_1` and `q_2` differ in both coordinates, and both are neighbours of `p`. The
pairs of `B` differ in both coordinates, except possibly `(b, a)` and `(a', v)` when
`b = a'`; then they are not adjacent because `a ≁ v`. The neighbours of `q_1`
are `p`, `(b, u) ~ (b, a)`, `(v, a) ~ (b, a)` and `(v, v) ~ (v, b)`. The neighbours
of `q_2` are `p`, `(a, v) ~ (a', v)`, `(v, v) ~ (v, b)` and `(u, b) ~ (v, b)`. ∎

## Proof of Theorem 1

**Every component complete implies well-covered.** Let the components of `G` have
vertex sets `K_1, …, K_m`, all complete. Then `F` is the disjoint union of the graphs
on `K_a × K_b`. In such a block two pairs are adjacent exactly when they share a
coordinate. An independent set of the block has at most `min(|K_a|, |K_b|)` pairs.
If it has fewer, some `u` in `K_a` and some `v` in `K_b` occur in none of its pairs,
and `(u, v)` can be added. So every maximal independent set of the block has
`min(|K_a|, |K_b|)` pairs, and `F` is well-covered.

**Well-covered implies every component complete.** The proof is by induction on
`|V|`. Assume the statement for all graphs with fewer vertices. Let `F = G □ G` be
well-covered, and suppose that `G` has an induced path. Steps 1 to 9 derive a
contradiction.

**Step 1. For every maximal independent set `I` of `G`, `G - I` is a cluster graph.**
The set `I × I` is independent in `F`, and `N[I × I] = (I × V) ∪ (V × I)` because
`N[I] = V`. So `F - N[I × I] = (G - I) □ (G - I)`, which is well-covered by Lemma 1.
`I` is not empty, so the induction hypothesis applies to `G - I`. (The identity is
Lemma 3.1 of Ma, Vu, and Zhang.)

Step 1 is used in the following form.

> (✻) There are no induced path `(x, y, z)` and independent set `D` such that each of
> `x`, `y`, `z` has a neighbour in `D`.

Otherwise extend `D` to a maximal independent set `I`. Then `x, y, z ∉ I`, and
`G - I` contains an induced path.

**Step 2. If `x ≁ z` are distinct and `y, w` are common neighbours of `x` and `z`,
then `y ≁ w`.** Otherwise `(x, y, z)` and `D = {w}` contradict (✻).

**Step 3. There are no vertices `ℓ, s, t` with `N(ℓ) = {s}`, `t ~ s` and `t ≠ ℓ`.**
This is Lemma 3.

**Step 4. For every vertex `y`, the set `N(y)` is a clique or an independent set.**
Let `x, w ∈ N(y)` be adjacent, and suppose that some `z ∈ N(y)` is different from
`x` and not adjacent to `x`. If `z ~ w`, then the non-adjacent vertices `x, z` have
the adjacent common neighbours `y, w`, against Step 2. So `z ≁ w`. We claim
`N(z) = {y}`. Let `v ~ z` with `v ≠ y`. Then
`v ∉ {x, w}`. If `v ≁ w`, then `(x, y, z)` and `D = {w, v}` contradict (✻); so
`v ~ w`. In the same way `(w, y, z)` and `D = {x, v}` give `v ~ x`. If `v ~ y`, then
`z, w` are non-adjacent with adjacent common neighbours `y, v`. If `v ≁ y`, then
`v, y` are non-adjacent with adjacent common neighbours `x, w`. Both contradict
Step 2. So `N(z) = {y}`, and `y` has the further neighbour `x`, against Step 3.

Hence, if `x, w ∈ N(y)` are adjacent, every vertex `r ≠ x` of `N(y)` is adjacent to
`x`. Then `r` and `x` are adjacent vertices of `N(y)`, so by the same argument every
vertex `r' ≠ r` of `N(y)` is adjacent to `r`. So `N(y)` is a clique as soon as it
contains an edge.

**Step 5. Let `Z` be the set of vertices with two non-adjacent neighbours. Then `Z`
is not empty, `N(y)` is independent for `y ∈ Z`, and every neighbour of a vertex of
`Z` is in `Z`.** The centre of an induced path is in `Z`. For `y ∈ Z`, `N(y)` is not
a clique, so it is independent by Step 4. Let `u ~ y`. `N(u) ≠ {y}` by Step 3,
because `y` has a second neighbour. So `u` has a neighbour `u' ≠ y`. If `u' ~ y`,
then `u, u'` would be adjacent vertices of `N(y)`. So `y` and `u'` are non-adjacent
neighbours of `u`, and `u ∈ Z`.

**Step 6. If two distinct vertices `x, x'` of `Z` have two distinct common neighbours
`y, v`, then `N(x) = N(x')`.** `y ≁ v` because `N(x)` is independent. If some
`v' ∈ N(x)` is not adjacent to `x'`, then `(y, x, v)` with `D = {v', x'}` contradicts
(✻): `v' ~ x`, `x' ~ y`, `x' ~ v`, `v' ≁ x'`. So `N(x) ⊆ N(x')`, and the reverse
inclusion is symmetric.

**Step 7. No two distinct vertices of `Z` have two common neighbours.** Suppose that
`x_0 ≠ x_1` in `Z` have the common neighbours `y_0 ≠ y_1`. Then `N(x_0) = N(x_1)` by
Step 6. The vertices `y_0, y_1` are in `Z` by Step 5 and have the common neighbours
`x_0, x_1`, so `N(y_0) = N(y_1)`. `N(x_0)` and `N(y_0)` are independent by Step 5.
Lemma 4 says that `F` is not well-covered.

**Step 8. Every vertex of `Z` has exactly two neighbours.** Let `y ∈ Z` have three
distinct neighbours `x_1, x_2, x_3`. They are pairwise non-adjacent and lie in `Z`
by Step 5, so each `x_i` has a neighbour `v_i ≠ y`. `v_i ≁ x_k` for `k ≠ i`, because
otherwise `x_i` and `x_k` would have the two common neighbours `y` and `v_i`, against
Step 7. If `v_1 ≁ v_2`, then `(x_1, y, x_2)` and `D = {x_3, v_1, v_2}` contradict
(✻). So `v_1 ~ v_2`, and in the same way `v_1 ~ v_3` and `v_2 ~ v_3`. Then `v_2` and
`v_3` are adjacent vertices of `N(v_1)`. But `v_1` is a neighbour of `x_1`, so
`v_1 ∈ Z` by Step 5, and `N(v_1)` is independent. Hence `y` has at most two
neighbours, and at least two because `y ∈ Z`.

**Step 9. Contradiction.** Take `u ∈ Z` and write `N(u) = {a, v}`. By Steps 5 and 8,
`v` and `a` are in `Z` and have two neighbours each: `N(v) = {u, b}` with `b ≠ u`,
and `a` has a neighbour `a' ≠ u`. `a ≠ b`, because `a ≁ v`: both are neighbours of
`u`. Lemma 5 says that `F` is not well-covered. ∎

After Step 5, a shorter end is possible with the literature. Let `C` be the component
of a vertex of `Z`. It is connected, triangle-free, and has at least three vertices.
No edge of `F` joins `C × C` to the rest of `F`. So if `S` is a maximal independent
set of the rest, then `F - N[S]` is `C □ C`, which is well-covered by Lemma 1. This
contradicts Corollary 3.6 of Hartnell, Rall, and Wash. Steps 6 to 9 and Lemmas 4 and
5 keep the proof self-contained.

## A necessary condition that needs no induction

Let `I, J` be maximal independent sets of any graph `G`, and let `f` and `g` be
greedy (first-fit) colourings of `G - I` and `G - J` with colours `0, 1, 2, …`. Then

    C(I, J) = (I × J) ∪ { (u, v) : u ∉ I, v ∉ J, f(u) = g(v) }

is a maximal independent set of `G □ G`. It is independent because `f` and `g` are
proper colourings. Let `(u, v)` be outside it. If `u ∈ I`, then `v ∉ J` has a
neighbour `j ∈ J`, and `(u, j)` is a neighbour in `C(I, J)`; the case `v ∈ J` is
symmetric. If `f(u) < g(v)`, the vertex `v` has a neighbour `v'` with
`g(v') = f(u)`, because the colouring is greedy, and `(u, v')` is a neighbour in
`C(I, J)`; the case `f(u) > g(v)` is symmetric.

`|C(I, J)|` is the inner product of the vectors `φ_I = (|I|, f_0, f_1, …)` and
`φ_J = (|J|, g_0, g_1, …)`, where `f_t` and `g_t` are the sizes of the colour
classes. If `G □ G` is well-covered, all these inner products are equal, also for
`I = J`, so `|φ_I - φ_J|² = 0`. Hence `G` is well-covered, which is the case `G = H`
of the theorem of Hartnell and Rall, and the sizes of the colour classes are the same
for every maximal independent set `I` and every greedy colouring of `G - I`.
Theorem 1 does not use this section.

## Checks by computer

`square_certificate.py` follows the proof. For a graph with an induced path it
returns two maximal independent sets of the Cartesian square with different sizes,
and the step that produced them: the smaller graph of Step 1, the pendant vertex of
Lemma 3, the twin vertices of Lemma 4, or the two adjacent vertices of degree two of
Lemma 5. If a graph had none of these structures, the function would raise
`ProofGap`. `is_maximal_independent` checks the two sets from the definition. For a
cluster graph with at most five vertices, `verify_small_graphs.py` lists all maximal
independent sets of the square and checks that they have one size. For a larger
cluster graph it does this for each product of two components. With `--lemmas` it
also checks Lemmas 3, 4 and 5 in every place of every graph where their hypotheses
hold.

Run the tests and the checks:

    python3 -m pytest -q
    python3 verify_small_graphs.py --labelled 6 --lemmas
    geng -q 7 | python3 verify_small_graphs.py --lemmas
    geng -q 8 | python3 verify_small_graphs.py --lemmas
    geng -q 9 | python3 verify_small_graphs.py --lemmas
    geng -q 10 | python3 verify_small_graphs.py
    python3 independent_check.py

`geng` is the graph generator of nauty; `geng -q n` prints one graph of each
isomorphism class on `n` vertices, and `geng -q n r/m` prints part `r` of `m` parts.
The run on ten vertices below used the five parts `geng -q 10 r/5` at the same time,
and its line adds the five outputs.

`independent_check.py` does not follow the proof and shares no code with the other
files. Another model (gpt-6.2-sol) wrote it from this README alone, as part of a
referee report on the proof. For every labelled graph with at most six vertices it
decides from the definition whether the square is well-covered, and compares the
answer with "every component is complete". It also checks the sets `B` of Lemmas 3,
4 and 5 on graphs with at most five vertices, and the sets `C(I, J)` on graphs with
at most four vertices with every order of the greedy colouring.

## Results of the runs

Each line is one run on one machine at low priority. The times are wall-clock times
of these single runs and only show the cost.

The columns from "Cluster graphs" to "Degree two" count the graphs by the step that
`check` used. A failure is a graph for which the two sets are not maximal independent
sets of different sizes, a cluster graph whose square is not well-covered, a
`ProofGap`, or, with `--lemmas`, a place where the hypotheses of a lemma hold and its
two sets fail the same check.

| Graphs | Number | Cluster graphs | Smaller graph | Pendant vertex | Twin vertices | Degree two | Failures | Time |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| labelled, at most 6 vertices | 33868 | 279 | 28018 | 5224 | 203 | 144 | 0 | 31 s |
| 7 vertices | 1044 | 15 | 954 | 62 | 9 | 4 | 0 | 2 s |
| 8 vertices | 12346 | 22 | 12165 | 134 | 18 | 7 | 0 | 19 s |
| 9 vertices | 274668 | 30 | 274317 | 278 | 31 | 12 | 0 | 6 min 44 s |
| 10 vertices | 12005168 | 42 | 12004479 | 571 | 56 | 20 | 0 | 23 to 29 min a part |

With `--lemmas`, the runs up to nine vertices checked the lemmas in this many places,
without a failure:

| Graphs | Lemma 3 | Lemma 4 | Lemma 5 |
| :--- | ---: | ---: | ---: |
| labelled, at most 6 vertices | 63462 | 25944 | 35544 |
| 7 vertices | 1864 | 1306 | 802 |
| 8 vertices | 18504 | 10068 | 6700 |
| 9 vertices | 306712 | 115578 | 84606 |

`python3 -m pytest -q` reports 25 passed tests.

`independent_check.py` ends with "All checks passed" after 16 s: 33868 labelled
graphs, of which 279 have a well-covered square; 2022, 744 and 984 choices of
vertices for Lemmas 3, 4 and 5; and 4180 cases for the sets `C(I, J)`.

## Formal proof

`TruthMines/WellCoveredCartesianSquares/Classification.lean` proves the three results
in Lean 4 with Mathlib. The proof follows this README: the lemmas and steps have the
same names there.

- `isWellCovered_square_iff` is Theorem 1: for a graph `G` on a finite vertex type,
  `G □ G` is well-covered if and only if any two distinct vertices joined by a walk
  are adjacent. `isCluster_of_isWellCovered_square` is the "only if" direction.
- `isWellCovered_square_iff_eq_top` is Corollary 2.
- `hasWellCoveredPowers_square_iff_eq_top` is Corollary 3, and
  `eq_top_of_hasWellCoveredPowers_square` is the answer to Question 1.2.

The statements use these definitions.

- `G □ G` is Mathlib's `SimpleGraph.boxProd`.
- `IsWellCovered H` says that any two finite vertex sets that are maximal among the
  independent sets of `H` have the same number of elements. Maximality and
  independence are Mathlib's `Maximal` and `SimpleGraph.IsIndepSet`.
- `distancePower H d` joins `x` and `y` when `0 < dist x y ≤ d`, with Mathlib's
  `SimpleGraph.dist`. `HasWellCoveredPowers H` says that `distancePower H d` is
  well-covered for every `d ≥ 1`.

The file does not contain the section "A necessary condition that needs no induction"
or the shorter end through the result of Hartnell, Rall, and Wash.

Build and audit:

    lake build TruthMines.WellCoveredCartesianSquares.Classification
    python3 tools/verify_lean.py --compiled TruthMines/WellCoveredCartesianSquares/Classification.lean

The build succeeds. The audit reports 38 theorems, no `sorry`, and no axiom other than
`propext`, `Classical.choice` and `Quot.sound`.

## Checks by other models

- GPT (gpt-6.2-sol, reasoning effort high) refereed this file twice, each time without
  the code and the Lean file. The first report was on an earlier proof of Theorem 1,
  which this file no longer contains. The second report is on the proof above. It
  lists every neighbour of `q_1` and `q_2` in Lemmas 3, 4 and 5 and says that the
  lemmas, both directions of Theorem 1, Steps 1 to 9, the corollaries and the section
  on the sets `C(I, J)` hold. It wrote `independent_check.py`, which is here unchanged.
  Its three remarks on wording are applied: the end of Step 4, the shorter end with
  the literature, and the number of steps. Two unused sentences were also removed
  from Step 8. GPT did not read these changes; Gemini read the file after them.
- Gemini (Gemini 4 Neon, Medium) was given this file, the Lean file, the Python files
  and the notes, and ran nothing. Its report says that the proof holds, that the Lean
  definitions and final theorems state Theorem 1 and Corollaries 2 and 3, that the
  sets `B`, `p`, `q_1`, `q_2` in the Lean file and in `square_certificate.py` are those
  of Lemmas 3, 4 and 5, and that `lemma_configurations` lists the hypotheses of the
  three lemmas. Its one defect, step numbers in comments of `certificate`, is fixed.

Neither model compiled the Lean file. The build and the audit above did that.

## Limits

- Theorem 1 is about the square `G □ G`. It says nothing about products `G □ H` of
  two different graphs. Ma, Vu, and Zhang give a graph that is not well-covered
  whose product with `K_2` has all distance powers well-covered (their Theorem 2.10).
- The Python checks cover graphs with at most ten vertices. They test the steps of
  the proof; they do not replace it. The Lean file checks the proof for every finite
  graph.
- The Lean statements are about graphs on a finite vertex type. Reading them as
  Theorem 1 needs the definitions listed in the section "Formal proof"; a reader
  should check that these definitions say what the theorem means.
- No human has checked the proof or the Lean statements yet. The reports of the
  other models are described above.
- The search for an existing answer is described in
  [literature-notes.md](literature-notes.md). It cannot show that none exists.
