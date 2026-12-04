# Well-covered prisms of triangle-free graphs

A graph is *well-covered* when all its maximal independent sets have the same size.
The *prism* of a graph `G` is the Cartesian product `G □ K_2`. A vertex `x` of `G` is
*isolatable* when some independent set `J` of `G` satisfies `V(G) - N[J] = {x}`. All
graphs here are finite and simple.

**Theorem A.** Let `G` be a triangle-free graph. If `G □ K_2` is well-covered, then
every isolatable vertex of `G` is an isolated vertex of `G`.

**Corollary B.** Let `G` be a connected triangle-free graph with at least two
vertices. If `G □ K_2` is well-covered, then `G` has no isolatable vertex.

Corollary B proves Conjecture 4.1 of Hartnell, Rall, and Wash (Graphs and
Combinatorics 34 (2018), arXiv:1703.08716): "Let G be a connected, triangle-free graph
that contains a cycle of order 4. If G□K_2 is well-covered, then G has no isolatable
vertex." The cycle of order 4 is not needed.

The same paper proves the converse for graphs without isolatable vertices (its
Theorems 2.3 and 3.9). Proposition 12 below proves this again and allows isolated
vertices. Together with Theorem A it gives a characterisation.

**Theorem C.** Let `G` be a triangle-free graph. Then `G □ K_2` is well-covered if and
only if every isolatable vertex of `G` is an isolated vertex of `G`. In particular, if
`G` is connected and has at least two vertices, then `G □ K_2` is well-covered if and
only if `G` has no isolatable vertex.

**Corollary D.** Let `G` and `H` be connected triangle-free graphs, each with at least
two vertices. Then `G □ H` is well-covered if and only if one of `G`, `H` is `K_2` and
the other has no isolatable vertex.

Corollary D follows from Theorem C and Corollary 3.6 of the 2018 paper, which says
that one factor of a well-covered product of two such graphs is `K_2`. The paper
states it for graphs of girth at least 4. Its Theorems 2.4 and 3.1 count `K_2` as a
graph of girth at least 5, so graphs without cycles are included, and "girth at least
4" means triangle-free. The graph `K_2` has no isolatable vertex, so the product
`K_2 □ K_2` is included.

Theorems A and C, Corollary B and Proposition 12 are formalised in Lean 4; see the
section "Formal proof". Corollary D is not formalised, because Corollary 3.6 of the
paper is not.

## What was known

[literature-notes.md](literature-notes.md) lists what was read and where.

- Hartnell, Rall, and Wash (2018) proved that a well-covered Cartesian product of two
  nontrivial connected graphs of girth at least 4 is a prism (Corollary 3.6), that a
  prism `G □ K_2` is not well-covered when `G` has girth at least 5 and an isolatable
  vertex (Theorem 3.8), and that `G □ K_2` is well-covered when `G` is well-covered
  and has no isolatable vertex (Theorem 3.9). With a theorem of Finbow and Hartnell
  (Theorem 2.3 in the 2018 paper) the last statement holds for every triangle-free
  graph without isolatable vertices (Corollary 3.10 states it for girth 4).
- They also proved that `G □ K_2` is not well-covered when `G` is connected, has girth
  at least 4, order at least 3 and minimum degree 1 (Corollary 3.7), and stated the
  remaining case as Conjecture 4.1.

As far as the search described in [literature-notes.md](literature-notes.md) shows,
Conjecture 4.1 was open. The search has limits: Google Scholar, MathSciNet and zbMATH
were not reached, and three of the eight papers that cite the 2018 paper were not read
in full text. As far as that search shows, the new part is Theorem A for connected
graphs that contain a cycle of order 4 and have minimum degree at least 2.

The proof below does not use the statements of Theorem 3.8 or Corollary 3.7 of the
paper, and it covers all triangle-free graphs. Its method is the method of the paper's
proof of Theorem 3.8, and four of its five certificates are built like certificates of
that proof. The section "Relation to the proof of Theorem 3.8" compares them.

## Notation

`G` is a graph with vertex set `V`. `N(v)` is the set of neighbours of `v`, and
`N[v] = N(v) ∪ {v}`. For a set `S` of vertices, `N(S)` is the union of the `N(v)` with
`v` in `S`, and `N[S] = N(S) ∪ S`. For a graph `H` and a set `S`, `H - S` is the
subgraph induced by the vertices outside `S`.

The prism `P = G □ K_2` has two copies `v^1` and `v^2` of every vertex `v` of `G`,
one in each *layer*. The edges are `u^1 v^1` and `u^2 v^2` for every edge `uv` of `G`,
and `v^1 v^2` for every vertex `v`. For sets `A`, `B` of vertices of `G`, the set
`A^1 ∪ B^2` consists of the copies `a^1` with `a` in `A` and `b^2` with `b` in `B`. It
is independent in `P` exactly when `A` and `B` are independent in `G` and disjoint.
A vertex `v^1` lies in `N[A^1 ∪ B^2]` exactly when `v` is in `N[A] ∪ B`, and `v^2`
lies in it exactly when `v` is in `N[B] ∪ A`.

"Triangle-free" is used in this form: two vertices with a common neighbour are not
adjacent. So `N(v)` is an independent set for every vertex `v`.

## The certificate lemma

**Lemma 1.** Let `S` be an independent set of a graph `H`, and let `p`, `q_1`, `q_2` be
vertices of `H - N[S]` with `q_1 ≠ q_2` such that `p` is the only neighbour of `q_1`
in `H - N[S]` and the only neighbour of `q_2` in `H - N[S]`. Then `H` is not
well-covered.

*Proof.* The vertices `q_1` and `q_2` are not adjacent, because each has only the
neighbour `p` in `H - N[S]`. The set `S ∪ {p}` is independent. Extend it to a maximal
independent set `M` of `H`. Then `q_1` and `q_2` are not in `M`. A neighbour `n ≠ p`
of `q_i` lies in `N[S]`. It is not in `S`, because `q_i` is outside `N[S]`. So `n` has
a neighbour in `S`, and `n` is not in `M`. Hence `p` is the only neighbour of `q_i` in
`M`, and `(M - {p}) ∪ {q_1, q_2}` is an independent set with `|M| + 1` vertices. A
maximal independent set that contains it is larger than `M`. ∎

Hartnell, Rall, and Wash use the same configuration: two leaves of `H - N[S]` at one
vertex. Below, `H` is the prism `P` and `S = A^1 ∪ B^2`. Such a set with its three
vertices is called a *certificate*, `p` is its *support* and `q_1`, `q_2` are its
*leaves*.

## Proof of Theorem A

Assume that `G` is triangle-free, that `P = G □ K_2` is well-covered, and that `x` is
an isolatable vertex of `G` with at least one neighbour. This leads to a
contradiction.

Let `Y = N(x)`. The set `Y` is independent and not empty. An *isolating set* is an
independent set `J` with `V - N[J] = {x}`. For an isolating set `J`:

- `J` contains no vertex of `N[x]`;
- every vertex other than `x` is in `J` or has a neighbour in `J`;
- for `y` in `Y` the set `T_y(J) = J ∩ N(y)` is not empty.

The *near part* of `J` is `J ∩ N(Y)`, the union of the sets `T_y(J)`. The *far part*
of `J` is `J - N(Y)`.

**Lemma 2 (vertical certificate).** Let `J` be an isolating set with near part `N`, and
let `C` be a maximal independent set of `G - N[x] - N`. Then every vertex of `Y` has a
neighbour in `C`.

*Proof.* Suppose `y` in `Y` has no neighbour in `C`. Let `S = C^1 ∪ N^2`. It is
independent because `C` and `N` are independent and disjoint. The support is `x^1` and
the leaves are `x^2` and `y^1`.

- `x^1`, `x^2` and `y^1` are outside `N[S]`: `C` and `N` contain no vertex of `N[x]`,
  `x` has no neighbour in `C ∪ N`, and `y` has no neighbour in `C`.
- The neighbours of `x^2` are `x^1` and the vertices `z^2` with `z` in `Y`. Each `z`
  has a neighbour in `T_z(J)`, which is part of `N`. So `z^2` is in `N[S]`.
- The neighbours of `y^1` are `x^1`, `y^2` and the vertices `u^1` with `u` in
  `N(y) - {x}`. The vertex `y^2` is in `N[S]` as before. The vertex `u` is outside
  `N[x]`, because `Y` is independent. If `u` is in `N`, then `u^1` is adjacent to
  `u^2`, which is in `S`. Otherwise `u` is a vertex of `G - N[x] - N`. It is not in
  `C`, because `y` has no neighbour in `C`. As `C` is maximal, `u` has a neighbour in
  `C`, and `u^1` is in `N[S]`.

Lemma 1 contradicts the assumption that `P` is well-covered. ∎

**Lemma 3 (twins certificate).** Let `J` be an isolating set and let `y`, `z` be
distinct vertices of `Y`. Then `T_y(J) ≠ T_z(J)`.

*Proof.* Suppose `T_y(J) = T_z(J) = T`. Let `S = (J - T)^1 ∪ T^2`. It is independent,
because `J - T` and `T` are disjoint subsets of the independent set `J`. The support is
`x^1` and the leaves are `y^1` and `z^1`.

- `x^1` is outside `N[S]` because `x` is outside `N[J]`. The vertex `y` is not in `J`,
  and its neighbours in `J` are the vertices of `T`. So `y^1` is outside `N[S]`. The
  same holds for `z^1`.
- The neighbours of `y^1` are `x^1`, `y^2` and the vertices `u^1` with `u` in
  `N(y) - {x}`. The vertex `y^2` has a neighbour in `T^2`. If `u` is in `J`, then `u`
  is in `T` and `u^1` is adjacent to `u^2`. Otherwise `u` has a neighbour `t` in `J`.
  The vertex `t` is not adjacent to `y`, because `u` is. So `t` is in `J - T`, and
  `u^1` is in `N[S]`. The same holds for `z^1`, because `T = T_z(J)`.

Lemma 1 gives a contradiction. ∎

**Lemma 4 (shared certificate).** Let `J` be an isolating set and let `y` be a vertex
of `Y` such that `T_z(J)` is not a subset of `T_y(J)` for every `z` in `Y - {y}`. Then
no vertex of `T_y(J)` has a neighbour in `Y - {y}`.

*Proof.* Suppose `a` in `T_y(J)` has a neighbour `y'` in `Y - {y}`. Write `T = T_y(J)`.
Let `D` be the set of the vertices `u` in `N(a) - Y` that have no neighbour in
`J - T`. Let `S = (J - T)^1 ∪ (D ∪ {y'})^2`. The set `D ∪ {y'}` is part of `N(a)`, so
it is independent, and it is disjoint from `J` because `a` is in `J`. The support is
`y^1` and the leaves are `x^1` and `a^1`.

- `y^1` is outside `N[S]`: `y` is not in `J`, it has no neighbour in `J - T`, and it is
  not in `D ∪ {y'}`. `x^1` is outside `N[S]`: `x` is outside `N[J]` and is not
  adjacent to `a`. `a^1` is outside `N[S]`: `a` is in `T`, it has no neighbour in `J`,
  and it is not in `N(a)`.
- The neighbours of `x^1` are `y^1`, `x^2` and the vertices `z^1` with `z` in
  `Y - {y}`. The vertex `x^2` is adjacent to `y'^2`. By the hypothesis on `y`, each
  such `z` has a neighbour in `J - T`.
- The neighbours of `a^1` are `y^1`, `a^2` and the vertices `u^1` with `u` in
  `N(a) - {y}`. The vertex `a^2` is adjacent to `y'^2`. If `u` is in `Y`, it has a
  neighbour in `J - T` as before. If `u` is not in `Y`, then either `u` has a
  neighbour in `J - T`, or `u` is in `D` and `u^1` is adjacent to `u^2`.

Lemma 1 gives a contradiction. ∎

**Corollary 5.** Let `J` be an isolating set. Every vertex of `J` has at most one
neighbour in `Y`. So the sets `T_y(J)` with `y` in `Y` are pairwise disjoint.

*Proof.* Let `a` be in `T_y(J)`. Among the vertices `z` of `Y` with
`T_z(J) ⊆ T_y(J)`, choose `m` with `T_m(J)` minimal under inclusion. If some `z ≠ m`
in `Y` had `T_z(J) ⊆ T_m(J)`, then `T_z(J) = T_m(J)` by the choice of `m`, against
Lemma 3. So Lemma 4 applies to `m`: no vertex of `T_m(J)` has a neighbour in
`Y - {m}`. The set `T_m(J)` is not empty and is part of `T_y(J)`, so one of its
vertices is adjacent to `y`. Hence `m = y`, and `a` has no neighbour in `Y - {y}`. ∎

**The set `Q`.** Among the far parts of all isolating sets choose one, `Q`, that is
maximal under inclusion. Let `𝒥` be the family of the isolating sets with far part
`Q`. It is not empty. If an isolating set `J` contains `Q`, then `J` is in `𝒥`:
the vertices of `Q` have no neighbour in `Y`, so `Q` is part of the far part of `J`,
and the two are equal because `Q` is maximal.

Let `R = V - N[x] - N[Q]`. For `J` in `𝒥`, the near part of `J` is `J ∩ R`, and
`J = Q ∪ (J ∩ R)`.

**Lemma 6.** Every vertex of `R` lies in a member of `𝒥`, and it has exactly one
neighbour in `Y`.

*Proof.* Let `v` be in `R` and let `J` be in `𝒥` with near part `N`. Suppose `v` is
not in `J`. Then `Q ∪ {v}` is an independent set of `G - N[x] - N`. Extend it to a
maximal independent set `C` of `G - N[x] - N`. By Lemma 2 every vertex of `Y` has a
neighbour in `C`. Extend `C` to a maximal independent set `J'` of `G - N[x]`. Then
`J'` is an isolating set: every vertex outside `N[x]` is in `J'` or has a neighbour in
`J'`, every vertex of `Y` has a neighbour in `C`, and `x` is outside `N[J']`. As `J'`
contains `Q`, it is in `𝒥`, and it contains `v`.

So `v` lies in some `J'` in `𝒥`. It is not in `Q`, so it is in the near part of `J'`
and has a neighbour in `Y`. By Corollary 5 it has only one. ∎

For `y` in `Y` let `R_y = R ∩ N(y)`. By Lemma 6 the sets `R_y` partition `R`. For `J`
in `𝒥` and `y` in `Y`, `T_y(J) = J ∩ R_y`.

**Remark (★).** Let `y` be in `Y` and `o` in `R_y`. Every neighbour `u ≠ y` of `o` has
a neighbour in `Q ∪ (Y - {y})`. Indeed, `u` is not `x`, not in `Y` (Lemma 6) and not in
`Q`. If `u` is in `N(Q)` we are done. Otherwise `u` is in `R`, and by Lemma 6 it has a
neighbour `z` in `Y`. Here `z ≠ y`, because `o` and `u` are adjacent.

**Lemma 7.** Let `J` be in `𝒥` and `y` in `Y`. Then `R_y - J` is not empty.

*Proof.* Let `N` be the near part of `J`. Extend `Q` to a maximal independent set `C`
of `G - N[x] - N`. By Lemma 2, `C` contains a neighbour `c` of `y`. The vertex `c` is
not in `Q`, because it has a neighbour in `Y`, and not in `N(Q)`, because `C` is
independent. So `c` is in `R_y`. It is not in `N` and not in `Q`, so it is not in
`J`. ∎

**Lemma 8 (star certificate).** Let `J` be in `𝒥` and `y` in `Y`. Then `R_y - J` has
at most one vertex.

*Proof.* Suppose `o_1 ≠ o_2` are in `R_y - J`. Let `N` be the near part of `J` and
`S = (Q ∪ (Y - {y}))^1 ∪ N^2`. The set `Q ∪ (Y - {y})` is independent, because `Q` has
no neighbour in `Y`, and it is disjoint from `N`. The support is `y^1` and the leaves
are `o_1^1` and `o_2^1`.

- `y^1` is outside `N[S]`: `y` has no neighbour in `Q ∪ Y` and is not in `N`. `o_i^1`
  is outside `N[S]`: `o_i` is outside `N[Q]`, its only neighbour in `Y` is `y`
  (Lemma 6), and it is not in `N`, because it is not in `J`.
- The neighbours of `o_i^1` are `y^1`, `o_i^2` and the vertices `u^1` with `u` in
  `N(o_i) - {y}`. The vertex `o_i` is not in `J`, so it has a neighbour `t` in `J`.
  This `t` is not in `Q`, so it is in `N`, and `o_i^2` is in `N[S]`. By Remark (★),
  each `u^1` is in `N[S]`.

Lemma 1 gives a contradiction. ∎

By Lemmas 7 and 8, for `J` in `𝒥` and `y` in `Y` the set `R_y - J` has exactly one
vertex `b_y(J)`. Let `B(J) = R - J`, the set of these vertices.

**Lemma 9.** Let `J` be in `𝒥` and `B = B(J)`. Then `B` is independent, and
`J* = Q ∪ B ∪ ((J ∩ R) - N(B))` is in `𝒥`.

*Proof.* Suppose `b` and `b'` in `B` are adjacent, with `b'` in `R_z`. Let `N` be the
near part of `J`. The set `Q ∪ {b}` is independent in `G - N[x] - N`. Extend it to a
maximal independent set `C` of that graph. By Lemma 2, `C` contains a neighbour `c` of
`z`. As in the proof of Lemma 7, `c` is in `R_z - J`, so `c = b'` by Lemma 8. Then `C`
contains the adjacent vertices `b` and `b'`, a contradiction.

The set `J*` is independent: `Q` has no neighbour in `R`, `B` is independent, and
`(J ∩ R) - N(B)` is part of `J` and has no neighbour in `B`. The vertex `x` is outside
`N[J*]`. A vertex `y` of `Y` has the neighbour `b_y(J)` in `J*`. A vertex `v` outside
`N[x]` is in `N[Q]` or in `R`. If `v` is in `R - J = B`, it is in `J*`. If `v` is in
`J ∩ R`, it is in `J*` or in `N(B)`. So `J*` is an isolating set. It contains `Q`, so
it is in `𝒥`. ∎

**Lemma 10.** Let `J` be in `𝒥` and `y` in `Y`. Then some vertex of `T_y(J)` has a
neighbour in `B(J)`.

*Proof.* Apply Lemma 7 to `J*`. It gives a vertex `c` in `R_y - J*`. As `B(J)` is part
of `J*`, the vertex `c` is in `J ∩ R_y = T_y(J)`, and as `c` is not in `J*`, it is in
`N(B(J))`. ∎

**Lemma 11 (path certificate).** Fix `J` in `𝒥` and write `b_y` for `b_y(J)` and `T_y`
for `T_y(J)`. For `y`, `z` in `Y` write `y → z` when some vertex of `T_y` is adjacent
to `b_z`. If `w → y` and `y → z`, then `w → z`.

*Proof.* Let `t_w` in `T_w` be adjacent to `b_y`, and let `t_y` in `T_y` be adjacent
to `b_z`. Suppose `w → z` fails. Then `t_w` is not adjacent to `b_z`. Let
`S = (Q ∪ (Y - {y}))^1 ∪ {b_z, t_w}^2`. It is independent: the first part is
independent as in Lemma 8, `b_z` and `t_w` are not adjacent, and neither is in
`Q ∪ Y`. The support is `y^1` and the leaves are `t_y^1` and `b_y^1`.

- `y^1` is outside `N[S]` as in Lemma 8, and `y` is neither `b_z` nor `t_w`.
- `t_y` and `b_y` are in `R_y`, so `t_y^1` and `b_y^1` have no neighbour in
  `(Q ∪ (Y - {y}))^1` and are not in it, as in Lemma 8. The vertex `t_y` is not `b_z`,
  because `t_y` is in `J`. It is not `t_w`, because `t_y` is adjacent to `b_z` and
  `t_w` is not. The vertex `b_y` is not `t_w`, because `b_y` is not in `J`. It is not
  `b_z`, because `t_w` is adjacent to `b_y` and not to `b_z`. So `t_y^1` and `b_y^1`
  are outside `N[S]`.
- The neighbours of `t_y^1` are `y^1`, `t_y^2` and the vertices `u^1` with `u` in
  `N(t_y) - {y}`. The vertex `t_y^2` is adjacent to `b_z^2`. By Remark (★), each `u^1`
  is in `N[S]`. The neighbours of `b_y^1` are treated in the same way, with `b_y^2`
  adjacent to `t_w^2`.

Lemma 1 gives a contradiction. ∎

*End of the proof of Theorem A.* Fix `J` in `𝒥`. The relation `→` on the finite
nonempty set `Y` has three properties.

- It is transitive, by Lemma 11.
- No `y` has `y → y`: a vertex of `T_y` and the vertex `b_y` are both neighbours of
  `y`, so they are not adjacent.
- Every `y` has some `z` with `y → z`: by Lemma 10 a vertex of `T_y` has a neighbour
  `b` in `B(J)`, and `b = b_z` for the vertex `z` of `Y` with `b` in `R_z`.

Follow the arrows from any vertex: `y_0 → y_1 → y_2 → ...`. As `Y` is finite, some
vertex repeats, and transitivity gives `y_i → y_i`. This contradiction proves
Theorem A. ∎

*Proof of Corollary B.* A connected graph with at least two vertices has no isolated
vertex. ∎

### Relation to the proof of Theorem 3.8

The paper proves Theorem 3.8 (girth at least 5) with certificates of the same kind.
[literature-notes.md](literature-notes.md) quotes the passages. With `A_i` the set of
the neighbours of `y_i` other than `x`, and `I` a maximal independent set of
`G - N[Y]`, that proof uses:

- the set `I^1 ∪ (∪_i (J ∩ A_i))^2` with support `x^1` and leaves `x^2`, `y_1^1`. The
  certificate of Lemma 2 has this form, with a maximal independent set of
  `G - N[x] - N` in place of `I`;
- sets `I^1 ∪ {y_2^1, ..., y_k^1, w^2, z^2}` for which `a_1^1` and `b_1^1` are leaves,
  with `a_1`, `b_1` in `A_1`. The only vertex left for them to hang on is `y_1^1`. The
  certificates of Lemmas 8 and 11 have this support and this first layer, with `Q` in
  place of `I`, and their leaves are in `R_y^1`. The second layer is two vertices in
  Lemma 11, as there, and the near part of `J` in Lemma 8;
- sets `M^1 ∪ {z^2, y_2^2}` with `M` a part of an isolating set, with support `y_1^1`
  and leaves `a_1^1`, `x^1`. The certificate of Lemma 4 has this form.

With girth at least 5 the sets `A_i` are independent and pairwise disjoint, and that
proof uses this throughout. In a graph with 4-cycles they need not be disjoint. The
steps here that take the place of this are Lemma 3, Corollary 5, the choice of `Q`,
Lemmas 6 to 10, and the argument with the relation `→` in Lemma 11.

## The converse

**Proposition 12** (Hartnell, Rall, and Wash, Theorems 2.3 and 3.9, with isolated
vertices allowed). Let `G` be a triangle-free graph in which every isolatable vertex is
isolated. Then `G □ K_2` is well-covered.

*Proof.* *Step 1: `G` is well-covered.* This follows the proof of Theorem 2.3 in the
paper.
Let `L` be an independent set of maximum size, `u` a vertex of `L` and `v` a neighbour
of `u`. The vertex `u` is outside `N[L - {u}]`. It is not isolated, so it is not
isolatable, and some vertex `x ≠ u` is outside `N[L - {u}]`. The vertex `x` is not in
`L`, and `L ∪ {x}` is not independent, because `L` has maximum size. So `x` is adjacent
to a vertex of `L`, which can only be `u`, and then `x` is not adjacent to `v`. The set
`(L - {u}) ∪ {x}` is again an independent set of maximum size. Call this an
*exchange*.

Let `K` be a maximal independent set. Choose an independent set `L` of maximum size
with `|K - L|` as small as possible, and suppose that some `v` is in `K - L`. As long
as `L ∩ N(v)` is not empty, exchange a vertex `u` of `L ∩ N(v)` for a vertex `x`. The
vertex `u` is not in `K`. If `x` were in `K`, then `|K - L|` would decrease, so `x` is
not in `K`. The exchange keeps `K - L` and `v ∉ L`, and it removes one vertex from
`L ∩ N(v)`, because `x` is not adjacent to `v`. In the end `L ∩ N(v)` is empty and `v`
is not in `L`, so `L ∪ {v}` is a larger independent set. This is impossible. Hence
`K ⊆ L`, and `K = L` because `K` is maximal. So every maximal independent set of `G`
has maximum size, `α`.

*Step 2: the prism.* The statement is Theorem 3.9 of the paper with isolated vertices
allowed. Only the first lines of the paper's proof could be read (see
[literature-notes.md](literature-notes.md)), so this step was written without it. Let `Z` be
the set of the isolated vertices of `G`, and let `I = A^1 ∪ B^2` be a maximal
independent set of `P`. Let `v` be a vertex outside `Z`. We show that `v` is in
`N[A]`. Suppose not, and let `U = V - N[A]`. For `u` in `U`, the vertex `u^1` is not
in `I` and has no neighbour of layer 1 in `I`, so `u^2` is in `I`. Hence `U ⊆ B`, and
`U` is independent. Then `J = A ∪ (U - {v})` is independent and `V - N[J] = {v}`. So
`v` is isolatable and not isolated, against the hypothesis.

So `A ∪ Z` is a maximal independent set of `G`, and so is `B ∪ Z`. For `z` in `Z`
exactly one of `z^1`, `z^2` is in `I`. Therefore
`|I| = |A| + |B| = |A ∪ Z| + |B ∪ Z| - |Z| = 2α - |Z|`, which does not depend on
`I`. ∎

*Proof of Theorem C.* Theorem A and Proposition 12. ∎

*Proof of Corollary D.* If `G □ H` is well-covered, then one factor is `K_2` by
Corollary 3.6 of the paper, and the other has no isolatable vertex by Theorem C.
Conversely, if `H = K_2` and `G` has no isolatable vertex, then `G □ H` is
well-covered by Theorem C. ∎

## Formal proof

[`TruthMines/WellCoveredPrisms/Classification.lean`](../../TruthMines/WellCoveredPrisms/Classification.lean)
contains the proof in Lean 4 with Mathlib. It has no `sorry` and uses only the axioms
`propext`, `Classical.choice` and `Quot.sound`. The prism is
`G □ (⊤ : SimpleGraph Bool)`, `IsWellCovered` is the definition of
`TruthMines/WellCoveredCartesianSquares/Classification.lean` (all maximal independent
sets, in the sense of Mathlib's `Maximal` and `SimpleGraph.IsIndepSet`, have the same
size), and `IsIsolatable G x` says that some independent set `J` has
`{v | v ∉ J ∧ ∀ u ∈ J, ¬G.Adj v u} = {x}`.

| Statement | Lean name |
| :--- | :--- |
| Theorem A | `not_adj_of_isIsolatable_of_isWellCovered_prism` |
| Corollary B | `not_isIsolatable_of_isWellCovered_prism` |
| Proposition 12 | `isWellCovered_prism_of_isolatable_imp_isolated` |
| Theorem C | `isWellCovered_prism_iff`, `isWellCovered_prism_iff_of_connected` |
| Lemma 1 | `not_isWellCovered_of_leaves`, `not_isWellCovered_of_horizontal`, `not_isWellCovered_of_vertical` |
| Lemma 2 | `exists_adj_of_maximal` |
| Lemma 3 | `not_forall_adj_iff` |
| Lemma 4 | `eq_of_adj_of_minimal` |
| Corollary 5 | `eq_of_adj_of_mem` |
| Choice of `Q` | `exists_isolates_maximal_far` |
| Lemma 6 | `exists_isolates_mem`, `exists_unique_adj_of_remote` |
| Remark (★) | `cover_of_remote` |
| Lemma 7 | `exists_remote_not_mem` |
| Lemma 8 | `eq_of_remote_not_mem` |
| Lemma 9 | `not_adj_of_remote_not_mem`, `isolates_swap` |
| Lemma 10 | `exists_mem_adj_remote` |
| Lemma 11 and the end of the proof | `false_of_isolates_of_adj` |
| Proposition 12, step 1 | `exists_exchange`, `exists_smaller_sdiff`, `card_eq_of_maxIndepIn` |
| Proposition 12, step 2 | `exists_adj_layer`, `maxIndepIn_layer`, `card_add_card_isolated` |

The Lean form of Lemma 1 asks a little less than the text: it asks that `S ∪ {p}` is
independent and that every neighbour of a leaf other than `p` has a neighbour in `S`.
When `p` is not in `S`, these two conditions imply that the leaves lie outside `N[S]`.

Check the file from the repository root:

```sh
lake build TruthMines.WellCoveredPrisms.Classification
python3 tools/verify_lean.py --compiled TruthMines/WellCoveredPrisms/Classification.lean
```

## Computer checks

These checks are not part of the proof. They test the proof and the statement on
small graphs. The graphs come from `geng` of nauty 2.8.9 (`geng --version` prints
2.8090).

[`strong_support_certificate.py`](strong_support_certificate.py) follows the proof.
For a triangle-free graph, an isolatable vertex `x` with a neighbour, and every
admissible choice of `Q`, it builds the certificate that the proof gives and checks it
from the definitions. Its assertions are the claims of Lemmas 6, 7, 9 and 10. For
Lemma 10 it asserts that there is exactly one such vertex, which follows from Lemma 8
for the set `J*`. It also checks every certificate that Lemmas 2, 3 and 4 give over
all isolating sets.

```sh
geng -t -q 11 | python3 strong_support_certificate.py
```

[`enumerate_well_covered_prisms.py`](enumerate_well_covered_prisms.py) does not use the
proof. It decides whether a prism is well-covered: it first compares the sizes of five
maximal independent sets found greedily, and if these agree it enumerates all maximal
independent sets. It lists the isolatable vertices of each graph with a well-covered
prism.

```sh
geng -tc -q 13 | python3 enumerate_well_covered_prisms.py
geng -tc -d2 -q 14 0/2 | python3 enumerate_well_covered_prisms.py
geng -tc -d2 -q 14 1/2 | python3 enumerate_well_covered_prisms.py
```

[`independent_check.py`](independent_check.py) shares no code with the other files.
Another model wrote it from the proof text of this file alone; see the section
"Review". For every graph it decides from the definitions whether the prism is
well-covered and which vertices are isolatable, and it checks Theorem C. It also
builds the certificates of Lemmas 2, 3, 4, 8 and 11 and checks the claims of
Corollary 5 and Lemmas 6, 7, 9 and 10, in its own way.

```sh
geng -t -q 10 | python3 independent_check.py
```

[`test_strong_support_certificate.py`](test_strong_support_certificate.py) holds the
tests of the three programs.

### Results of the runs

The runs in this section used the program files of this directory and the Lean file
named above, on one machine. The Python programs and the Lean build ran at low
priority. Where a run used other files, the text says so.

**The proof-following program.** `strong_support_certificate.py` on all triangle-free
graphs with `n` vertices (`geng -t`). A *pair* is a graph with an isolatable vertex
that has a neighbour. A *choice* is a pair with an admissible set `Q`. The column
*local* counts the certificates of Lemmas 2, 3 and 4 over all isolating sets. The
columns "Lemma k" count the choices whose certificate came from that lemma. Every
certificate passed the check and no assertion failed.

| n | graphs | pairs | choices | local | Lemma 2 | Lemma 3 | Lemma 4 | Lemma 8 | Lemma 11 | seconds |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0.02 |
| 3 | 3 | 2 | 2 | 2 | 2 | 0 | 0 | 0 | 0 | 0.02 |
| 4 | 7 | 11 | 11 | 19 | 11 | 0 | 0 | 0 | 0 | 0.03 |
| 5 | 14 | 32 | 34 | 73 | 34 | 0 | 0 | 0 | 0 | 0.03 |
| 6 | 38 | 132 | 153 | 444 | 153 | 0 | 0 | 0 | 0 | 0.05 |
| 7 | 107 | 483 | 595 | 2176 | 594 | 0 | 0 | 0 | 1 | 0.08 |
| 8 | 410 | 2337 | 3094 | 14792 | 3091 | 1 | 0 | 1 | 1 | 0.35 |
| 9 | 1897 | 12942 | 18224 | 111202 | 18194 | 8 | 6 | 6 | 10 | 2.51 |
| 10 | 12172 | 97289 | 145546 | 1142192 | 145207 | 88 | 113 | 36 | 102 | 22.30 |
| 11 | 105071 | 961368 | 1524602 | 15326625 | 1520440 | 1270 | 1647 | 508 | 737 | 281.65 |

For 12 vertices the program ran once, in the version before two changes: that version
did not assert the first claim of Lemma 6, and it asserted in addition that every vertex
of `Y` has an arrow that points to it. It read 1262180 graphs with 13025829 pairs,
21888352 choices and 282128519 local certificates. Every certificate passed the check
and no assertion failed. The certificates came from Lemma 2 (21821748), Lemma 3 (22048),
Lemma 4 (29013), Lemma 8 (6456) and Lemma 11 (9087). The run took 4869 s. A later
count with `geng -t -u 12` gave the same number of graphs.

**The independent program.** `independent_check.py` on the same graphs. The run for 11
vertices was made separately, after the others. It reported no failure. In particular
Theorem C holds for every triangle-free graph with at most 11 vertices.

| n | graphs | well-covered prisms | pairs | choices | certificates in (c) | Lemma 2 | Lemma 3 | Lemma 4 | Lemma 8 | Lemma 11 | seconds |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0.04 |
| 2 | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0.05 |
| 3 | 3 | 2 | 2 | 2 | 2 | 2 | 0 | 0 | 0 | 0 | 0.04 |
| 4 | 7 | 3 | 11 | 11 | 19 | 11 | 0 | 0 | 0 | 0 | 0.05 |
| 5 | 14 | 4 | 32 | 34 | 73 | 34 | 0 | 0 | 0 | 0 | 0.04 |
| 6 | 38 | 5 | 132 | 153 | 444 | 153 | 0 | 0 | 0 | 0 | 0.05 |
| 7 | 107 | 6 | 483 | 595 | 2176 | 594 | 0 | 0 | 0 | 1 | 0.11 |
| 8 | 410 | 8 | 2337 | 3094 | 14792 | 3091 | 1 | 0 | 1 | 1 | 0.52 |
| 9 | 1897 | 9 | 12942 | 18224 | 111202 | 18200 | 7 | 1 | 6 | 10 | 4.52 |
| 10 | 12172 | 12 | 97289 | 145546 | 1142192 | 145336 | 56 | 16 | 36 | 102 | 44.50 |
| 11 | 105071 | 15 | 961368 | 1524602 | 15326625 | 1522546 | 655 | 156 | 508 | 737 | 756.09 |

The two programs report the same numbers of pairs, of choices and of local
certificates for every `n` from 2 to 11, and the same numbers of proofs that end
at Lemma 8 and at Lemma 11. They divide the remaining choices differently among
Lemmas 2, 3 and 4, because they search in a different order; the sums agree.

The numbers of well-covered prisms in this table also agree with the next table. A
prism is well-covered exactly when the prism of every component is. Up to 10 vertices
the connected triangle-free graphs with a well-covered prism are `K_1`, `K_2`, `C_5`
and one graph with 8 vertices, and the column counts the ways to write `n` as a sum of
parts 1, 2, 5 and 8. For 11 vertices there are 13 such sums and two connected graphs,
15 in all.

**The enumeration.** `enumerate_well_covered_prisms.py` on all connected triangle-free
graphs with `n` vertices (`geng -tc`). No graph has a well-covered prism and an
isolatable vertex.

| n | graphs | well-covered prisms | of these with an isolatable vertex | graph6 | seconds |
| ---: | ---: | ---: | ---: | :--- | ---: |
| 2 | 1 | 1 | 0 | `A_` | 0.02 |
| 3 | 1 | 0 | 0 |  | 0.03 |
| 4 | 3 | 0 | 0 |  | 0.03 |
| 5 | 6 | 1 | 0 | `DUW` | 0.03 |
| 6 | 19 | 0 | 0 |  | 0.03 |
| 7 | 59 | 0 | 0 |  | 0.02 |
| 8 | 267 | 1 | 0 | ``GCQb`o`` | 0.04 |
| 9 | 1380 | 0 | 0 |  | 0.05 |
| 10 | 9832 | 0 | 0 |  | 0.23 |
| 11 | 90842 | 2 | 0 | ``J?`@C`WN?{?``, ``J?`D@POd?{?`` | 2.41 |
| 12 | 1144061 | 1 | 0 | ``K?`DA`gd?{Dg`` | 30.51 |
| 13 | 19425052 | 1 | 0 | ``L?`DE`gl@YJODg`` | 542.79 |

For 14 vertices the program ran on the connected triangle-free graphs with minimum
degree at least 2 (`geng -tc -d2`), in two parts. Corollary 3.7 of the 2018 paper
covers minimum degree 1. This run was made once, before the other runs, with the same
program file. It read 136239890 + 127308447 = 263548337 graphs in 4084 s and 3831 s. A
later run of `geng` that only counts (`-u`) gave the same two numbers, so the program
read every graph of both parts.
Five of them have a well-covered prism, and none of the five has an isolatable vertex:
`M?AA@?OaAWDoFoBw?`, `M?AA@AOQ@gAga_Bg?`, `M?AA@AODAOPOJgBw?`, `M?AA@AODAODOaoBw?`,
`M?AA@AODAOTOBgao?`.

**Tests and the Lean file.** `python3 -m pytest -q` in this directory: 37 passed.
`lake build TruthMines.WellCoveredPrisms.Classification`: exit code 0 and no errors.
The log holds one notice of Lake for each of the five Mathlib imports of the file
("designed for use with the module system") and no warning about the Lean code.
`tools/verify_lean.py --compiled`: passed, 50 theorems, no
`sorry`, axioms `propext`, `Classical.choice` and `Quot.sound` only. The build and the
audit were repeated after a last change to two docstrings of the Lean file.
`tools/check_records.py`: the prior-work records are complete.

## Review

Two models of other vendors checked this work. Neither built the Lean file; the build
and the audit above are the check of the Lean file.

- GPT (gpt-6.2-sol, reasoning effort high) refereed the text of this file up to the
  section "Formal proof", together with the Lean files. It gave the verdict "correct"
  for Lemmas 1, 2 and 4 to 11, Corollary 5, Remark (★), the choice of `Q`, the end of
  the proof of Theorem A, Corollary B, both steps of Proposition 12, Theorem C and
  Corollary D. It gave "gap" for Lemma 3: the proof did not say that `S` is
  independent. That sentence is now in the proof. It reported that the three Lean
  definitions and the five Lean theorems state the same as the text. It found that a
  sentence of the section "Formal proof" about the Lean form of Lemma 1 was false when
  `p` is in `S`; the sentence is corrected. It was asked to write
  `independent_check.py` from that text alone. Its folder also held the Lean files and
  lists of small graphs, and none of the Python files of this directory. The file is
  here unchanged. "PROOF.md" in its docstring is the name under which the text was
  given.
- Gemini (Gemini 4 Neon, Medium) read this file up to the commands of the section
  "Computer checks", the Lean files, `strong_support_certificate.py`,
  `enumerate_well_covered_prisms.py` and `literature-notes.md`, and ran nothing. It
  reported "holds" for the definitions, the Lean statements and the table of the
  section "Formal proof", the proof text, and the wording about earlier work. It
  reported "does not hold" for the match between `strong_support_certificate.py` and
  the proof: the program asserted only the second claim of Lemma 6, asserted more than
  Lemma 10 states, and asserted one fact that Lemmas 6 to 10 do not state. The program
  now asserts both claims of Lemma 6 and not the extra fact, and the section "Computer
  checks" says in which form it asserts Lemma 10. Gemini also found the false sentence
  about Lemma 1. It noted that this file gave the limits of the search only by a
  pointer and did not repeat the convention on girth. Both are now stated here.

- Gemini read this file a second time in its state after these changes, together
  with the outputs of the runs and the two reports. It reported that every number and
  graph6 string in the section "Results of the runs" equals the outputs, that the
  sentences changed after the first reviews hold, and that the greedy test of
  `enumerate_well_covered_prisms.py` cannot reject a well-covered prism. It listed
  defects of wording: this file said that Proposition 12 repeats the proofs of the
  paper although the proof of Theorem 3.9 could not be read in full, it gave a wrong
  place for the name "PROOF.md", and it wrote graph6 strings that contain backticks
  in single code spans. These are corrected, and two docstrings of the Lean file were
  changed to match. No other model has read these last corrections.

Before the proof was found, GPT (same model and effort) was asked for a proof of the
conjecture. It returned partial results and no proof. Its answer contains the
certificate of Lemma 3, with the same set `S` and the same leaves. The record of the
work does not show whether Lemma 3 was taken from that answer or found apart from it.
