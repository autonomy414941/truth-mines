# Cubic graphs whose list chromatic index is 3 but whose edge-paintability index is 4

Let $G_8$ be $K_{3,3}$ with one vertex truncated, that is, replaced by a triangle. Then:

$$\chi'(G_8) = \chi'_\ell(G_8) = 3 < 4 = \chi'_P(G_8).$$

- $\chi'$ is the chromatic index.
- $\chi'_\ell$ is the list chromatic index.
- $\chi'_P$ is the edge-paintability index (on-line list chromatic index).

All claims below are computer-assisted and certified, except the census marked as such.

- **$G_8$ is not edge 3-paintable.** This disproves the *On-line List Edge Coloring Conjecture* $\chi'_P(G) = \chi'(G)$ that U. Schauz names in "The tournament scheduling problem with absences", *European J. Oper. Res.* 254 (2016) 746–754 (`arXiv:1509.00488`). He calls it "the on-line strengthening of the long-standing List Edge Coloring Conjecture".
- **Three class 1 cubic graphs on 10 vertices behave the same way.** They are $K_{3,3}$ with two vertices truncated (on the same side, or on opposite sides) and $K_{3,3}$ with one vertex replaced by a prism minus a vertex.
- **So does a cubic graph of girth 5 on 12 vertices** without nontrivial 3-edge cuts (`` K?ABEagE`gH_ ``). So the gap does not depend on triangles, twin vertices or small edge cuts.
- **Every cubic graph on at most 10 vertices satisfies the List Edge Coloring Conjecture** (LECC), $\chi'_\ell = \chi'$.
  - Schauz's Alon–Tarsi search could not settle the zero-sum graphs among them ("Computing the list chromatic index of graphs", *J. Discrete Algorithms* 52–53 (2018) 182–191; `arXiv:1705.00484`, §4.1): $G_8$ on 8 vertices, and five cubic graphs on 10 vertices.
  - E. Vítková's bachelor thesis (Charles University, accepted 9 September 2026, `http://hdl.handle.net/20.500.11956/213325`) verified all cubic graphs on at most 8 vertices, $G_8$ included, with Z. Dvořák's strengthening of the Alon–Tarsi method (`arXiv:2301.06571`). It reports that for some 10-vertex graphs its constraints gave no result within two days of computation.
  - We found no earlier verification of the 10-vertex case.

In the sources consulted (see `prior-work.md` and `mining/prior-work/list-edge-coloring-conjecture.md`), no graph was known with $\chi'_P > \chi'$. Zhu separated on-line and ordinary choosability for vertex colouring (some $K_{6,q}$ are 3-choosable but not on-line 3-choosable); we found no such separation for a line graph.

## Lean formalization

[`TruthMines/OnlineListEdgeColouring/`](../../TruthMines/OnlineListEdgeColouring/) proves the claims about $G_8$ in Lean 4 from Mathlib's `SimpleGraph`, with no `sorry`, no `native_decide` and no axioms beyond `propext`, `Classical.choice` and `Quot.sound`.

- `Defs.lean` defines choosability, the paint game (an inductive predicate: Painter has an answer to every move of Lister), $\chi'$, $\chi'_\ell$, $\chi'_P$, the conjecture and $G_8$.
- `Main.lean` proves `G8_separation` ($G_8$ is cubic, $\chi' = \chi'_\ell = 3$, $\chi'_P = 4$) and `not_onlineListEdgeColouringConjecture`.
- `ListerCertificate.lean` and `Choosability.lean` hold the data of `lister-strategy.txt` and `nullstellensatz-witnesses.txt`, and the kernel checks them; the witnesses are used through Mathlib's Combinatorial Nullstellensatz.
- `KernelOrientation.lean` proves 4-paintability by the kernel method. It uses an orientation of $L(G_8)$ with out-degrees at most 3 in which every induced subgraph has a kernel. With out-degrees at most 2 no such orientation exists (see below).
- `Game.lean` also proves that a $k$-paintable graph is $k$-choosable.

`check_lean_data.py` checks that the data in the Lean files are those of the certificate files.

## Definitions

**The paint game.** It is played on a graph $H$, each vertex $v$ holding $t(v)$ tokens.

1. In each round Lister marks a nonempty set $M$ of uncoloured vertices.
2. Each vertex of $M$ loses a token.
3. Painter colours an independent subset of $M$.
4. Lister wins as soon as an uncoloured vertex has no token. Painter wins when every vertex is coloured.

$H$ is $t$-paintable if Painter has a winning strategy (Schauz, *Electron. J. Combin.* 16 (2009) #R77; X. Zhu, *Electron. J. Combin.* 16 (2009) #R127). A graph $G$ is edge $k$-paintable if $L(G)$ is $k$-paintable with $k$ tokens on every vertex, and $\chi'_P(G)$ is the least such $k$.

Paintability implies choosability: offering colour $c$ amounts to marking $\{v : c \in L(v)\}$. Hence $\chi' \le \chi'_\ell \le \chi'_P$.

## The graph

The vertices are $u_1, u_2, w_1, w_2, w_3, t_1, t_2, t_3$, labelled $0, \dots, 7$ in the scripts. The edges, in script order:

$$u_1w_1,\ u_1w_2,\ u_1w_3,\ u_2w_1,\ u_2w_2,\ u_2w_3,\ w_1t_1,\ w_2t_2,\ w_3t_3,\ t_1t_2,\ t_2t_3,\ t_1t_3.$$

- $G_8$ is cubic, non-bipartite and non-planar (contracting the triangle gives $K_{3,3}$).
- Its graph6 string is `GCY^B_` in the labelling produced by nauty's `geng`.
- It has exactly two 3-edge-colourings up to renaming colours, as $K_{3,3}$ does: truncation preserves the count. The two have opposite Pfaffian signs, so the signed one-factorization sum vanishes. The Alon–Tarsi / Ellingham–Goddyn method therefore says nothing, which is why Schauz's search left $G_8$ open.
- The vertices $u_1, u_2$ are non-adjacent twins of odd degree. Schauz names such a twin pair as the simplest cause of a vanishing signed sum in small zero-sum graphs.

## $G_8$ is not edge 3-paintable

`lister-strategy.txt` is a winning strategy for Lister on $L(G_8)$ with three tokens per vertex. Each line is a game state: a vertex mask $U$ of uncoloured vertices of $L(G_8)$, followed by the tokens. There are two kinds of line:

- **`M U X t…`:** Lister marks $X$. For every independent $I \subseteq X$, either a vertex of $X \setminus I$ runs out of tokens, or the next state is certified.
- **`R U W t…`:** the state restricted to $W \subsetneq U$, with the same tokens, is certified. Lister then never marks a vertex outside $W$.

Two monotonicity facts let the checkers compare states:

1. Painter does no better when some uncoloured vertices are added to a state.
2. Painter does no better when some tokens are removed.

**`verify.py`** answers Painter's moves with maximal independent sets. If $I \subseteq J$, the state after $J$ is the state after $I$ restricted to $U \setminus J$. Every certified step lowers $|U| + \sum t$, so the certificate is well founded.

**`independent.py`** reads the same file on the edges of $G_8$. Painter may colour any matching inside the marked set. The checker then looks for a certified state on a subset of the remaining edges with at least as many tokens on each. So the actual game state always contains a certified state. Every actual round lowers the number of uncoloured edges plus tokens, so the game ends, and it cannot end with every edge coloured.

The certificate has 271 states. Lister opens by marking the three edges at $u_2$; Painter can colour at most one of them.

**`verify_paint_search.py`** rederives the result without the certificate. It runs an exhaustive search in pure Python and finds:

- $L(G_8)$ is not 3-paintable but is 4-paintable, so $\chi'_P(G_8) = 4$. The upper bound also follows from Schauz's paintability version of Shannon's bound, $\lfloor 3\Delta/2 \rfloor$.
- $L(G_8 - e)$ is 3-paintable for every edge $e$, so $G_8$ is edge-critical.

The search uses two standard reductions:

- A vertex with more tokens than uncoloured neighbours can be coloured last.
- Components are played separately.

The same solver first reproduces known cases:

- $C_5$ and $\theta_{2,2,4}$ are not 2-paintable (Zhu, Theorem 15).
- $C_6$ and $\theta_{2,2,2}$ are 2-paintable.
- $K_4$ is not 3-paintable.
- $L(K_4)$ and $L(K_{3,3})$ are 3-paintable.

`paint_game.c` is the C version of the same search, and it wrote `lister-strategy.txt`.

## $G_8$ is 3-edge-choosable

Let $H = L(G_8)$ and fix a list assignment $L$ with $|L(v)| = 3$. For a colour $a$ let $S_a = \{v : a \in L(v)\}$.

**Reduction.** Suppose some nonempty independent $I \subseteq S_a$ satisfies the following: in $H - I$, the graph polynomial $\prod_{xy \in E(H - I)} (x_x - x_y)$ has a nonzero coefficient at a monomial $x^d$ with

- $d_v \le 1$ on $N(I) \cap S_a$, and
- $d_v \le 2$ elsewhere.

Then $H$ is $L$-colourable. Colour $I$ with $a$, delete $a$ from the lists of $N(I)$, and finish by the Combinatorial Nullstellensatz.

Call a vertex set $S$ *admissible* if no such $I \subseteq S$ exists. In an uncolourable assignment every colour class $S_a$ is admissible, and every vertex lies in exactly three classes.

**Computation.**

- Exactly ten sets are admissible:
  - the eight vertex stars of $G_8$;
  - the triangle $\{t_1t_2, t_2t_3, t_1t_3\}$;
  - the triangle together with its pendant edges $w_jt_j$.
- Only six multisets of admissible sets cover every edge exactly three times. Each of the six assignments has a proper colouring. For example:
  1. Take the three stars at $u_1$, the three stars at $u_2$ and three copies of the triangle with its pendant edges.
  2. Colour the triangle with its three colours.
  3. Give each pendant edge the colour of the opposite triangle edge.
  4. Colour the edges at $u_1$ and the edges at $u_2$ from their own three colours.

`verify.py` computes the admissible sets by expanding the polynomials (exponents capped at 2) and enumerates the covers.

`independent.py` works from `nullstellensatz-witnesses.txt`, which lists 64 pairs $(I, d)$:

- It recomputes each coefficient as a signed count of orientations of $H - I$ with out-degrees $d$.
- It checks that the 64 witnesses rule out all $2^{12} - 11$ non-admissible nonempty sets.
- It finds and colours the six covers by brute force.

`nullstellensatz_witnesses.py` regenerates the witness file. The reduction is a variant of Dvořák's use of further coefficients of the graph polynomial to constrain bad list assignments (`arXiv:2301.06571`). Before $G_8$, the pipeline in `verify.py` is run on graphs whose answers are known:

- $K_{2,4}$, $K_{3,3}$ and $C_5$ are not 2-choosable.
- $\theta_{2,2,4}$ is 2-choosable.
- $K_4$ is not 3-choosable.
- $L(K_{3,3})$ is 3-choosable.

## Cubic graphs on at most 10 vertices

`verify_small_cubic_graphs.py` (about 5 s) covers every connected cubic graph on at most 10 vertices, and one graph on 12 vertices. It works through them in six steps:

1. **The lists are complete.** It lists 1, 2, 5 and 19 graphs on 4, 6, 8 and 10 vertices, the counts of OEIS A002851. The graphs of each order have pairwise distinct invariants (closed walks and distance distributions at each vertex). It also builds $K_{3,3}$, $G_8$, the three modifications of $K_{3,3}$ and the Petersen graph, and finds each among the listed graphs.
2. **Class 1 and the Alon–Tarsi coefficient.** 25 graphs are 3-edge-colourable. For 18 of them the coefficient of $\prod_e x_e^2$ in the graph polynomial of the line graph is nonzero, so they are 3-edge-choosable. A frontier dynamic program computes the coefficients; it is first checked against direct expansion. The coefficient is $\pm 6$ times the signed one-factorization sum.
3. **The seven zero-coefficient graphs.** They are $K_{3,3}$, $G_8$ and the five zero-sum graphs on 10 vertices. For each, `cubic-choosability-witnesses.txt` gives Nullstellensatz witnesses for the reduction above, and the checker confirms the following:
   - every witness coefficient is nonzero;
   - every colour class outside the listed sets is ruled out by a witness, so the listed sets include all admissible classes;
   - every list assignment built from the listed sets is colourable.

   | graph | listed classes | witnesses | assignments checked |
   | :--- | ---: | ---: | ---: |
   | $K_{3,3}$ | 6 | 59 | 4 |
   | $G_8$ | 10 | 144 | 6 |
   | bipartite, 10 vertices | 26 | 442 | 10,254 |
   | non-bipartite, 10 vertices | 27 | 298 | 654 |
   | $K_{3,3}$, a vertex replaced by a prism minus a vertex | 21 | 224 | 28 |
   | $K_{3,3}$, two vertices truncated on opposite sides | 16 | 295 | 16 |
   | $K_{3,3}$, two vertices truncated on the same side | 17 | 285 | 24 |
4. **The two class 2 graphs.** These are the Petersen graph and a graph with a bridge. An exponent vector $d \le 3$ with a nonzero coefficient makes them 4-edge-choosable, so $\chi'_\ell = 4 = \chi'$.
5. **The girth-5 graph on 12 vertices.** The checker confirms the structure: cubic, class 1, girth 5, every vertex set with at least two vertices on each side sends at least four edges across, and the signed sum is 0. Its witnesses rule out every colour class outside 20 listed sets, and no list assignment can be built from those (each vertex of the line graph would need to lie in exactly three of them). So it is 3-edge-choosable.
6. **Lister strategies.** `cubic-lister-strategies.txt` gives winning Lister strategies with three tokens for the three class 1 graphs on 10 vertices that are not edge 3-paintable (760, 1040 and 430 states) and for the girth-5 graph (2215 states). They use the format of `lister-strategy.txt`, which is checked again too. For these five graphs an exponent vector $d \le 3$ with a nonzero coefficient gives edge 4-paintability by Schauz's paintability Nullstellensatz. So $\chi'_P = 4$.

Disconnected cubic graphs on at most 10 vertices have smaller cubic components. So every cubic graph on at most 10 vertices satisfies the LECC. The graphs $G_8$, `` I?`bfAWF? ``, `` I?`amQoM? `` and `ICOedO[X?` have $\chi'_\ell = 3 < 4 = \chi'_P$.

`small_cubic_certificates.py` regenerates both data files. It needs `choosability_witnesses` (from `choosability_witnesses.c`, which expands each polynomial with exponents capped at 2) and `paint_game`.

## The kernel method cannot reach $G_8$

Galvin's kernel method gives edge $k$-paintability from a kernel-perfect orientation of $L(G)$ with out-degrees below $k$. Every clique of a kernel-perfect orientation is transitive. In a line graph the cliques are the vertex stars and the triangles, so:

- The star at $v$ ranks its edges, $r_v$.
- The out-degree of $e = uv$ is $r_u(e) + r_v(e)$.
- For a $k$-regular graph, summing over edges forces $r_u(e) + r_v(e) = k - 1$.

`verify_clique_orientations.py` searches all such rankings with transitive triangles:

- They exist for $K_{3,3}$ and the cube.
- They do not exist for $G_8$, as its non-paintability requires.
- They do not exist for $K_4$, $K_6$ and $K_8$ either. This extends J. McDonald's theorem that $L(K_n)$, $n \ge 4$, has no proper Galvin orientation (`arXiv:1508.01820`, Theorem 5) to all orientations at these orders.

## Schauz's weaker conjecture on $G_8$

In the same paper Schauz conjectures (Conjecture 3.2) that the on-line $t$-avoiding chromatic index satisfies $\chi^t_{OL}(G) = \chi'(G) + 2t$ for every loopless multigraph $G$ with at least one edge and every $t \ge 0$. He notes that this follows from the on-line conjecture.

`verify_absences.py` implements his Definition 3.1. It finds the conjectured values $\chi^t_{OL} = 3 + 2t$ for $t = 0, 1$ on $K_4$, $K_{3,3}$, the prism and $G_8$. Run with `--t2`, it also gives $\chi^2_{OL}(G_8) = 7$ (about ten minutes). So $G_8$ satisfies Conjecture 3.2 for $t \le 2$; larger $t$ were not checked.

## Census of small graphs (C solver, not rerun by the verifiers)

| graphs | class 1 | signed sum 0 | not edge 3-paintable |
| :--- | ---: | ---: | :--- |
| connected, maximum degree exactly 3, $4 \le n \le 7$ | 94 | — | none |
| connected, maximum degree exactly 3, $n = 8$ | 185 | — | $G_8$ only |
| connected cubic, $n = 10$ | 17 | 5 | 3 |
| connected cubic, $n = 12$ | 80 | 22 | 15 |

- **Signed sum.** A nonzero signed sum forces edge 3-paintability (Schauz's paintability Nullstellensatz, *Electron. J. Combin.* 17 (2010) #R176). So only zero-sum graphs can fail, but a zero sum is not enough:
  - $K_{3,3}$ is zero-sum and paintable (Galvin's theorem, on-line form in Schauz 2009).
  - On 10 vertices, the bipartite zero-sum graph and one non-bipartite zero-sum graph are edge 3-paintable.
- **Edge-critical.** $G_8$ and the three 10-vertex examples become edge 3-paintable when any single edge is deleted.
- **The List Edge Coloring Conjecture on 12 vertices.** All 85 connected cubic graphs on 12 vertices satisfy it:
  - 5 class 2 graphs, by a nonzero coefficient with exponents at most 3;
  - 58 class 1 graphs with a nonzero coefficient at $\prod_e x_e^2$;
  - the 7 zero-sum graphs that are edge 3-paintable;
  - the 15 that are not, by the reduction. `choosability_witnesses` lists 20 to 69 classes, and 0 to 5,471,616 list assignments per graph are coloured.

  `small_cubic_certificates.py --order 12` repeats this. These 15 graphs have $\chi'_\ell = 3 < 4 = \chi'_P$; only the girth-5 one is certified by the verifiers.
- **Structure of the 12-vertex examples.** Thirteen of the 15 are $K_{3,3}$ with vertices replaced by a cubic graph minus a vertex. Two are not: the girth-5 graph, and `` K?`CPag[?kGg ``, which has three triangles but no twins. One non-bipartite graph of the $K_{3,3}$ replacement type, `` K?ABBb_e?[B_ ``, is edge 3-paintable.

Reproduce with `paintability_census.py` (`max-degree-3 8` and `cubic 4 6 8 10 12`). It needs nauty's `geng` and `paint_game` compiled from `paint_game.c`.

## Files

- `verify.py` (under a second): colourings and signs of $G_8$, its Lister strategy, offline choosability.
- `independent.py` (about 5 s): the same three claims by different code.
- `verify_paint_search.py` (25–50 s): exhaustive search, edge-criticality of $G_8$, calibration.
- `verify_small_cubic_graphs.py` (about 5 s): the LECC for all cubic graphs on at most 10 vertices, the girth-5 example, and the Lister strategies.
- `verify_absences.py` (about 10 s): Schauz's Conjecture 3.2 for $t \le 1$.
- `verify_clique_orientations.py` (about 10 s): the kernel method cannot reach $G_8$, $K_4$, $K_6$, $K_8$.
- `lister-strategy.txt`, `cubic-lister-strategies.txt`, `nullstellensatz-witnesses.txt`, `cubic-choosability-witnesses.txt`: certificates.
- `paint_game.c`, `choosability_witnesses.c`, `nullstellensatz_witnesses.py`, `small_cubic_certificates.py`, `paintability_census.py`: generators.
- `check_lean_data.py` (under a second): the Lean data are the certificates above.
- `prior-work.md`: prior-art check.

Run each verifier with `python3 -E -B -O <file>`.
