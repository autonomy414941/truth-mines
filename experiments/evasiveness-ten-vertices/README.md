# Fixed-point certificates for nonevasive graph complexes on ten vertices

A monotone graph property on `n` vertices is *evasive* when every decision tree for it asks,
on some input, about all `n(n−1)/2` possible edges. The evasiveness conjecture (Aanderaa, Karp
and Rosenberg) says that every nontrivial monotone graph property is evasive. It is proved
when `n` is a prime power and when `n = 6`. Ten vertices is the smallest open case
(Ángel and Borja, arXiv:1603.04412, abstract).

This folder does not decide the case of ten vertices, and the values that it proves are not
new.

## Earlier work and what this folder adds

Earlier work, with quotations in `literature-notes.md`:

- **Engström** (arXiv:math/0512421, 2005): the values of a counterexample on the transitive
  graphs with ten vertices form one of six columns, named A, A*, B, B*, C and C*.
- **Ángel and Borja** (arXiv:1603.04412): five possible types of a counterexample remain,
  the order ideals `I_k` for `k = 2, 4, 5, 6, 8`.
- **`karp10-partial`** (L. Marshall, folder `results/karp10-partial` of the GitHub repository
  `LeeMarshall1113/ai-math-results`, committed on 13 November 2026; made with an AI model,
  not peer reviewed, with certificates and a replay program). It states: only type 5
  remains; the property contains every disconnected graph and no graph with disconnected
  complement; it contains nine explicit graphs and none of their complements; its values on
  32 classes of graphs form one of eight patterns; it is not self-dual. Its note also
  reports, as solver output that its replay does not cover, 0/1 assignments for all eight
  patterns that satisfy a large system of further fixed-point conditions.
- **arXiv:2612.00750** (2 December 2026, appendix): its authors report that their agents
  prove that a counterexample property "must hold on `K_{5,5}` and fail on `2K_5`", which
  leaves type 5. That statement is about a monotone increasing property. For the graphs
  without the property, which are the faces here, it says: `2K_5` is a face and `K_{5,5}` is
  none. We did not see a proof or a proof file for this.

So `karp10-partial` gives a proof of the reduction to type 5, with certificates and a program
that replays them, and arXiv:2612.00750 reports one. The eight patterns are due to
`karp10-partial`. Every value that the certificates of this folder force follows from the
statements of `karp10-partial` ([details](#relation-to-karp10-partial)). That conditions of
this kind leave all eight patterns possible is reported there as well, before this work. We
found `karp10-partial` only when this work was almost complete, and we did not run its replay
program.

What this folder adds:

1. **An error in the proof of a lemma of Engström.** The group in the proof of his Lemma T4
   does not have the orbits that the proof states, and no group has them. The printed proof
   of the six-column theorem uses the equation of the lemma. We give the equation that the
   group does give. The theorem itself stays true ([section](#the-lemma-of-engström)). We
   found no earlier mention of the error in the material listed in `literature-notes.md`.
2. **Stored solutions of a system with four questions.** Our larger system has fewer groups
   than the systems of `karp10-partial`, but it follows the decision tree for four questions
   and uses the homology modulo `p` of every fixed complex of its groups of prime power
   order. It has a 0/1 solution for each of the eight patterns. New are only this system,
   the eight stored solutions and a program that decides without a solver whether given
   values satisfy the system. So this system, too, excludes neither type 5 nor any pattern
   ([section](#a-larger-system)).
3. **A kernel-checked proof of the finite step.** Lean 4 proves that the fixed-point
   statements force 122 values, among them that `2K_5` is a face and `K_{5,5}` is none. The
   fixed-point theorems are hypotheses of the Lean theorems, not axioms.
4. **A second derivation.** The certificates are checked by two programs that share no code.
   We found the certificates before we knew of `karp10-partial`. That is our account of the
   history; the files cannot show it.

The arguments below were written by an AI model and read by other AI models. To our
knowledge no person has checked them.

## Definitions

Graphs have the vertices 0, ..., 9 and 45 possible edges. A *graph complex* `Δ` is a set of
graphs that is closed under isomorphism and under taking subgraphs. Its members are its
*faces*. `Δ` is *nontrivial* when the graph without edges is a face and the complete graph is
not. `Δ` is *nonevasive* when some decision tree decides whether a graph is a face and asks
about fewer than 45 edges on every input. A counterexample to the conjecture for ten vertices
is a nontrivial nonevasive graph complex: for a monotone increasing property, the graphs
without the property form a graph complex.

`x_c` is 1 when the graphs of the isomorphism class `c` are faces and 0 otherwise. `G_J` is
the circulant graph with the jumps `J`: `a` and `b` are adjacent when `a − b` or `b − a` is in
`J` modulo 10. `P` is the Petersen graph and `P̄` its complement. `i_J`, `i_P` and `i_P̄` are
the values `x` of these graphs. `2K_5 = G_{2,4}` and `K_{5,5} = G_{1,3,5}`.

`statement.md` defines the states of a group (`root`, and `link` and `deletion` of an edge
that the group fixes), the Euler sum and the fixed complex of a state, and the three
hypotheses (exact, modular, homology).

## Results

Results 1 to 6 are about a nontrivial graph complex `Δ` on ten vertices (six in Result 6)
that satisfies the hypotheses of `statement.md` for the groups and states of the named
certificate. [Why a nonevasive complex satisfies the hypotheses](#why-a-nonevasive-complex-satisfies-the-hypotheses)
gives the argument and its sources.

1. **Level-one system.** `level-one-ten.json` has 63 groups with at most five orbits on the
   edges, 202 classes, 51 exact equations, 50 congruences and 965 subgraph relations. The
   system has exactly 650 solutions. 122 classes have the same value in all of them: 61
   faces and 61 graphs that are no faces.
2. **Four equations.** `two-k5-core.json`: four exact equations (groups of order 56, 80, 100
   and 192) and seven subgraph relations force that `2K_5` is a face and that `K_{5,5}` is
   none.
3. **Three refutations.** No `Δ` has `i_13 = 1` (`refutation-g13-face.json`, six equations).
   No `Δ` has `i_13 = 0` and `i_12 = 0` (`refutation-column-c.json`). No `Δ` has `i_125 = 1`
   and `i_245 = 1` (`refutation-column-c-star.json`). The last two certificates use the root
   equations of a group of order 5 and a group of order 80 and the homology statement for
   the group of order 5 (four and nine entries).
4. **Columns.** The 650 solutions show six columns of values on the 20 transitive graphs of
   Engström's table: B and B* (81 solutions each), C and C* (159 each) and two columns that
   are not in his table (85 each), both with `i_13 = 1`. His columns A and A* do not occur.
   With Result 3, only B and B* remain. `column-outcomes.tsv` lists the columns; the order
   of the 20 values is that of `NAMES` in `transitive_graphs.py`.
5. **Engström's lemma.** See [the section below](#the-lemma-of-engström).
6. **Six vertices.** `root-smith-six.json`: the root equations of 50 groups have two
   solutions, and two homology entries exclude both. So the known case of six vertices
   follows from root states alone, without links and deletions.
7. **The larger system has a solution for every pattern.** See
   [A larger system](#a-larger-system).

### Relation to `karp10-partial`

- All 122 values of Result 1 follow from its statements: 57 of the 61 faces are disconnected
  graphs and 4 are subgraphs of its nine graphs; 57 of the 61 other graphs have a disconnected
  complement and 4 contain the complement of one of the nine graphs. We checked this with
  the representatives of its file `note/z5_patterns.json`.
- Results 2 and 3 follow as well: `2K_5` is disconnected, the complement of `K_{5,5}` is
  disconnected, `G_{1,3}` is the complement of `K_5 □ K_2 = G_{2,4,5}`, `G_{1,2}` is the square
  of `C_10`, and `G_{1,2,5}` is isomorphic to the complement of `G_{1,2}`. Its proof of the
  eight patterns uses means of the same kind as our certificates for the columns C and C*:
  the homology modulo 5 of the fixed complex of a group of order 5, and the equations of
  two further groups (there of order 80 and 160, here one of order 80).
- The conclusion of Result 4, that only the columns B and B* remain, follows from its eight
  patterns together with its statement on disconnected graphs: the patterns 1 to 4 give
  column B and the patterns 5 to 8 give column B*. The nine graphs alone do not give this.
  Its note cites Engström's theorem in the introduction. We did not find the conclusion
  about the columns there.
- Result 6: its note reports that a system of its kind has no solution for six vertices and
  needs the link equations there. Result 6 uses root states only, with the homology
  statement.
- Result 7: its note reports solver assignments for all eight patterns
  ([comparison](#a-larger-system)). Result 7 is the same kind of statement for another
  system.

`verify_ten_vertices.py` tests the first and the third item with the 32 representatives and
the eight patterns of `karp10-partial-patterns.json`.

## The lemma of Engström

The paper has six lemmas, with the TeX labels `lemma:T24`, `lemma:T1`, `lemma:T4`,
`lemma:T6`, `lemma:T8` and `lemma:T18`. Lemma T4 states

    2 i_2 + i_13 − i_24 − 2 i_25 − 2 i_123 − i_135 + i_245 + 2 i_1235 = 0.

Its proof takes the group `Γ` generated by `(1 3 5 7 9)(2 4 6 8 10)` and
`(1 2 9 8)(3 6 7 4)(5 10)` and states that the orbits of `Γ` on the edges are `G_{1,3}`,
`G_2`, `G_4` and `G_5`.

- The second generator maps the edge `{1, 3}` of `G_2` to `{2, 6}`, an edge of `G_4`. So
  `G_2` and `G_4` are not unions of orbits of `Γ`.
- The orbits of `Γ` are `G_{1,3}`, `G_5` and two graphs with ten edges: a pentagon on the odd
  vertices with a pentagram on the even vertices, and the same with odd and even exchanged.
- The union of one of these two graphs with `G_5` is a Petersen graph, where the lemma has
  the prism `G_{2,5}`. The Euler characteristic of the fixed complex of `Γ` gives the
  equation of the lemma with `i_P` in the place of `i_25` and `i_P̄` in the place of `i_123`,
  once `i_5 = 1` and `i_1234 = 0` are used.
- No other choice of group repairs the proof: a permutation that keeps `G_2` and `G_5` keeps
  `G_1`, so in a group with the orbits `G_2` and `G_5` the graph `G_{1,3}` is not an orbit.
  Exactly 20 permutations keep `G_2` and `G_5`.

The printed proof of the six-column theorem uses Lemma T4 in its third case to get
`i_123 = 0` and `i_25 = 1`. Of the two columns outside the table, one has `i_25 = 0` and the
other has `i_123 = 1`. Among the 650 solutions of the level-one system, the printed equation
of Lemma T4 fails in 170: these are the solutions with one of the two columns outside the
table. The corrected equation and the printed equations of the other five lemmas hold in all
650. So the six equations, with Lemma T4 corrected, and the subgraph relations do not exclude
the two columns outside the table. For the other five lemmas we tested only the printed
equations; we did not check their proofs. Two misprints there do not touch the equations. In
the proof of Lemma T8 a comma is missing between two generators of the kernel: as printed,
three permutations generate a group of order 8, and with the comma four permutations
generate the group of order 16 that the proof states. In the proof of Lemma T24 the
quotient of order 4 is written `Γ'/Γ''` where `Γ/Γ'` is meant.

The statement of the theorem is still true: by Result 3 (or by `karp10-partial`) only the
columns B and B* remain, and both are in the table. The printed equation of Lemma T4 holds in
B and B*.

Who checks what:

- Lean (`TruthMines/EvasivenessTenVertices/EngstromOrbits.lean`): the second generator maps
  the edge `{1, 3}` of `G_2` to an edge of `G_4`, and an edge of `G_4` to an edge of `G_2`;
  both generators keep `G_{1,3}`, `G_5` and the two graphs with ten edges; a permutation
  that keeps `G_2` and `G_5` keeps `G_1` and maps no edge of `G_1` to an edge of `G_3`. Lean
  does not prove that `Γ` has order 20, that the four graphs are orbits (single orbits, not
  unions), that exactly 20 permutations keep `G_2` and `G_5`, or the corrected equation.
- `verify_ten_vertices.py`: the order 20, the four orbits as sets of edges, the two Petersen
  graphs, the corrected equation from the unions of the orbits, and the 20 permutations,
  found by a complete search.
- `independent_check.py`: the order 20, the orbit sizes, that `G_{1,3}` and `G_5` are
  orbits, that `G_2` and `G_4` are not unions of orbits, and the 20 permutations.

## Why a nonevasive complex satisfies the hypotheses

This argument is on paper. No program in this folder checks it. Engström uses it for the
root. The note of `karp10-partial` gives the step for links and deletions (item 2 below) as
a lemma.

Let `Δ` be a nontrivial nonevasive graph complex.

1. A nonevasive complex is collapsible, and a collapsible complex is `Z_p`-acyclic for every
   prime `p` (Björner, Matoušek and Ziegler, arXiv:1409.7890).
2. A decision tree for `Δ` that asks fewer than 45 questions asks about some edge first.
   Renaming the vertices gives a tree that asks first about any other edge, because `Δ` is
   closed under isomorphism and the symmetric group is transitive on the edges. After the
   answer, the rest of the tree decides with fewer than 44 questions the *deletion* of the
   edge `e` (the faces without `e`) or the *link* of `e` (the sets `F` without `e` such that
   `F ∪ {e}` is a face). So the deletion of every edge is nonevasive, and the link of every
   edge that is a face is nonevasive. The link of an edge that is no face is empty; every
   Euler sum of such a link is 0 because all its terms are 0.
3. A group `Γ` of permutations of the vertices acts on `Δ`, and on the link and the deletion
   of an edge that it fixes. The fixed point set of the action is the fixed complex of the
   state. In the Euler sum, the empty set of orbits contributes the value `x` of the base,
   and the other sets contribute minus the Euler characteristic `χ` of the fixed complex. So
   the Euler sum is `x(base) − χ`. When the base is a face, this is `1 − χ`. The base is no
   face only for the link of an edge that is no face, the case of item 2.
4. When the base is a face, Oliver's theorems give `χ = 1` for the groups of the exact
   statement and `χ ≡ 1` modulo `q` for the groups of the modular statement, so the Euler
   sum is 0, or 0 modulo `q`. Smith's theorem gives the homology statement.

## A larger system

`state_equations.py`, `subgraph_order.cpp` and `relaxation_solver.py` build and solve a system
that contains the level-one system and goes further in three ways.

- **Groups.** GAP lists 1,593 conjugacy classes of subgroups of the symmetric group on ten
  points. The system uses all 1,111 classes that have at most 12 orbits on the edges and
  satisfy the condition of the exact or the modular statement.
- **Depth.** A state is a pair of disjoint sets of edges, answered "yes" and "no". The system
  has the 126 states with at most four answered edges, up to isomorphism. A variable says
  whether a state is treated as nonevasive. The root is nonevasive. A nonevasive state
  satisfies its equations. If it has fewer than four answered edges, then either its "yes"
  edges are no face or some next edge leads to two nonevasive states. This models the
  decision tree, in which only some next question has to work. A state with four answered
  edges is final: nothing is asked about its next question.
- **Homology.** For the groups of prime power order, the fixed complex of a nonevasive state
  whose "yes" edges are a face has no reduced homology modulo `p`. The solver adds these
  conditions as clauses when a solution breaks them.

As in the level-one system, the values are monotone on the subgraph relations, the graph
without edges is a face and the complete graph is none. The system has 7,900 classes,
116,116 subgraph relations, 4,131 equations and 12,256 homology tests (a state, a group of
prime power order, and a way to place the answered edges among its orbits). Every nonevasive
nontrivial graph complex gives a solution. A solution need not come from a graph complex that
is nonevasive.

**The systems of `karp10-partial`.** Its note (section "What remains open") describes two.
The first has the equations of root, link and deletion for 1,524 conjugacy classes of
subgroups with at most 16 orbits on the edges and for four more classes (for one pattern
also the root equation of the involution with five 2-cycles), a relative-homology
condition for the groups of prime power order among them (1,647 complexes, and 34 of two
more groups) and monotonicity on 41,134 classes of connected graphs with connected
complement. The note reports solver assignments for it with the patterns 1, 2 and 3, and by
duality 8, 7 and 6. The second leaves out the four extra classes and the two extra groups
and adds the equations after the second question on one branch and the Euler equations of
eight more 2-groups. The note reports assignments for it with all eight patterns, checked
again with separate code. It says that conditions from the second question of a decision
tree "were tested only in part, and conditions from later queries not at all", and that
nothing of this is replayed by its programs. So their systems include groups with 13 to 16
orbits, which ours leaves out, and ours includes the conditions of the third and the fourth
question, which theirs leave out. We did not compare the systems beyond these descriptions,
and we did not see their assignments.

Measured with our system (`pattern-outcomes.tsv`, `column-outcomes.tsv`):

- **Every pattern has a solution.** `relaxation-solution-pattern-K.json` holds a solution
  whose values on the 32 classes of `karp10-partial` are its pattern `K`, for `K = 1, ..., 8`.
  The solutions of the patterns 1 to 4 show column B, and those of the patterns 5 to 8
  column B*. Four solutions came from a search (patterns 1, 2, 4, 6) and four are their
  duals (patterns 8, 7, 5, 3; a graph is a face of the dual when its complement is no
  face).
- **The solutions were checked in two ways.** `evaluate_relaxation_values.py` uses no
  solver: it tests the equations of every state, asks the homology program about every fixed
  complex of a state whose "yes" edges are a face, and then decides from the deepest states
  to the root which states can be nonevasive. It accepted all eight solutions. In our runs,
  `relaxation_solver.py` with the stored values also found every condition satisfied, in 2
  to 3 s for each solution and without stored clauses. The evaluator rejected three sets of
  values that must fail: the disconnected graphs as faces, the graphs without a Hamiltonian
  cycle as faces, and the solution of pattern 1 with one face removed. It refused three
  copies of the system with a changed state: one without its next edges, one with a wrong
  state after an answer, one with a wrong face class; and the unchanged system when it was
  told to expect three or five questions. Both checks ran on a system that we built a second
  time from the files of this folder (29 s and 73 s for the two build steps); its three
  files were identical to those of the first build.
- **The searches were uneven.** The first searches for the patterns 2 and 3 reached their
  limit of 1,500 s without a verdict. A second search for pattern 2, which started with the
  homology clauses of the earlier runs, found a solution in 21 s.
- **Other columns.** The search found no solution with `i_12 = 0` and `i_13 = 0` (column C),
  none with `i_13 = 1` and `i_123 = 1`, and none with `i_13 = 1` and `i_25 = 0` (the two
  columns outside Engström's table). With `i_125 = 1` (column C*) it reached its limit of
  900 s without a verdict. Nothing in this folder depends on these four runs: Result 3
  excludes the four columns with certificates.

What the check of a stored solution depends on: the files of the system
(`state_equations.py` and `subgraph_order.cpp` write them, with pynauty), the homology
program `fixed_complex_homology.cpp`, and `evaluate_relaxation_values.py`. The evaluator
computes the states and their next edges again with the function of `state_equations.py`
that names a state, and it refuses a folder where they differ. It takes the equations, the
homology tests and the subgraph relations from the files. The check is not done
with the standard library, and this folder has no second implementation of these programs.
The search uses the CP-SAT solver of OR-Tools. An answer "no solution" from CP-SAT is not
certified here. It also depends on the homology clauses that earlier searches stored: the
solver reads them again without testing them, and the name of their file depends only on
the states and the classes of the system. A reached time limit decides nothing.
`verify_relaxation_patterns.py` checks with the standard library that the 7,900
representatives are different classes, which pattern and which column each stored solution
shows, and which solutions are duals of each other; `karp10-partial-patterns.json` holds the
32 representatives and the eight patterns, taken from `karp10-partial`.

## Verification

### Lean

The files are in `TruthMines/EvasivenessTenVertices/`. They import only each other and use no
`axiom`, no `sorry` and no `native_decide`.

| File | Content |
| --- | --- |
| `Refutation.lean` | Conditions on 0/1 values, refutation trees, and the proof that a tree that passes the test `check` refutes its assignment. |
| `GraphComplex.lean` | `GraphComplex Δ` for `Δ : Graph → Bool`, the Euler sum of a state, and the proof that a certificate turns the hypotheses `State.Holds` into conditions on the values of the classes. |
| `TwoK5CoreData.lean`, `LevelOneData.lean` | The data of two certificates and their trees, written by `write_lean_certificate.py`. |
| `FixedPointValues.lean` | `twoK5_face_and_k55_not_face` (Result 2) and `levelOne_values` (the 122 values of Result 1). |
| `EngstromOrbits.lean` | Part of Result 5: what the two generators of `Γ` keep and move, and that a permutation that keeps `G_2` and `G_5` keeps `G_1`. [The section above](#the-lemma-of-engström) lists what Lean does not prove. |

The Lean type `Graph` is any relation on the ten vertices; it need not be symmetric or
irreflexive. The graphs of the certificates are simple undirected graphs, written as
symmetric relations. A graph complex in the usual sense gives a `Δ` with `GraphComplex Δ`:
read a relation as the graph of the pairs `{a, b}`, `a ≠ b`, that are related in one of the
two directions. This step is on paper.

`twoK5_face_and_k55_not_face` says: if `GraphComplex Δ` holds and the Euler sums of the four
states of `twoK5Core` are 0, then `Δ twoK5 = true` and `Δ k55 = false`. The fixed-point
theorems are not proved in Lean and are not axioms: the theorem takes their four instances as
hypotheses. Lean does not check that the groups behind the states satisfy the condition of the
exact statement; the Python programs do. `levelOne_values` has the same form with 52 states.
Lean does not check Result 3, the homology statement or anything about the larger system.

In our build with Lean 4.35.0, `lake build` of the six files took 34 s and 1.8 GB, and
`python3 tools/verify_lean.py --compiled` passed all six files: 99 theorems, each with no
axiom or with axioms among `propext`, `Classical.choice` and `Quot.sound`. These are records
of our run. The Python programs below do not build Lean;
`check_lean_data.py` only compares the two data files with the text that the generator
writes.

### Python

The programs in this table use only the standard library and pass under `python3 -E -B -O`.

| Program | What it checks |
| --- | --- |
| `verify_ten_vertices.py` | Results 1 to 5. It checks every certificate (groups, rules, classes, terms, subgraph relations, homology entries) and searches every system completely. It fails unless: the level-one system lists 202 classes, no two isomorphic, 63 different groups with at most five orbits, 965 different subgraph relations, 51 equations and 50 congruences, and has no assumed values; the columns have 81, 81, 159, 159, 85 and 85 solutions, as the first three columns of `column-outcomes.tsv` say; the printed Lemma T4 fails in exactly the 170 solutions with a column outside the table, and the other equations in none; the group of Lemma T4 has the orbits and the equation stated above; the core has four exact equations of groups of order 56, 80, 100 and 192, seven subgraph relations, no assumed values, and no solution with the opposite value of `2K_5` or of `K_{5,5}`; each refutation certificate assumes exactly the values that the program names, has equations of groups of the orders and for the states that the program lists, has its homology entries for the root state of the group of order 5 with the root equation, and has no solution; `karp10-partial-patterns.json` has 32 class records with different labels and eight patterns, and they give the 57 + 4 and 57 + 4 values and the columns B and B* as stated above. It does not compare that file with its source. |
| `verify_root_smith_six.py` | Result 6. It fails unless there are 156 classes, 571 subgraph relations, 50 different groups, 39 equations, 11 congruences, two homology clauses that hold, two solutions without them and none with them. |
| `verify_relaxation_patterns.py` | For the stored solutions of Result 7: 7,900 graphs, no two isomorphic; the pattern, the column and the dual of each solution; that `pattern-outcomes.tsv` has its heading and one row for each pattern, with these numbers in its first four columns. It does not test that the values satisfy the larger system. |
| `independent_check.py` | With code that shares nothing with the other programs: the level-one system has 650 solutions and forces the 61 + 61 values; the core has no assumed values, equations of groups of order 56, 80, 100 and 192, and no solution with another value of `2K_5` or `K_{5,5}`; each refutation certificate has no solution under the assumed values that the program names; the facts on `Γ` listed in the section on the lemma. For the core it also tests that there are four equation records and seven subgraph relations. For the level-one system it tests the number of forced values and the values of `2K_5` and `K_{5,5}`, not the list of the 122 classes, and it does not count classes, groups, equations or subgraph relations. It does not test whether an equation is exact, and it does not count the equations of a refutation certificate. Another model wrote the program from `independent-check-task.md` and the five certificates alone. |
| `check_lean_data.py` | The two Lean data files are the text that `write_lean_certificate.py` writes from the certificates. |
| `test_fixed_point_certificate.py`, `test_homology_answers.py` | Unit tests of the checker, of the refutation trees and of the reader for the answers of the homology program. |

The other columns of the two `.tsv` files (how a solution was found, times, outcomes of
searches) are records of our runs. No program checks them.

`mutated_certificates.py` makes eighteen changes, one condition each, and runs the checkers on
every changed copy. It counts a rejection only when the last line of the checker names the
expected reason. For both checkers: every second equation of the level-one system removed,
and a value assumed in it; in the four-equation core a wrong permutation for a subgraph
relation, another forced value, one equation repeated in place of another, and the
conclusion added to the assumed values; in the certificate for `i_13 = 1` a term with
another class and the other assumed value; in the certificate for column C a homology entry
removed and one without its "outside" list; in the certificate for column C* the element of a
rule replaced by the identity and a homology entry removed. For `verify_ten_vertices.py`
alone, because the second checker does not test these numbers: a class and a subgraph
relation of the level-one system listed twice, a 64th group record, a label without a class
in a pattern, a 33rd class record in the file of the patterns, and a negative group index
in a homology entry.
In our run every changed copy was rejected for the expected reason and the unchanged files
were accepted. Referee models had found that both checkers accepted the core with its
conclusion among the assumed values, and that the first accepted repeated entries. We then
added the tests for these cases.

### Programs that write the data

| Program | Needs | Output |
| --- | --- | --- |
| `subgroup_classes.py` | GAP through the package `passagemath-gap` | The subgroup classes with witnesses for the rules (`subgroup-classes-6.jsonl`, `subgroup-classes-10.jsonl.gz`). |
| `level_one_system.py` | standard library | `level-one-ten.json`. |
| `root_smith_six.py` | standard library | `root-smith-six.json`. |
| `write_core_certificate.py`, `forced_value_cores.py` | standard library | `two-k5-core.json`. |
| `state_equations.py`, `subgraph_order.cpp`, `fixed_complex_homology.cpp`, `relaxation_solver.py` | NumPy, pynauty, OR-Tools, a C++ compiler | The larger system and its solutions. |
| `evaluate_relaxation_values.py` | NumPy, pynauty, the compiled `fixed_complex_homology` | Whether given values satisfy the larger system, without a solver. |
| `homology_answers.py` | standard library | Reads the answers of `fixed_complex_homology` for the two programs above. It refuses a text that does not answer every complex once, in the form that the helper prints. |
| `find_refutation_core.py`, `write_refutation_certificate.py` | the same, then standard library | The three refutation certificates. |
| `dual_solution.py` | pynauty | The dual of a solution. |
| `known_properties.py` | standard library | Tests of well-known properties, for `PROPERTY=` in `relaxation_solver.py`. |
| `write_lean_certificate.py`, `refutation_trees.py` | standard library | The Lean data files. |

The subgroup list for ten vertices is compressed: run `gunzip -k subgroup-classes-10.jsonl.gz`
first. The larger system and the check of a stored solution:

    g++ -O2 -o subgraph_order subgraph_order.cpp
    g++ -O2 -o fixed_complex_homology fixed_complex_homology.cpp
    python3 state_equations.py 10 subgroup-classes-10.jsonl 12 4 system
    ./subgraph_order system/classes.txt system/covers.txt system/lattice.txt
    python3 evaluate_relaxation_values.py system relaxation-solution-pattern-1.json 4
    VALUES=relaxation-solution-pattern-1.json SMITH=1 MAXDEPTH=4 python3 relaxation_solver.py system 1500 2

The first of these two commands decides the question: it prints
`OK: the values satisfy the system` when the stored values satisfy every condition. The
second still searches over the states, and it can stop at its time limit without a verdict.
In our runs it printed `status OPTIMAL` after 2 to 3 s for each of the eight solutions.

## Limits

- The case of ten vertices stays open. Nothing here excludes type 5 or one of the eight
  patterns.
- The values that the certificates force and the statement that such conditions leave all
  eight patterns possible are in `karp10-partial`. New in Result 7 are only the system and
  the stored solutions.
- The hypotheses are taken from the literature. Their proof is not checked here, in Lean or
  otherwise.
- The search for earlier work missed `karp10-partial` at first. Other work may exist that the
  ten searched venues do not show. `literature-notes.md` lists what was not read or searched.
- We did not find an earlier report of the error in the proof of Engström's lemma. The
  search covered only the material listed in `literature-notes.md`. The published version of
  the one paper that cites his preprint was not read.
- The statements of `karp10-partial` were not replayed here. The comparison with it uses its
  list of 32 representatives and eight patterns.
- The larger system is built by one set of programs, and its homology is computed by one
  program. This folder has no second, independent implementation of them. The check of a
  stored solution without a solver removes only the solver from what has to be trusted.
- What Lean proves about Engström's lemma is less than Result 5; the rest of Result 5 rests
  on the two Python programs.
