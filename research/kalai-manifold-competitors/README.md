# Facet-ridge graph competitors of closed manifolds (experiments)

Exploratory computations around Kalai's sphere reconstruction conjecture and
the manifold questions of Ceballos–Doolittle
([arXiv:2206.15461](https://arxiv.org/abs/2206.15461), Section 7;
Discrete Comput. Geom. 2025). Nothing here is Lean-checked and no claim is
proposed for `main`; the scripts are archived so the searches can be rerun.

## Method

A *competitor* of a pure d-pseudomanifold S is a pure complex K whose
facet-ridge graph is identified with that of S. `recon2.py` encodes K as a
labelling of the d+1 corner slots of every facet node:

* labels inside a facet are distinct;
* across each dual edge the d shared slots carry the same label set and the
  two opposite slots differ;
* non-adjacent facets share at most d-1 labels (added lazily);
* value-precedence symmetry breaking along a BFS order, S's own labelling blocked.

The label bound is the lower bound theorem
(f_d >= d f_0 - (d+2)(d-1) for closed manifolds and normal pseudomanifolds), so
the enumeration covers competitors with any vertex count. With
`manifold_only=True`, lazy cuts force every vertex star to be connected in the
dual graph, and solutions are checked for sphere links. Solutions are compared
with S by nauty canonical forms. The solver is CaDiCaL through `python-sat`.

Positive control: on the Ceballos–Doolittle torus pair (`prod.py`), the search
finds their second torus plus isomorphic relabellings
(|Aut G| = 4 versus |Aut T| = 1).

## Results (computation)

| Family | Outcome |
|---|---|
| All 1,344 closed 3-manifolds with <= 9 vertices (Lutz) | no closed-manifold competitor; 15 spheres have singular competitors (vertex merges) |
| All 249,015 closed 3-manifolds with 10 vertices (247,882 spheres) | no closed-manifold competitor; 3,393 spheres have singular competitors, all non-isomorphic |
| Same 250,359 manifolds, nauty canonical forms of facet-ridge graphs | 250,359 distinct graphs: no two share a graph |
| All 249,225 3-spheres with <= 10 vertices, competitors with vertex stars connected in G (`census_normal.py`) | none: every competitor has a vertex whose star is disconnected in G; in a 5,000-sphere sample every competitor has f_0(S) - 1 vertices |
| Trefoil, double and triple trefoil spheres, Barnette sphere, Poincare homology sphere | unique among manifolds |
| Non-PL 5-sphere (18 vertices) | unique among all complexes |
| Suspensions of the trefoil sphere (dims 4, 5) | unique among manifolds |
| 196 vertex-transitive spheres and 215 vertex-transitive non-spheres, dims 3-6 (Lutz) | unique; |Aut G| = |Aut M| |
| 3,371 Freudenthal quotients of R^3 (3-tori, 15-30 vertices) | |Aut G| = |Aut T| in every case |
| 16,406 random bistellar descendants: 4,722 of the knotted trefoil spheres (56-122 facets, still non-shellable) and 11,684 of the 4-simplex boundary (40-90 facets) | no manifold competitor |
| 196 random descendants of RP^3, L(3,1), (S^2 x S^1)#(S^2 x S^1) | no manifold competitor |
| 600-cell boundary and its antipodal RP^3 quotient (all edges of degree 5) | |Aut G| = |Aut M| (14,400 and 7,200); competitor search on RP^3 did not finish |
| A15 (tetrahedrally close-packed) Delaunay 3-tori, 7 quotients with 64-96 vertices, edge degrees 5 and 6 only, dual graphs of girth >= 5 (`tcp.py`) | |Aut G| = |Aut T| in every case |
| CP^2 (9 vertices), RP^4 (16 vertices), SU(3)/SO(3) (13 vertices) from Lutz's library | unique among manifolds |
| graph-first (`graph_recon.py`): torus grids C_a x C_b, 3 <= a <= b <= 7 | exactly one closed 3-manifold each (the join), one labelling |
| graph-first: the 52 connected circulants C_n(s,t), n <= 44, that are dual graphs of closed 3-manifolds | exactly one each, one labelling |
| graph-first (`cayley.py`): 82 sampled Cayley graphs of permutation groups of order <= 160 | the three carrying a closed 3-manifold carry exactly one each; extra automorphisms (index 2, 4) only on non-manifold pseudomanifolds |

Surfaces behave differently. Among the 43,138 triangulated surfaces with
<= 10 vertices there are 37,375 graph classes, 4,477 non-isomorphic
collisions and 616 collisions between different surfaces. The smallest examples
are checked independently by `verify2d.py`:

* the 8-vertex torus `012 013 024 035 045 125 134 146 156 246 257 267 347 356 367 457`
  and the 8-vertex Klein bottle `045 035 024 013 012 456 357 347 346 247 256 267 157 136 167 125`
  (facet i of one is adjacent to facet j exactly when the same holds in the other);
* the 9-vertex torus `012 013 024 034 125 136 145 147 167 235 237 248 278 347 356 458 567 578`
  and the 10-vertex projective plane `024 034 012 013 246 349 268 368 389 467 167 125 157 136 479 258 789 578`
  (Euler characteristic 0 versus 1).

These answer Ceballos–Doolittle Question 7.5 affirmatively in dimension 2; the
question is open for d >= 3.

Local star recognition (`cand.py`, `cand_peripheral.py`). A vertex star of a
closed 3-manifold competitor is a connected node set H with every node of H
having exactly 3 neighbours in H, and with G - H connected. Non-star sets of this
kind exist in 744 of the 249,015 ten-vertex manifolds (none with <= 9 vertices).
They are planar and 3-connected (`anal.py`), so rigidity in the data is a global
exact-cover phenomenon. For surfaces the same test gives no extra cycles for
every 2-sphere (Tutte's peripheral cycles) and extra cycles for every non-sphere
surface with <= 9 vertices.

## Scripts

* `cx.py` – parsing (Lutz format), relabelling, dual graph, nauty canonical form.
* `recon2.py` – incremental SAT competitor search (`run`).
* `census2.py`, `census_nonsphere.py`, `vt.py`, `lib_run.py`, `t2.py` – runners over Lutz lists and library files.
* `flips.py`, `flips_any.py` – random bistellar walks followed by a competitor search.
* `susp.py`, `t3.py`, `prod.py`, `cell600.py`, `tcp.py` – suspensions, Freudenthal 3-torus quotients, product lifts, 600-cell quotient, A15 Delaunay torus quotients.
* `collide.py`, `surf_collide.py`, `surfparse.py` – facet-ridge graph collision censuses.
* `cand.py`, `cand_peripheral.py`, `cand_files.py`, `cand_surf.py`, `anal.py` – candidate vertex-star counts and analysis.
* `pair2d.py`, `verify2d.py` – comparison and standalone verification of the surface pairs.
* `classify_sing.py` – vertex counts and link components of all competitors for a random sample of spheres.
* `census_normal.py` – competitors of 3-spheres with connected vertex links, with link Euler characteristics and edge-link connectivity.
* `ident_check.py` – numerical check of the sink-count identities A + B = 2C and C - A = #sources - #sinks for random acyclic orientations (see the problem card).
* `graph_recon.py`, `cayley.py` – enumerate all complexes (optionally closed manifolds) with a prescribed regular facet-ridge graph, up to isomorphism, with the index [Aut G : Aut K] per class.

Requirements: Python 3, `python-sat`, nauty (`dreadnaut` on the path) and
`networkx` (only for `anal.py`, `pair2d.py`). Input lists come from Frank
Lutz's [Manifold Page](http://page.math.tu-berlin.de/~lutz/stellar/)
(3-manifolds with up to 10 vertices, surfaces with up to 10 vertices,
vertex-transitive manifolds and the library of triangulations).
