# Firsching's neighborly sphere F374225 is polytopal

## Result

**Theorem.** The simplicial 3-sphere F374225 of Firsching [F, Theorem 21 iv] is the boundary complex of a convex
4-polytope. The twelve integer points in `certificates/f374225-realization.json`, with coordinates of absolute value
at most 70,794, are the vertices of such a polytope, and its facets are exactly the 54 tetrahedra of F374225.

**Corollary.** There are exactly 556,062 combinatorial types of neighborly 4-polytopes with 12 vertices.

Firsching went through the 556,144 neighborly oriented matroids of rank 5 on 12 elements that Miyata and Padrol
enumerated [MP]. He realized 556,061 of them, proved 82 non-realizable with biquadratic final polynomials, and was
left with #374225, so that the number of combinatorial types was "556 061 or 556 062" [F, Theorem 21 iv]. The
theorem above settles it. It answers the first half of [F, Question 4], "Is there a 4-dimensional polytope on 12
vertices with facet list F 374225? Is it inscribable?", for which Firsching wrote "We expect the answers to the
following questions to be negative". Gouveia, Macchia and Wiebe [GMW, Table 1 and Remark 18] also searched for a
non-realizability certificate for F374225 and found none. Firsching noted that a final polynomial for F374225 would
give a non-realizable oriented matroid without a biquadratic final polynomial on fewer elements than
Richter-Gebert's 14; as F374225 is realizable, it has no final polynomial at all.

The second half of Question 4 (inscribability), Question 5 (the 14-vertex sphere T2775) and Question 2 (thirteen
10-vertex polytopes not known to be inscribable) are not settled here; the searches below found nothing, which
proves nothing.

## Why the integer points prove the theorem

**Lemma.** Let Φ be a nonempty set of 4-element subsets ("facets") of V = {0, ..., n−1} such that every vertex lies in a
facet and every 3-element subset of a facet lies in exactly two facets. Let p: V → R^4 be such that for every
facet F the points p(F) are affinely independent and all points p(v), v ∉ F, lie strictly on the same side of the
hyperplane H_F through p(F). Then P = conv p(V) is a simplicial 4-polytope, p is injective, the vertices of P are
the points p(v), and the facets of P are exactly the simplices conv p(F), F ∈ Φ.

*Proof.*

1. All points p(V) lie in one closed half-space of H_F, and the ones on H_F are exactly p(F). There is at least one
   point off H_F: a 3-element subset of F lies in a second facet, which has a vertex outside F. So H_F supports
   P, P ∩ H_F = conv p(F) is a face of P, and as a 3-simplex with a point of P off its hyperplane it is a facet
   of the 4-dimensional polytope P.
2. p is injective. If p(u) = p(v) with u ≠ v, take a facet F containing u. If v ∈ F, then p(F) is affinely
   dependent; otherwise p(v) is off H_F and p(u) is on it.
3. Each p(u) is a vertex of the face conv p(F) for any F containing u, hence a vertex of P, and every vertex of P
   is one of the points p(v). By injectivity, distinct facets in Φ give distinct facets of P.
4. Let F ∈ Φ and R ⊂ F with |R| = 3. The triangle conv p(R) is a face of conv p(F), hence a ridge of P, and every
   ridge of a 4-polytope lies in exactly two facets (the diamond property; Ziegler, *Lectures on Polytopes*,
   Theorem 2.7). R lies in two facets F, G ∈ Φ, which give two distinct facets of P containing conv p(R); so these
   are the two facets of P that contain this ridge.
5. Let Ψ be the set of facets of P of the form conv p(F), F ∈ Φ. Every ridge of such a facet has the form
   conv p(R) of step 4, so every facet of P that shares a ridge with a member of Ψ is in Ψ. Facets of P that share
   ridges form a connected graph: it is the graph of the polar polytope, which is connected by Balinski's theorem
   (Ziegler, Theorem 3.14). Hence Ψ contains every facet of P. ∎

So F374225 is polytopal as soon as its facets satisfy the combinatorial hypothesis and the twelve points satisfy
the 54 · 8 = 432 strict sign conditions det[1 p(F); 1 p(v)] of one sign per facet. `verify.py` checks all of this
with exact rational arithmetic (`fractions.Fraction`), without floating point. It also checks that the facet graph
of F374225 is connected and that all 66 pairs of vertices are edges, which the lemma does not need but which
F374225 must satisfy.

## Checks

`python3 -E -B -O verify.py` uses the Python standard library only and runs in about 6 seconds. It checks:

1. The SHA-256 of each file in `sources/` against the value recorded in `verify.py`.
2. F374225: the list, headed `F 374225`, parses completely (no malformed entry is skipped); 54 facets of 4
   distinct vertices, no facet listed twice, vertices 0 to 11, every ridge in exactly two facets, a connected
   facet graph, 66 edges.
3. The realization: integer points in R^4; for each facet, the four points are affinely independent (rank of the
   differences is 3) and the eight other points give nonzero determinants of one sign. As a direct cross-check,
   of all 495 sets of four points exactly the 54 facets of F374225 span a hyperplane with the other eight points
   strictly on one side.
4. T2775: the combinatorial checks of step 2 (heading `T 2775`, 14 vertices, 49 facets).
5. The thirteen 10-vertex polytopes of Question 2: each source line is a rational realization; `verify.py`
   computes its convex hull facets exactly (all 4-sets whose hyperplane has every other point strictly on one
   side), checks the combinatorial conditions and the realization conditions, so by the lemma each line is a
   simplicial 4-polytope with 10 vertices whose boundary is the computed complex. A backtracking search then
   finds a vertex bijection onto the entry of Lutz's current list named in the table below.

`python3 -m unittest test_verify` runs 19 tests: the shipped files pass; a moved point, an affinely dependent
facet, a missing facet, a disconnected facet set, a repeated facet, a malformed facet list, a facet list under
another heading, a vertex number split by a line break, a repeated source label, a repeated JSON key, a changed
source and a non-integer coordinate are rejected; a relabelled sphere, also with shifted vertex numbers and facets
written in reverse order, is found isomorphic, and another sphere with as many facets is not; the hull of a
simplex with an inner point is the simplex.

## Sources

| File | Origin | Cross-check |
| :--- | :--- | :--- |
| `sources/f374225-facets.txt` | The facet list of [F, Theorem 21 iv], lines copied from the text of arXiv:1508.02531v2 (PDF SHA-256 `9c1928b2…ee13827`). | In Firsching's data (repository mo271/polytope-data at commit `5ac1c22a04318eb9a944c06b79171c40c5d0eb58`, release v1.0 asset `neighborly12_4inscribed.txt.xz`, SHA-256 `e9e2df2c…6864b`, as listed in the release's `SHA256SUMS`), the 556,061 realizations carry the labels 0 to 556,143 with 83 labels missing, among them 374225; the other 82 are the non-realizable cases. |
| `sources/t2775-facets.txt` | The facet list of [F, Theorem 27]. | Equal, after subtracting 1 from every label, to entry #2775 of Lutz's list of 3-manifolds with valence at most 5, `manifolds_lex_d3_deg5.txt.gz` (SHA-256 `41071b36…2fbb59`); the paper's T2766 is entry #2766. |
| `sources/lutz10-open-inscribability.txt` | The thirteen lines labelled r2458, …, r136376 of Firsching's release asset `polytopalsimplicialspheres10_4.txt.xz` (SHA-256 `af16da60…86119`): his realizations, not inscribed, of the cases of [F, Theorem 25 ii]. | The boundary complex of each line is isomorphic to exactly one entry of Lutz's current list `3_manifolds_10_all.txt.gz` (SHA-256 `3e02dd6f…59a50`), but that file numbers them differently; see the next table. |
| `sources/lutz10-current-entries.txt` | The thirteen entries of the next table, copied verbatim from `3_manifolds_10_all.txt.gz`. | `verify.py` checks each isomorphism. Searching the whole list (offline, not part of `verify.py`) found no other entry isomorphic to any of the thirteen. |

The labels of Question 2 follow an older order of Lutz's enumeration. In the current file the same spheres are:

| Firsching's label | 2458 | 7037 | 8059 | 8062 | 116369 | 116370 | 116407 | 116434 | 116437 | 134098 | 136359 | 136366 | 136376 |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `manifold_3_10_` entry | 248506 | 248821 | 242919 | 242922 | 210033 | 210034 | 210071 | 210098 | 210101 | 227762 | 230023 | 230030 | 230040 |

## How the realization was found

The 432 conditions of the lemma, with the signs of a coherent orientation of the sphere, are what a realization
must satisfy. With all points but one fixed, each condition is affine in the free point, so the room left for a
vertex is an open polyhedron. `search/search.py free` places a facet and one more vertex at random and then the
other vertices one at a time, each at a random point with at least half of the largest possible normalized margin
(a linear program), and starts again when a vertex has no room. The certificate comes from an earlier script, not
shipped, with the same placement in the box [−10, 10]^4 and the first five points near a standard simplex: 12 of its
searches ran for 20 minutes on a 16-core machine, and 5 found a realization, after 1,518 to 10,100 attempts each.
`search.py free` itself, with seeds 1 to 4 and at most 30 minutes each, found realizations with seed 4 (after
2,940 attempts) and seed 2 (after 189,408); seeds 1 and 3 found none in 217,855 and 219,459 attempts.

The realizations are thin. `search.py` with a starting configuration improves the smallest determinant by
coordinate moves and sequential linear programming in the box [−1, 1]^4, then raises the smallest ratio of a
determinant to the sum of the absolute values of its gradient, which bounds, to first order, how far a coordinate
may move before a sign can change. The best of the five reached 1.5 × 10^−6 for that ratio and 3.1 × 10^−9 for the
smallest determinant. `search/round_realization.py` multiplies the points by N = 10^(2 + i/40), rounds them, and
keeps the first N that passes the exact check: N = 70,794. The realization of seed 4 above reached 9.1 × 10^−8 and
rounds at N = 794,328; the one of seed 2 reached 9.0 × 10^−10 and does not round on this grid. Margins this small
may explain why the nonlinear optimization of [F] did not find a realization (a guess; we did not run that method).

## Searches that found nothing

These numbers are evidence about the methods, not about the questions.

- Inscription of F374225 (`search.py sphere`): the same placement on the unit sphere, where each vertex goes to a
  point of the sphere found by a local improvement built from linear programs (`best_on_sphere`); it need not be
  the best point. Eight searches, five of them stopped after 15 to 17 minutes and three after 50, made at least
  144,600 attempts; one placed 11 of the 12 vertices, none placed all.
- T2775 (`search.py free`): four searches of 50 minutes made at least 1,008,800 attempts; 34 placed 13 of the
  14 vertices, none placed all.
- Question 2 (`search.py sphere`, five minutes for each of the thirteen): between 2,558 and 3,243 attempts each;
  none placed all 10 vertices, every one placed 9 at best.
- Controls: on a known inscribed neighborly polytope with 10 vertices (the first line of Firsching's
  `neighborly10_4inscribed.txt`), the sphere search found an inscription in its second attempt; on the first known
  inscribed one with 12 vertices (label 0 of `neighborly12_4inscribed.txt.xz`) it found none in 18,455 attempts
  over 30 minutes, placing 11 vertices once. So the failure on F374225 says nothing about its inscribability. One
  success on one 10-vertex polytope does not show how reliably the search finds inscriptions of other types, so
  the failures on the thirteen 10-vertex cases are no evidence either way.

## Files

- `verify.py`, `test_verify.py`: the exact check (standard library only) and its tests.
- `sources/`: the facet lists, source lines and Lutz entries, pinned by SHA-256 in `verify.py`.
- `certificates/f374225-realization.json`: the twelve integer points.
- `search/search_tools.py`, `search/search.py`: the numerical searches (numpy, scipy); nothing in them is trusted.
- `search/round_realization.py`: rounding with the exact check of `verify.py`.
- `prior-work.md`: the prior-art searches and their reading.

## Reproduce

```
python3 -E -B -O verify.py
python3 -m unittest test_verify
cd search
python3 search.py free ../sources/f374225-facets.txt SEED SECONDS found.jsonl
python3 search.py free ../sources/f374225-facets.txt 0 0 polished.jsonl START.json
python3 round_realization.py ../sources/f374225-facets.txt polished.jsonl realization.json
```

`START.json` holds `{"points": [...]}`, the points of `found.jsonl` centred and scaled into [−1, 1]^4. The searches
depend on the random seed and on floating-point details, so another machine may find other realizations; any of them
can be checked with `verify.check_realization`.

## References

- [F] M. Firsching, *Realizability and inscribability for simplicial polytopes via nonlinear optimization*,
  Math. Program. 166 (2017) 273–295, DOI 10.1007/s10107-017-1120-0, arXiv:1508.02531.
- [MP] H. Miyata and A. Padrol, *Enumerating neighborly polytopes and oriented matroids*, Exp. Math. 24 (2015)
  489–505, DOI 10.1080/10586458.2015.1015084.
- [GMW] J. Gouveia, A. Macchia and A. Wiebe, *General non-realizability certificates for spheres with linear
  programming*, J. Symbolic Comput. 114 (2023) 172–192, DOI 10.1016/j.jsc.2022.04.013.
- F. H. Lutz, *Combinatorial 3-manifolds with 10 vertices*, Beitr. Algebra Geom. 49 (2008) 97–106, and the lists
  on his page "The Manifold Page: 3-Manifolds".
- G. M. Ziegler, *Lectures on Polytopes*, Springer GTM 152 (1995).
