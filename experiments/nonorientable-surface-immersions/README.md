# The non-orientable surface of genus 4 needs 10 vertices for a polyhedral realization

## Result

**Theorem.** No triangulation of the non-orientable surface N4 of genus 4 (Euler characteristic −2) with 9
vertices has a polyhedral realization in R^3. Hence the least number of vertices of a polyhedral realization of N4
is 10.

Brehm and Leopold [BL, Section 7] call this the main open case for small genus: "The main open problem concerning
the minimal number of vertices for polyhedral realizations of surfaces of small genus is the case N4, where it still
remains unclear if the minimal number of vertices for a realization is 9 or 10." Their Table 1 lists N4 with 9
vertices as "?(37)": none of the 37 triangulations was realized and none was shown non-realizable. Their heuristic
search on all 37 found nothing [BL, Section 5], and they realized at least 112 of the 13,657 triangulations with 10
vertices [BL, Theorem 5.5]. `certificates/ten-vertex-immersion.json` gives one such realization with integer
coordinates, checked exactly by `verify.py`.

**What "realization" means.** As in [BL, Section 2] and [L, Section 1]: for a triangulation Δ (a simplicial complex
whose underlying space is the surface) and a map ψ from its vertices to R^3, ψ is a polyhedral realization when the
simplex-wise linear map φ_ψ: |Δ| → R^3 it induces is locally injective, that is, a simplex-wise linear immersion
(for orientable surfaces [BL] require an embedding). The question and the theorem are about triangulations;
polyhedral surfaces with non-triangular faces are not considered here.

With 8 or fewer vertices N4 has no triangulation at all: a triangulation of a closed surface with Euler
characteristic −2 and n vertices has 3(n + 2) edges (from 3F = 2E and n − E + F = −2), and 3(n + 2) ≤ n(n − 1)/2
needs n ≥ 9.

## Why the refutations prove the theorem

Let Δ be a triangulation of a closed surface on the vertices 0, …, n − 1, ψ a map from them to R^3, φ the
simplex-wise linear map, and h(v) = (1, ψ(v)) ∈ R^4. For four vertices let χ(a, b, c, d) be the sign of
det(h(a), h(b), h(c), h(d)) (the rows of a 4 × 4 matrix). ψ is in *general position* when all these determinants
are nonzero, that is, when no four of the points lie on a plane. The *star* st(v) is the union of the triangles of Δ
that contain v.

**Lemma 1.** φ is locally injective if and only if, for every vertex v, φ is injective on st(v).

*Proof.* If φ is injective on every star, a point x of |Δ| lies in the open star of a vertex v of the simplex
carrying it (the union of the relative interiors of the simplices that contain v), an open set on which φ is
injective. Conversely, let φ be locally injective and let T1, T2 be triangles of st(v).

1. φ(T1) is a nondegenerate triangle; otherwise φ is not injective near any interior point of T1.
2. If T1 and T2 share an edge vw, their images meet only in φ(vw): if the planes of φ(T1) and φ(T2) differ, both
   images meet the line of φ(vw) only in φ(vw); if the planes agree, the third vertices lie on opposite sides of
   that line, since otherwise φ is not injective near the midpoint of vw.
3. If T1 and T2 share only v (two triangles of st(v) that share a second vertex w share the edge vw), their images
   meet only in φ(v): φ(T1) ∩ φ(T2) is convex, so if it holds a point other than φ(v), it holds such points
   arbitrarily close to φ(v), which are images of distinct points of T1 and T2 close to v.

So φ(T1) ∩ φ(T2) = φ(T1 ∩ T2) for any two triangles of st(v). If φ(x) = φ(y) with x ∈ T1 and y ∈ T2, then
φ(x) ∈ φ(T1 ∩ T2), and as φ is injective on T1 and on T2, both x and y lie in T1 ∩ T2, so x = y. ∎

**Lemma 2.** Let ψ be in general position. Then φ is injective on st(v) if and only if, for any two triangles vab
and vcd of st(v) with {a, b} ∩ {c, d} = ∅, the segment ψ(a)ψ(b) does not meet the triangle ψ(v)ψ(c)ψ(d) and the
segment ψ(c)ψ(d) does not meet the triangle ψ(v)ψ(a)ψ(b).

*Proof.* If ψ(a)ψ(b) meets ψ(v)ψ(c)ψ(d) in a point p, then p = φ(x) = φ(y) with x on the edge ab and y in vcd, and
x ≠ y since ab and vcd are disjoint in Δ. Conversely, assume no such crossing. Every triangle image is
nondegenerate. Two triangles vwa and vwb sharing an edge lie in different planes (v, w, a, b are not coplanar), so
their images meet only in φ(vw). For two triangles vab and vcd sharing only v, the planes differ and meet in a line
L through φ(v); φ(vab) ∩ L is a segment from φ(v) to a point e1 of ψ(a)ψ(b), possibly just φ(v), and likewise
φ(vcd) ∩ L ends at a point e2 of ψ(c)ψ(d). If the images met in a point other than φ(v), both segments would
leave φ(v) in the same direction, and the shorter one would end in the other triangle: e1 ∈ φ(vcd) or
e2 ∈ φ(vab), a crossing. So all pairs meet as in the proof of Lemma 1, and φ is injective on st(v). ∎

**Lemma 3.** If Δ has a polyhedral realization, it has one in general position.

*Proof.* Let U be the set of maps ψ for which φ is locally injective. By Lemma 1 and its proof, ψ ∈ U if and only
if (i) every triangle image is nondegenerate, (ii) any two triangles sharing an edge vw have images meeting only in
φ(vw), and (iii) any two triangles of a star sharing only v have images meeting only in φ(v). Each condition is
open in ψ:

- (i) The cross product of two edge vectors is nonzero.
- (ii) With n1, n2 the cross products of ψ(w) − ψ(v) with ψ(a) − ψ(v) and with ψ(b) − ψ(v), the images meet
  outside φ(vw) exactly when the triangles are coplanar with a and b on the same side, that is, when n1 and n2
  are positively parallel; given (i), the opposite is |n1 × n2| > 0 or n1 · n2 < 0.
- (iii) With a′ = ψ(a) − ψ(v) and so on, the images of vab and vcd meet outside φ(v) exactly when some
  x1 = s a′ + (1 − s) b′ and x2 = t c′ + (1 − t) d′, s, t ∈ [0, 1], are positively parallel. Given (i), x1 and
  x2 are nonzero, so the opposite is min over (s, t) ∈ [0, 1]^2 of max(|x1 × x2|, −x1 · x2) > 0, and this
  minimum of a continuous function over a compact square depends continuously on ψ.

So U is open. The maps in general position are the complement of the zero sets of finitely many nonzero
polynomials, a dense set. If U is not empty, it meets that set. ∎

General position also makes the 9 points distinct, so no separate argument about coinciding vertices is needed.

**Lemma 4.** Let ψ be a realization of Δ in general position with χ(0, 1, 2, 3) = +. Then χ satisfies every clause
of `immersion_cnf(Δ)` in `verify.py` (variable k + 1 is χ of the k-th sorted 4-subset).

The condition χ(0, 1, 2, 3) = + costs nothing: a reflection of R^3 turns a realization into a realization and
negates every determinant. The clauses come in four groups.

1. **Orientation.** The unit clause χ(0, 1, 2, 3) = +.
2. **Three-term Grassmann–Plücker relations.** For vectors e, f, a, b, c, d of R^4,
   [efab][efcd] − [efac][efbd] + [efad][efbc] = 0, where [wxyz] = det(w, x, y, z). If e, f are dependent, every
   term is 0. Otherwise [efxy] = c · det2(x̄, ȳ) for a constant c ≠ 0, where x̄ is the image of x in
   R^4 / span(e, f) ≅ R^2, and the expression becomes c² times [āb̄][c̄d̄] − [āc̄][b̄d̄] + [ād̄][b̄c̄]. That is
   multilinear in four vectors of R^2 and changes sign under each adjacent transposition, so it is alternating and
   therefore 0. Three nonzero numbers with sum 0 do not all have one sign; for each choice of e < f and
   a < b < c < d among the other points, 16 clauses exclude the sign assignments where the three products agree.
3. **Acyclicity.** For a sorted 5-set X = (x0, …, x4), the numbers λ_i = (−1)^i det(h(X without x_i)) satisfy
   Σ λ_i h(x_i) = 0 (Laplace expansion of a 5 × 5 determinant with a repeated column). In general position all
   λ_i are nonzero and every linear dependency of the five vectors h(x_i) is a multiple of λ (any four of them are
   independent). The first coordinate gives Σ λ_i = 0, so the *circuit signs* σ_i = (−1)^i χ(X without x_i) are
   not all equal; two clauses per 5-set exclude σ = (+, +, +, +, +) and σ = (−, −, −, −, −).
4. **Crossings (Radon partitions).** For distinct points p, q, x, y, z in general position, the segment ψ(p)ψ(q)
   meets the triangle ψ(x)ψ(y)ψ(z) if and only if σ_p = σ_q = −σ_x = −σ_y = −σ_z on X = {p, q, x, y, z}. If they
   meet in α ψ(p) + (1 − α) ψ(q) = β ψ(x) + γ ψ(y) + δ ψ(z) with α ∈ [0, 1], β, γ, δ ≥ 0, β + γ + δ = 1, then
   α h(p) + (1 − α) h(q) − β h(x) − γ h(y) − δ h(z) = 0 is a dependency, hence a nonzero multiple of λ, with all
   coefficients nonzero and the stated signs. Conversely, scale λ so that λ_p + λ_q = 1 with λ_p, λ_q > 0; then
   −λ_x − λ_y − λ_z = 1, and λ_p ψ(p) + λ_q ψ(q) = −λ_x ψ(x) − λ_y ψ(y) − λ_z ψ(z) is a common point. For every
   vertex v and every pair of triangles vab, vcd of st(v) with {a, b} ∩ {c, d} = ∅, two clauses exclude the
   partition {a, b} | {v, c, d} and two exclude {c, d} | {v, a, b}. By Lemmas 1 and 2 a realization in general
   position has none of these partitions.

The probe encoding `search/immersion_cnf.py` wrote four clauses per crossing: p and q on opposite sides of the plane
of x, y, z, and the line pq on one side of each edge of the triangle, with either common sign. Two of the four
exclude σ = ±(+, +, +, +, +) on {p, q, x, y, z} and only repeat acyclicity, so `verify.py` writes the other two,
which are the partition {p, q} | {x, y, z}. ∎

**Lemma 5.** Up to isomorphism there are exactly 37 triangulations of closed surfaces with 9 vertices and Euler
characteristic −2, and all are non-orientable.

*Proof (carried out by `verify.py`).* Such a triangulation has 33 edges, so exactly 3 of the 36 vertex pairs are
not edges. A graph with 3 edges is determined up to isomorphism by the number of vertices it touches and its
largest degree: 6 vertices, three disjoint edges; 5, a path with two edges and a disjoint edge; 4 and largest
degree 2, a path with three edges; 4 and degree 3, a star; 3, a triangle. After relabeling, the missing edges are
one of these five. For each, `closed_surfaces_on_graph` lists every set of triangles of the remaining graph in which
every edge lies in exactly two triangles and every vertex link is one cycle. It is a complete backtracking search:
it branches on an edge with the fewest admissible triangles, and in the i-th branch the triangles of the earlier
branches are excluded, so the branches split the solutions without loss; it prunes only triangle sets in which an
edge lies in three triangles or a vertex link closes a cycle on fewer than all neighbours of the vertex, which no
solution contains. Two triangulations with the same missing edges are isomorphic exactly when an automorphism of
the missing-edge graph maps one onto the other, so the isomorphism classes are the orbits under those automorphisms.
The search finds 9, 16, 8, 3 and 1 classes for the five graphs (in the order above), 37 in all. Each is a connected
closed surface (the edge graph is connected), has Euler characteristic 9 − 33 + 22 = −2, and is non-orientable, so
each is a triangulation of N4. ∎

**Proof of the theorem.** Suppose a 9-vertex triangulation of N4 has a polyhedral realization. A relabeled copy
has one too, so by Lemma 5 one of the 37 canonical representatives has a realization, by Lemma 3 one in general
position, and after a reflection, by Lemma 4, its signs satisfy `immersion_cnf` of that representative. Each of these
37 formulas has an LRAT refutation in `certificates/nine-vertex-refutations.lrat.xz` that `verify.py` checks. ∎

## Checks

`python3 -E -B -O verify.py` uses the Python standard library only. It checks:

1. The SHA-256 of `sources/manifolds_lex_d2_n9_o0_g4.txt` against the value recorded in `verify.py`.
2. Lemma 5: the enumeration from scratch, the 37 classes and their missing-edge graphs, that each is a connected
   closed surface with Euler characteristic −2, and that none is orientable.
3. Agreement: the 37 classes are exactly the 37 entries of Lutz's list in `sources/` (the proof does not use the
   list).
4. For each of the 37 canonical representatives, it builds the CNF and checks the LRAT refutation: lemma ids
   increase, every hint is present, every hint but the last is unit under the negated lemma and the literals the
   earlier hints forced, the last hint is falsified, RAT steps and malformed lines are rejected, and the last lemma
   is the empty clause. Each block of the refutation file must be in canonical form and the blocks must cover
   the 37 classes once each.
5. The 10-vertex realization: the triangulation is a connected closed surface with Euler characteristic −2 and is
   non-orientable; no four of the integer points are coplanar; no star pair has a crossing (Lemma 2). By Lemmas 1
   and 2 the points give a polyhedral realization.

`--skip-refutations` leaves out step 4 for a quick run; such a run ends with exit status 2 and does not claim the
theorem. The full run takes about 35 seconds.

`python3 -m unittest test_verify` runs the tests: the shipped files pass; a run without the refutations ends with
status 2; a changed line of a shipped refutation, a hint that is not unit, hints after the conflict, a RAT hint, a
deleted clause used as a hint, a deletion of a negative id, a triangulation line without triangles and a proof
without the empty clause are rejected;
a moved vertex of the 10-vertex realization is rejected; the determinant matches the Laplace expansion; the signed
minors give the affine dependency of five points; the three-term relation holds; the Radon signs agree with an exact
segment–triangle test; the signs of a point configuration satisfy the CNF exactly when the configuration is a
realization; canonical forms ignore relabeling and separate Lutz's 37 entries; the automorphism groups of the five
missing-edge graphs have orders 288, 96, 240, 720 and 4320.

## How the refutations were made

`search/make_refutations.py` writes each CNF (126 variables; 20,869 to 20,889 clauses: 1 orientation clause, 20,160
Grassmann–Plücker clauses, 252 acyclicity clauses and the crossing clauses), runs CaDiCaL 3.1.0 with a DRAT proof,
has drat-trim check the proof backwards and write the lemmas it used as LRAT, and checks that LRAT with `lrat-check`
from drat-trim. Each CNF is refuted in about one second. The 37 refutations hold 389,048 lemmas (14.1 MB with xz,
61 MB as text); the standard-library checker in `verify.py` checks them in about 15 seconds.

## How the 10-vertex realization was found

`search/ten_vertex_sat.py` solved the CNF for the 13,657 triangulations of N4 with 10 vertices in Lutz's list
`manifolds_lex_d2_n10_o0_g4.txt.gz` (SAT for 7,773 of them; see the controls below). `search/realize.py` with the
compiled `search/anneal.c` then ran simulated annealing on SAT entries, moving one point at a time and lowering, for
every forbidden partition that is present, the smallest |λ_i| relative to the sum of all |λ_j| (how far the five
points are from leaving the partition); it rounds a configuration without crossings to integers and keeps it only if
`verify.immersion_problem` accepts it. Entry #3244 gave the realization in `certificates/ten-vertex-immersion.json`,
with coordinates of absolute value at most 95. As a control the same search found an integer realization of entry #42
of the 9-vertex projective planes (`manifolds_lex_d2_n9_o0_g1.txt`), and none of the 6-vertex projective plane, which
has none.

## Controls

The encoding, run on surfaces whose answer is known or partly known (CaDiCaL; for the 9-vertex and smaller rows a 300 s
limit per instance, each solved in under one second):

| Surface, vertices | Known | SAT | UNSAT |
| :--- | :--- | ---: | ---: |
| sphere, 8 | all realizable | 14 | 0 |
| torus, 7 (Császár) | realizable | 1 | 0 |
| projective plane, 6, 7, 8 | 0 of 20 realizable [Bre90] | 0 | 20 |
| Klein bottle, 8 | 0 of 6 realizable [Cer94] | 0 | 6 |
| projective plane, 9 | at least 50 of 134 realizable [BL, Table 1] | 60 | 74 |
| N3, 9 | at least 4 of 133 realizable [BL, Theorem 5.4] | 5 | 128 |
| N5, 9 | 0 of 2 [L, Theorem 1] | 0 | 2 |
| N4, 9 | open | 0 | 37 |
| N4, 10 | at least 112 of 13,657 realizable [BL, Theorem 5.5] | 7,773 | 5,884 |

A SAT answer means only that the sign conditions can be met; it does not give a realization. The 10-vertex row (600 s
limit, no instance ran out) comes from `search/ten_vertex_sat.py`; its UNSAT answers would show 5,884 of the 13,657
triangulations not realizable, but no proofs were kept for them, so that count is not claimed here. All rows but the
last used the probe encoding `search/immersion_cnf.py` (four sign patterns per crossing instead of the two
partitions, and no orientation clause), which has the same models up to mirror images; the 9-vertex N4 row also holds
for the encoding of `verify.py`, whose 37 refutations are checked.

## Audits

Two models from other vendors audited the proof and the code, read-only, with the brief to find any error that would
make the claim false or the check unsound:

- GPT (gpt-6.2-sol, reasoning effort high) judged it sound. It ran the verifier and its own tests, and reported a
  run with `--skip-refutations` that still printed the theorem, hints after the conflict that the LRAT checker
  skipped, lenient parsing of deletion lines and block headers, and a wrong section number for the quote. All are
  fixed; a second GPT pass judged the fixes sound and noted `-0` accepted as a terminator, now rejected.
- Gemini (gemini-4-neon-medium) read every lemma and function and judged it sound, with no problems found.

## Files

- `verify.py`, `test_verify.py`: the exact check (standard library only) and its tests.
- `certificates/nine-vertex-refutations.lrat.xz`: for each of the 37 classes, a line `t` with its 22 triangles in
  canonical form, then the LRAT refutation of its CNF.
- `certificates/ten-vertex-immersion.json`: a 10-vertex triangulation of N4 and integer points realizing it.
- `sources/manifolds_lex_d2_n9_o0_g4.txt`: Lutz's list of the 37 triangulations, for the agreement check.
- `search/make_refutations.py`: writes the refutation file (needs cadical, drat-trim and lrat-check).
- `search/ten_vertex_sat.py`: the SAT answers for a whole Lutz list.
- `search/realize.py`, `search/anneal.c`: the annealing search for integer realizations; nothing in them is
  trusted.
- `search/immersion_cnf.py`: the probe encoding used for the first rows of the controls.
- `prior-work.md`: the sources and the prior-art searches.

## Reproduce

```
python3 -E -B -O verify.py
python3 -m unittest test_verify
python3 search/make_refutations.py WORKDIR certificates/nine-vertex-refutations.lrat.xz --jobs 6
```

## References

- [BL] U. Brehm and U. Leopold, *Polyhedral embeddings and immersions of many triangulated 2-manifolds with few
  vertices*, arXiv:1603.04877 (2016).
- [L] U. Leopold, *Non-existence of polyhedral immersions of triangulated surfaces in R^3*, Beitr. Algebra Geom. 58
  (2017) 247–265, DOI 10.1007/s13366-016-0319-1, arXiv:1606.04848.
- [Bre90] U. Brehm, *How to build minimal polyhedral models of the Boy surface*, Math. Intelligencer 12 (1990),
  no. 4, 51–56.
- [Cer94] D. P. Cervone, *Vertex-minimal simplicial immersions of the Klein bottle in three space*, Geom. Dedicata 50
  (1994) 117–141.
- T. Sulanke and F. H. Lutz, *Isomorphism-free lexicographic enumeration of triangulated surfaces and 3-manifolds*,
  European J. Combin. 30 (2009) 1965–1979, arXiv:math/0610022; the lists on Lutz's page "The Manifold Page".
- L. Schewe, *Nonrealizable minimal vertex triangulations of surfaces: showing nonrealizability using oriented
  matroids and satisfiability solvers*, Discrete Comput. Geom. 43 (2010) 289–302, arXiv:0801.2582.
