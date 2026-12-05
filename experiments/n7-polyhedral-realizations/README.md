# No triangulation of the non-orientable surface of genus 7 with 10 vertices has a polyhedral realization

## Result

**Theorem.** No triangulation of the non-orientable surface N7 of genus 7 (Euler characteristic −5) with 10
vertices has a polyhedral realization in R^3. Hence every polyhedral realization of N7 has at least 11 vertices.

Ten is the least number of vertices of any triangulation of N7 (Heawood's bound), and a 10-vertex triangulation
with Euler characteristic −5 has 3(10 + 5) = 45 = C(10, 2) edges, so all of them are neighborly. Leopold [L,
Section 4] asks about exactly these: "It would be interesting to know what the situation is for the fourteen
neighborly 10-vertex triangulations of N7 which are listed in [23]" ([23] is Lutz's Manifold Page). The theorem
answers the question: none of the fourteen is realizable. Brehm and Leopold found vertex-minimal realizations of all
non-orientable surfaces up to N6 except N4 [BL, Section 7]; `experiments/nonorientable-surface-immersions` showed
that N4 needs 10 vertices, one more than its triangulations. N7 is the next surface, and it needs at least one more
vertex than its triangulations as well.

Whether 11 vertices suffice is open. A search over the 11-vertex triangulations made by splitting a vertex of one of
the fourteen found 19 that pass the sign conditions of Lemma 4 but no realization of any of them (see "The search for
an 11-vertex realization").

**What "realization" means.** As in [BL, Section 2] and [L, Section 1]: for a triangulation Δ (a simplicial complex
whose underlying space is the surface) and a map ψ from its vertices to R^3, ψ is a polyhedral realization when the
simplex-wise linear map φ_ψ: |Δ| → R^3 it induces is locally injective, that is, a simplex-wise linear immersion.
The question and the theorem are about triangulations; polyhedral surfaces with non-triangular faces are not
considered here.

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

General position also makes the points distinct, so no separate argument about coinciding vertices is needed.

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
   position has none of these partitions. ∎

**Lemma 5.** Up to isomorphism there are exactly 14 triangulations of closed surfaces with 10 vertices and Euler
characteristic −5, and all are non-orientable.

*Proof (carried out by `verify.py`).* Such a triangulation has 3(10 + 5) = 45 edges, so its edge graph is K10, every
vertex has degree 9, and the link of every vertex is one cycle through the other nine. Relabeling the vertices 1, …,
9 along the link of 0 makes that link the cycle 1, 2, …, 9, so every isomorphism class has a member that contains
the nine triangles {0, i, i + 1} (i = 1, …, 8) and {0, 1, 9}. `closed_surfaces_on_graph(10, (), STAR_OF_ZERO)` lists
every set of triangles on K10 that contains these nine, in which every edge lies in exactly two triangles and every
vertex link is one cycle. It is a complete backtracking search: it branches on an edge with the fewest admissible
triangles, and in the i-th branch the triangles of the earlier branches are excluded, so the branches split the
solutions without loss; it prunes only triangle sets in which an edge lies in three triangles or a vertex link
closes a cycle on fewer than all neighbours of the vertex, which no solution contains. `canonical_form` labels the
vertices from each flag (an ordered triangle) by a rule that uses only incidences and takes the least result, so two
triangulations have the same form exactly when they are isomorphic. The rule always finds a next vertex: while some
vertex is unlabeled, the triangles are not all fully labeled, and since any two triangles are joined by a chain of
triangles that share edges (each link is one cycle and the surface is connected), some edge lies in a fully labeled
triangle and in one with an unlabeled vertex. The 18 relabelings of 1, …, 9 that keep the cycle (rotations and
reflections) map the list onto itself and do not change forms, so `verify.py` computes the form once for each of
their orbits. It finds 14 forms. Each is a connected closed surface (its graph is K10) with Euler characteristic 10
− 45 + 30 = −5, odd, so it is non-orientable (`verify.py` also checks this directly), and it is a triangulation of
N7. ∎

**Proof of the theorem.** Suppose a 10-vertex triangulation of N7 has a polyhedral realization. A relabeled copy
has one too, so by Lemma 5 one of the 14 canonical representatives has a realization, by Lemma 3 one in general
position, and after a reflection, by Lemma 4, its signs satisfy `immersion_cnf` of that representative. Each of these
14 formulas has an LRAT refutation in `certificates/ten-vertex-refutations.lrat.xz` that `verify.py` checks. ∎

## Checks

`python3 -E -B -O verify.py` uses the Python standard library only. It checks:

1. The SHA-256 of `sources/manifolds_lex_d2_n10_o0_g7.txt` against the value recorded in `verify.py`.
2. Lemma 5: the enumeration from scratch, the 14 classes, that each is a connected closed surface with Euler
   characteristic −5, and that none is orientable.
3. Agreement: the 14 classes are exactly the 14 entries of Lutz's list in `sources/` (the proof does not use the
   list).
4. For each of the 14 canonical representatives, it builds the CNF and checks the LRAT refutation: lemma ids
   increase, every hint is present, every hint but the last is unit under the negated lemma and the literals the
   earlier hints forced, the last hint is falsified, RAT steps and malformed lines are rejected, and the last lemma
   is the empty clause. Each block of the refutation file must be in canonical form and the blocks must cover the
   14 classes once each.

`--skip-refutations` leaves out step 4 for a quick run; such a run ends with exit status 2 and does not claim the
theorem. The full run takes about 50 seconds.

`python3 -m unittest test_verify` runs the tests: the shipped files pass; a run without the refutations ends with
status 2; a changed line of a shipped refutation, a hint that is not unit, hints after the conflict, a RAT hint, a
deleted clause used as a hint, a deletion of a negative id, `-0` as a terminator, numbers such as `1_0` or `+1`, a
triangulation line without triangles and a proof without the empty clause are rejected; the determinant matches the
Laplace expansion; the signed minors give the affine dependency of five points; the three-term relation holds; the
Radon signs agree with an exact segment–triangle test; for Császár's torus and random points, the signs satisfy the
CNF exactly when the points give an immersion, and a moved vertex is rejected; canonical forms ignore relabeling and
separate Lutz's 14 entries; with a fixed star the search finds the one labeled 6-vertex projective plane and the two
labeled 7-vertex tori that contain it.

## How the refutations were made

`search/make_refutations.py` writes each CNF (210 variables and 51,805 clauses: 1 orientation clause, 50,400
Grassmann–Plücker clauses, 504 acyclicity clauses and 900 crossing clauses), runs CaDiCaL 3.1.0 with a DRAT proof,
has drat-trim check the proof backwards and write the lemmas it used as LRAT, and checks that LRAT with `lrat-check`
from drat-trim. Each CNF is refuted in 3 to 11 seconds. The 14 refutations hold 820,594 lemmas (43.1 MB with xz,
173 MB as text); a full run of `verify.py`, enumeration included, takes about 50 seconds. The encoding is the one
of `experiments/nonorientable-surface-immersions`, whose controls on surfaces with known answers (spheres, tori,
projective planes, Klein bottles, N3, N5) agree with the literature.

## The search for an 11-vertex realization

Splitting a vertex v of a 10-vertex triangulation at two vertices a, b of its link replaces v by two vertices joined
by an edge, each taking the triangles of the star of v on one side of a and b, and adds the triangles {v, v′, a} and
{v, v′, b}. The result has 11 vertices, 48 edges and 32 triangles and is again a triangulation of N7.
`search/split_sweep.py` takes every vertex of the 14 classes and every pair a, b that is not adjacent on its 9-cycle
link (14 × 10 × 27 = 3,780 splits), keeps one split per orbit of the automorphism group of the class (orders 2, 1,
5, 1, 6, 2, 1, 2, 1, 2, 3, 9, 12 and 60 for Lutz's entries 1 to 14), which leaves 1,884, and runs CaDiCaL on the CNF
of each with a 300-second limit. Every instance was answered within 28 seconds: 1,865 UNSAT and 19 SAT (15 from
entry 2 and one each from entries 5, 7, 9 and 13). The 19 are in `search/eleven-vertex-sat-splits.jsonl`.
`search/realize_splits.py` then ran the annealing of `search/anneal.c` (from
`experiments/nonorientable-surface-immersions`) on them for 20 minutes, 21 runs of 2,000,000 steps per split, and no
run ended with a realization.

These counts and times are those the run reported; besides the 19 SAT splits, nothing of it is kept. No proofs were
kept for the UNSAT answers, so those splits are not shown to be unrealizable, and a failed annealing run proves
nothing. Not searched: splits at adjacent link vertices (which subdivide a triangle of the 10-vertex triangulation)
and the 11-vertex triangulations of N7 that are not vertex splits of a 10-vertex one.

## Audits

Two models from other vendors audited the proof and the code, read-only, with the brief to find any error that would
make the claim false or the check unsound:

- GPT (gpt-6.2-sol, reasoning effort high) judged it sound. It ran `verify.py --skip-refutations` and its own checks,
  and reported a wrong count in Lemma 5 ("ten" fixed triangles for nine), a missing step in the argument that the
  canonical labeling always finds a next vertex, and number parsing that let Python's `int` accept forms such as
  `1_0`. All three are fixed; proof and triangulation lines are now matched against a strict pattern. It also noted
  that `closed_surfaces_on_graph` assumes its fixed triangles lie on the graph, which holds for K10, and that invalid
  data after the xz stream is ignored; neither changes which clauses are checked. A second pass judged the fixes
  sound; Unicode spaces at the end of a line, which it found still accepted, are now rejected.
- Gemini (gemini-4-neon-medium) went through the five lemmas and the four parts of the code named in the brief and
  judged it sound, reporting the same wrong count.

## Files

- `verify.py`, `test_verify.py`: the exact check (standard library only) and its tests.
- `certificates/ten-vertex-refutations.lrat.xz`: for each of the 14 classes, a line `t` with its 30 triangles in
  canonical form, then the LRAT refutation of its CNF.
- `sources/manifolds_lex_d2_n10_o0_g7.txt`: Lutz's list of the 14 triangulations, for the agreement check.
- `search/make_refutations.py`: writes the refutation file (needs cadical, drat-trim and lrat-check).
- `search/split_sweep.py`, `search/realize_splits.py`, `search/anneal.c`: the search for an 11-vertex realization;
  nothing in them is trusted.
- `search/eleven-vertex-sat-splits.jsonl`: the 19 splits whose CNF is satisfiable, each with its Lutz entry, the
  vertex split, the two link vertices and its 32 triangles.
- `search/surfaces.py`, `search/handle_cuts.py`, `search/vertex_splits.py`: the probes of other questions recorded
  in `prior-work.md`.
- `prior-work.md`: the sources, the probes and the prior-art searches.

## Reproduce

```
python3 -E -B -O verify.py
python3 -m unittest test_verify
python3 search/make_refutations.py WORKDIR certificates/ten-vertex-refutations.lrat.xz --jobs 14
python3 search/split_sweep.py --jobs 14 > splits.jsonl
cc -O2 -o anneal search/anneal.c -lm && python3 search/realize_splits.py splits.jsonl ./anneal --jobs 14 --minutes 20
```

## References

- [L] U. Leopold, *Non-existence of polyhedral immersions of triangulated surfaces in R^3*, Beitr. Algebra Geom. 58
  (2017) 247–265, DOI 10.1007/s13366-016-0319-1, arXiv:1606.04848.
- [BL] U. Brehm and U. Leopold, *Polyhedral embeddings and immersions of many triangulated 2-manifolds with few
  vertices*, arXiv:1603.04877 (2016).
- T. Sulanke and F. H. Lutz, *Isomorphism-free lexicographic enumeration of triangulated surfaces and 3-manifolds*,
  European J. Combin. 30 (2009) 1965–1979, arXiv:math/0610022; the lists on Lutz's page "The Manifold Page".
- F. H. Lutz, *Enumeration and random realization of triangulated surfaces*, arXiv:math/0506316 (Figure 5,
  Császár's torus, used in the tests).
- L. Schewe, *Nonrealizable minimal vertex triangulations of surfaces: showing nonrealizability using oriented
  matroids and satisfiability solvers*, Discrete Comput. Geom. 43 (2010) 289–302, arXiv:0801.2582.
