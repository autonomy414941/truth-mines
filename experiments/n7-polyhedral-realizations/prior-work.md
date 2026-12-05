# Prior work: polyhedral realizations of the non-orientable surface of genus 7 with few vertices

## The question

Leopold, "Non-existence of polyhedral immersions of triangulated surfaces in R^3", arXiv:1606.04848v1 (15 June
2016; Beitr. Algebra Geom. 58 (2017) 247-265), Section 4 ("Remarks"):

> For non-orientable neighborly triangulations, Brehm [11] noted that 6 vertices do not suffice to create the
> required triple point in a polyhedral realization of a projective plane (see also the discussion on triple points
> above). In this paper, we have now demonstrated non-realizability for the neighborly 9-vertex-triangulations of
> N5. It would be interesting to know what the situation is for the fourteen neighborly 10-vertex triangulations of
> N7 which are listed in [23].

Reference [23] is Lutz's Manifold Page. Its file `manifolds_lex_d2_n10_o0_g7.txt` (Sulanke and Lutz,
arXiv:math/0610022) has 14 entries with 30 triangles each, f = (10, 45, 30).

Brehm and Leopold, arXiv:1603.04877v1, Section 7 ("Final Remarks"), on vertex-minimal realizations:

> In all other cases of orientable surfaces of genus up to 5 and non-orientable surfaces of genus up to 6 we have
> found vertex-minimal realizations.

So the least vertex count of a polyhedral realization is known up to N6 (N4 since `experiments/
nonorientable-surface-immersions`), and N7 is the next case. Heawood's bound n >= (7 + sqrt(49 - 24 chi)) / 2 = 10
for chi = -5 makes 10 the least vertex count of any triangulation of N7, and a 10-vertex triangulation with
chi = -5 has 3(10 + 5) = 45 = C(10, 2) edges, so every 10-vertex triangulation of N7 is neighborly.

The definition of a polyhedral realization is that of Section 2 of Brehm and Leopold and Section 1 of Leopold: a
vertex map psi: V -> R^3 whose simplex-wise linear extension is locally injective (an immersion).

## What has happened since

- Searches of arXiv, OpenAlex, Hexagon, Zenodo, GitHub, Palomar and lefttosolve (below), and web searches for later
  work by Brehm or Leopold, found no answer to Leopold's question and no other treatment of N7 with 10 vertices.
- Bokowski and H., "Polyhedral Embeddings of Triangular Regular Maps of Genus g, 2 <= g <= 14, and Neighborly
  Spatial Polyhedra", Symmetry 17 (2025) 622, surveys orientable polyhedra; its abstract does not touch N7.
- The method is the one of `experiments/nonorientable-surface-immersions`, which settled N4; Schewe
  (arXiv:0801.2582) first used SAT over oriented matroids for embeddings of orientable surfaces.

## Probe

The immersion CNF of `verify.immersion_cnf` (CaDiCaL, no proofs kept):

| Triangulations of N7 | SAT | UNSAT | Time per instance |
| :--- | ---: | ---: | :--- |
| the 14 with 10 vertices | 0 | 14 | 3-11 s |
| 60 random 11-vertex splits of them | 1 | 59 | 3-29 s |

## Other questions probed while choosing the topic

These were run before the topic was chosen, with the embedding CNF of `search/surfaces.py` (the same chirotope
clauses, and the crossing clauses for every edge and triangle without a common vertex). They are probe answers, not
results.

- Hougardy, Lutz and Zelke (arXiv:math/0608538, Conjecture 4): every triangulation of an orientable surface of
  genus at most 4 is realizable. Schewe (Section 5), Brehm and Leopold (Section 7) and Tsuchiya (thesis, Yokohama
  National University, 2012, Problem 1) list genus 2 to 4 as open. Schewe's non-realizable genus-5 triangulation
  2121_1 gives an UNSAT CNF in 172 s, reproducing his result. `search/handle_cuts.py` removes k edge-connected
  triangles so that the rest stays connected and has one handle fewer: none exist for k <= 6, and all 24 cuts with
  k = 7 (genus 4, two boundary circles, 53 edges) are SAT in 1-3 s, so cutting handles off this obstruction does
  not give a genus-4 counterexample.
- The fewest vertices of a polyhedral embedding of the orientable surface of genus 6: Schewe proved that none of the
  59 twelve-vertex triangulations embeds. For 40 random 13-vertex triangulations made by `search/vertex_splits.py`
  (one vertex split), 36 are UNSAT (100-391 s) and 4 SAT. No source found says whether 13 vertices suffice.

## Prior-art check

- Checked at (UTC): `2026-12-05T02:21:47Z`
- Overall status: `hits_found` (zero hits does not prove novelty; also verify domain databases and re-check before publication)
- Terms: queries=['neighborly triangulation N7', 'non-orientable surface of genus 7', 'neighborly 10-vertex triangulations', 'polyhedral immersion non-orientable', 'polyhedral realization N7', 'Leopold polyhedral immersions', 'Brehm Leopold non-orientable surfaces few vertices', 'minimal number of vertices polyhedral realization non-orientable'], declarations=[], constants=[]
- Results kept per query and venue: `10` (a venue can hold more than it shows here)

| Venue | Status | Queries | Hits | Notes |
| :--- | :--- | ---: | ---: | :--- |
| `upstream_prs_issues` | `ok` | 8 | 1 |  |
| `github_issues` | `ok` | 8 | 10 |  |
| `github_repositories` | `ok` | 8 | 0 |  |
| `github_code` | `ok` | 8 | 0 |  |
| `palomar` | `ok` | 8 | 0 |  |
| `lefttosolve` | `ok` | 1 | 0 |  |
| `arxiv` | `ok` | 8 | 0 |  |
| `openalex` | `ok` | 8 | 6 |  |
| `hexagon` | `ok` | 8 | 0 |  |
| `zenodo` | `ok` | 8 | 1 |  |

### Matched external items

- `upstream_prs_issues` (2025-05-13): [google-deepmind/formal-conjectures#7 [PR/closed] ci: add script to add stats to documentation](https://github.com/google-deepmind/formal-conjectures/pull/7) — comments=1
- `github_issues` (2014-09-18): [jakiestfu/appscroll.js#7 [issue/open] Dependencies?](https://github.com/jakiestfu/AppScroll.js/issues/7) — comments=3
- `github_issues` (2014-09-24): [lbroudoux/es-google-drive-river#7 [issue/closed] Update to Elasticsearch 1.3.x](https://github.com/lbroudoux/es-google-drive-river/issues/7) — comments=1
- `github_issues` (2014-10-06): [jasperla/portroach#7 [issue/closed] bibtex incorrectly marked outdated](https://github.com/jasperla/portroach/issues/7) — comments=1
- `github_issues` (2014-10-06): [barashkenazi/patriot_client_side#7 [issue/open] ייבוא קובץ אקסל למסד הנתונים](https://github.com/BarAshkenazi/patriot_client_side/issues/7) — comments=0
- `github_issues` (2014-10-09): [jnprautomate/space-packer#7 [issue/closed] 13.3R2.6 directory does not exist](https://github.com/JNPRAutomate/space-packer/issues/7) — comments=1
- `github_issues` (2014-10-09): [nevensky/plotly-mathematica#7 [issue/open] Re[Log[x]*Sin[x^2]/Tan[x^2]]](https://github.com/Nevensky/plotly-mathematica/issues/7) — comments=0
- `github_issues` (2014-10-09): [jomijournal/jomi_theme#7 [issue/closed] Contact Us Looks Odd On Mobile/Smaller Resolutions](https://github.com/jomijournal/jomi_theme/issues/7) — comments=1
- `github_issues` (2014-10-15): [nmorse/graphlet#7 [issue/closed] remove json2html from the controls](https://github.com/nmorse/graphlet/issues/7) — comments=3
- `github_issues` (2014-10-13): [appendium/objectlabkit#7 [issue/open] Currency might have different number of Fraction digits](https://github.com/Appendium/objectlabkit/issues/7) — comments=4
- `github_issues` (2014-10-15): [acieroid/newsome#7 [issue/open] Setup mail](https://github.com/acieroid/newsome/issues/7) — comments=0
- `openalex` (2026-09-24): [Equivelar Maps on Non-Orientable Surfaces](https://doi.org/10.47191/ijmcr/v14i9.08) — Hardeep Singh, Nandini Nilakantan, Keerti Vardhan Madahar · INTERNATIONAL JOURNAL OF MATHEMATICS AND COMPUTER RESEARCH
- `openalex` (2013-08-01): [Local chromatic number of quadrangulations of surfaces](https://doi.org/10.1007/s00493-013-2771-y) — Bojan Mohar, Gábor Simonyi, Gábor Tardos · COMBINATORICA
- `openalex` (2010-01-15): [Equivelar and d-Covered Triangulations of Surfaces. I](https://doi.org/10.48550/arxiv.1001.2777) — Frank H. Lutz, T. Sulanke, Anand Kumar Tiwari · arXiv
- `openalex` (2026-03-31): [Floquet Codes from Derived Semi-Regular Hyperbolic Tessellations on Orientable and Non-Orientable Surfaces](https://doi.org/10.48550/arxiv.2603.29811) — Douglas Fernando Copatti, Giuliano G. La Guardia, Waldir Silva Soares · arXiv
- `openalex` (2016-10-07): [Non-existence of polyhedral immersions of triangulated surfaces in $$\mathbb R^3$$ R 3](https://doi.org/10.1007/s13366-016-0319-1) — Undine Leopold · Beiträge zur Algebra und Geometrie / Contributions to Algebra and Geometry
- `openalex` (2009-03-31): [Hamiltonian Submanifolds of Regular Polytopes](https://doi.org/10.1007/s00454-009-9151-9) — Felix Effenberger, Wolfgang Kühnel · Discrete & Computational Geometry
- `zenodo` (2026-10-21): [The Formula Returns 4, and at That One Point the Proof Does Not Reach ── Heawood's Formula Is a Theorem for g>=1 and Merely Returns the Right Value at g=0 ── The Simplest Surface Was Settled 78 Years Later, and by Computer ── [Paper 303]](https://doi.org/10.5281/zenodo.23531034) — Yuuki YAMAGISHI
