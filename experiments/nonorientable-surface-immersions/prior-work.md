# Prior work: the fewest vertices of a polyhedral realization of the non-orientable surface of genus 4

## The question

Brehm and Leopold, "Polyhedral Embeddings and Immersions of Many Triangulated 2-Manifolds with Few Vertices",
arXiv:1603.04877v1 (15 March 2016), Section 7 ("Final Remarks"):

> The main open problem concerning the minimal number of vertices for polyhedral realizations of surfaces of small
> genus is the case N4, where it still remains unclear if the minimal number of vertices for a realization is 9 or 10.

Section 5 ("New Results for Non-Orientable Surfaces"), before Theorem 5.5:

> For N4, processing the vertex-minimal triangulations, i.e. triangulations with 9 vertices, terminated without
> results. [...] Still, no results were found and thus it remains an open problem whether N4 can be realized with
> the minimal number of 9 vertices. However, by adding one vertex, we were able to obtain some, even symmetric,
> realizations for the non-orientable surface of genus 4.

> Theorem 5.5. At least 112 of the 13,657 triangulations of the non-orientable surface of genus 4 with 10 vertices
> possess polyhedral realizations in R3 with 2-fold rotational symmetry.

Table 1 lists N4 with 9 vertices as "?(37)": realizability unknown for all 37 triangulations.

Definition (Section 2 of the same paper): for a triangulation of a non-orientable surface, a polyhedral (geometric)
realization is a vertex map psi: V -> R^3 whose simplex-wise linear extension is locally injective, that is, a
simplex-wise linear immersion. Leopold, arXiv:1606.04848 (Beitr. Algebra Geom. 58 (2017) 247-265), Section 2.1,
adds that small vertex perturbations keep a realization a realization, so a realization in general position exists
whenever any realization exists.

Heawood's bound gives n >= 9 for Euler characteristic -2, so 9 is the least vertex count of any triangulation of
N4. The 37 nine-vertex triangulations are listed by Sulanke and Lutz (arXiv:math/0610022) on Lutz's Manifold Page,
file `manifolds_lex_d2_n9_o0_g4.txt` (37 entries, 22 triangles each, f = (9, 33, 22)).

## What has happened since

- Leopold (arXiv:1606.04848, published 2017) proves that neither of the two 9-vertex triangulations of N5 is
  polyhedrally immersible, by tracing the double curve by hand. It does not treat N4.
- Searches of arXiv, OpenAlex, Hexagon, Zenodo, GitHub, Palomar and lefttosolve (below), and web searches for later
  work by Brehm or Leopold, found no resolution of the N4 case and no oriented-matroid or SAT treatment of it.
- The closest computational precedent is Schewe (arXiv:0801.2582), who used SAT over oriented matroids to show that
  none of the 59 twelve-vertex triangulations of the orientable surface of genus 6 embeds in R^3.
- The repository kaoalllex/polyhedrons runs SAT on polyhedral immersions, but for a different question (Szilassi-type
  polyhedra with 12 faces, orientable genus 6). It does not mention N4.

## Probe

`search/immersion_cnf.py` writes, for one triangulation, a CNF over the signs chi(abcd) of the 126 four-point
determinants of 9 points (uniform rank-4 chirotope: three-term Grassmann-Pluecker relations; acyclic: no positive
circuit; immersion: no segment ab of the link of v crosses a triangle vcd of the star of v when {a,b} and {c,d} are
disjoint). An immersion in general position gives a model, so UNSAT means not polyhedrally immersible. CaDiCaL,
300 s cap per instance:

| Surface, vertices | Known | SAT | UNSAT |
| :--- | :--- | ---: | ---: |
| sphere, 8 | all realizable | 14 | 0 |
| torus, 7 (Csaszar) | realizable | 1 | 0 |
| projective plane, 6, 7, 8 | 0 of 20 realizable (Brehm) | 0 | 20 |
| Klein bottle, 8 | 0 of 6 realizable (Cervone) | 0 | 6 |
| projective plane, 9 | at least 50 of 134 realizable | 60 | 74 |
| N3, 9 | at least 4 of 133 realizable | 5 | 128 |
| N5, 9 | 0 of 2 (Leopold) | 0 | 2 |
| **N4, 9** | **open** | **0** | **37** |

Each N4 instance took under one second. Nothing here is a proof yet: the claim needs checked UNSAT proofs and an
independent check of the encoding against exact geometry.

## Prior-art check

- Checked at (UTC): `2026-12-05T00:43:22Z`
- Overall status: `hits_found` (zero hits does not prove novelty; also verify domain databases and re-check before publication)
- Terms: queries=['polyhedral immersion', 'polyhedral immersions', 'polyhedral realization', 'polyhedrally realizable', 'simplex-wise linear immersion', 'simplexwise linear', 'non-orientable surface of genus 4', 'immersed polyhedral surface'], declarations=[], constants=[]
- Results kept per query and venue: `10` (a venue can hold more than it shows here)

| Venue | Status | Queries | Hits | Notes |
| :--- | :--- | ---: | ---: | :--- |
| `upstream_prs_issues` | `ok` | 8 | 1 |  |
| `github_issues` | `ok` | 8 | 26 |  |
| `github_repositories` | `ok` | 8 | 7 |  |
| `github_code` | `ok` | 8 | 43 |  |
| `palomar` | `ok` | 8 | 0 |  |
| `lefttosolve` | `ok` | 1 | 0 |  |
| `arxiv` | `ok` | 8 | 16 |  |
| `openalex` | `ok` | 8 | 57 |  |
| `hexagon` | `ok` | 8 | 1 |  |
| `zenodo` | `ok` | 8 | 7 |  |

### Matched external items

- `upstream_prs_issues` (2025-05-13): [google-deepmind/formal-conjectures#4 [issue/closed] Update Erdős 198](https://github.com/google-deepmind/formal-conjectures/issues/4) — comments=0
- `github_issues` (2026-12-01): [tamnd/mmp-lean#149 [PR/closed] S6 step A5 (charts): the charts Spec k[S_σ] of a fan as a functor with open immersions](https://github.com/tamnd/mmp-lean/pull/149) — comments=0
- `github_issues` (2026-11-21): [fabianleonaressi95/theorem#353 [PR/closed] Construct C60 CF determining sequences for nonzero bulk disarrangement](https://github.com/fabianleonaressi95/theorem/pull/353) — comments=0
- `github_issues` (2026-12-04): [flarez123/sniper#3843 [issue/open] P0: Liu neural codes Q6.2 — resolve 3-sparse monotonicity via selective lifts](https://github.com/FlareZ123/sniper/issues/3843) — comments=6
- `github_issues` (2026-11-15): [taucetiproject/tauceti#42613 [PR/closed] [Merged by Bors] - feat: fixed-chain simplices, Bruhat-chain realizations and LS break integrality](https://github.com/TauCetiProject/TauCeti/pull/42613) — comments=5
- `github_issues` (2018-02-01): [sagemath/sage#24637 [issue/open] get Koebe polyhedron from graph](https://github.com/sagemath/sage/issues/24637) — comments=3
- `github_issues` (2026-11-28): [lefttosolve2/open-math-agents#41067 [PR/closed] wp-zeeman-conjecture](https://github.com/lefttosolve2/open-math-agents/pull/41067) — comments=0
- `github_issues` (2026-10-28): [yuma-mizuno-lean/mei#412 [PR/closed] feat: construct backward affine propagation along fixed itineraries](https://github.com/yuma-mizuno-lean/Mei/pull/412) — comments=1
- `github_issues` (2026-11-24): [lukstafi/invargent#20 [issue/open] JCA sprint notes: proof gaps, Lean-link labels and scoping found by the referee pass](https://github.com/lukstafi/invargent/issues/20) — comments=3
- `github_issues` (2026-07-16): [mathlib-initiative/etingof-representationtheory-draft1#6864 [issue/closed] feat(Ch4 #Problem4.12.8-a-iv): polyhedral realizations A₄/S₄/A₅ + final assembly of so3_classification_aux (substep of #6836, large)](https://github.com/mathlib-initiative/Etingof-RepresentationTheory-draft1/issues/6864) — comments=5
- `github_issues` (2021-04-25): [sagemath/sage#31728 [issue/open] manifolds.Sphere: Make relation to simplicial spheres more concrete](https://github.com/sagemath/sage/issues/31728) — comments=0
- `github_issues` (2026-10-29): [the-omega-institute/trureturing#23770 [issue/open] Open problem (preregistration): prove John W. Layman’s OEIS A082630 Formula 1 insertion recurrence (2003; no arXiv id)](https://github.com/the-omega-institute/trureturing/issues/23770) — comments=0
- `github_issues` (2026-11-17): [facebookresearch/atlas-lean#4598 [issue/open] Tau Ceti roadmap: incorporate scattering diagrams, wall crossing and theta functions](https://github.com/facebookresearch/atlas-lean/issues/4598) — comments=0
- `github_issues` (2026-11-09): [taucetiproject/tauceti#34894 [PR/closed] [Merged by Bors] - feat: stellar moves are weak-topology homeomorphisms for infinite complexes](https://github.com/TauCetiProject/TauCeti/pull/34894) — comments=2
- `github_issues` (2026-08-15): [taucetiproject/tauceti#3411 [PR/closed] feat: map barycentric subdivision realizations](https://github.com/TauCetiProject/TauCeti/pull/3411) — comments=2
- `github_issues` (2026-11-04): [taucetiproject/taucetiroadmap#1797 [PR/closed] GeometricTopology: the house shape, on Tau Ceti's carriers](https://github.com/TauCetiProject/TauCetiRoadmap/pull/1797) — comments=137
- `github_issues` (2026-10-14): [taucetiproject/taucetiroadmap#903 [PR/closed] Geometric topology: manifold, knot and shared supplier interfaces](https://github.com/TauCetiProject/TauCetiRoadmap/pull/903) — comments=84
- `github_issues` (2014-10-09): [dfabian/dojo_rules#4 [issue/closed] Contribute to the Kill List](https://github.com/dfabian/dojo_rules/issues/4) — comments=0
- `github_issues` (2014-10-09): [manders9/trinity_books#4 [issue/open] Add photo to profile.](https://github.com/manders9/Trinity_Books/issues/4) — comments=0
- `github_issues` (2014-10-14): [lro-diviner/divcalib#4 [issue/open] Column `sdtype` is so useful it should become part of RDR2](https://github.com/lro-diviner/divcalib/issues/4) — comments=0
- `github_issues` (2014-10-10): [nmorse/graphlet#4 [issue/closed] Implement pub and sub edges](https://github.com/nmorse/graphlet/issues/4) — comments=0
- `github_issues` (2014-10-10): [mobbr/mobbr-q2a-plugin#4 [issue/closed] Show recipients without an amount 'grayed' out](https://github.com/mobbr/mobbr-q2a-plugin/issues/4) — comments=1
- `github_issues` (2014-10-15): [acieroid/newsome#4 [issue/open] Be freebsd-independent](https://github.com/acieroid/newsome/issues/4) — comments=0
- `github_issues` (2014-10-15): [msalsbery/openseadragonviewerinputhook#4 [issue/closed] keyHandler not responding](https://github.com/msalsbery/OpenSeadragonViewerInputHook/issues/4) — comments=0
- `github_issues` (2014-10-09): [keridos/floodlights#4 [issue/open] Feature: ingame range control](https://github.com/Keridos/FloodLights/issues/4) — comments=0
- `github_issues` (2014-09-28): [dorix/asmpc#4 [issue/closed] bug #000002](https://github.com/dorix/asmpc/issues/4) — comments=0
- `github_issues` (2014-09-28): [mamoit/qt-opencv-builder#4 [issue/open] Check dependencies](https://github.com/mamoit/qt-opencv-builder/issues/4) — comments=0
- `github_repositories` (2025-12-19): [SotoHisakawa/Polyhedra-of-Constant-Gaussian-Curvature](https://github.com/SotoHisakawa/Polyhedra-of-Constant-Gaussian-Curvature)
- `github_repositories` (2025-01-14): [MeikeWeiss/DihedralEmbedding](https://github.com/MeikeWeiss/DihedralEmbedding)
- `github_repositories` (2026-03-09): [colodnerdata/PolyGraph](https://github.com/colodnerdata/PolyGraph) — Polyhedral topology and geometry using combinatorial maps, with symmetry analysis, planar embeddings, and 3D realization
- `github_repositories` (2026-10-09): [Mjx121418/Twisty-Lab](https://github.com/Mjx121418/Twisty-Lab) — A vibe-coded twisty puzzle simulator
- `github_repositories` (2026-12-04): [shubhamphal/mathoverflow-339522](https://github.com/shubhamphal/mathoverflow-339522) — Lean 4 disproof of MathOverflow 339522 on one-relator circle packing
- `github_repositories` (2023-08-01): [danberlyne/graph-braid-splitter](https://github.com/danberlyne/graph-braid-splitter) — Computes free splittings of graph braid groups.
- `github_repositories` (2023-08-23): [danberlyne/graph-braid-presenter](https://github.com/danberlyne/graph-braid-presenter) — Computes presentations of graph braid groups.
- `github_code`: [ajb2969/MLInformationRetrieval: documents/4-1712.txt](https://github.com/ajb2969/MLInformationRetrieval/blob/e7682cc2537f31fabfbc0175c61f9b5cdef1fc9a/documents/4-1712.txt) — total_matches=50
- `github_code`: [Xsardas1000/Search: big_data/04877.txt](https://github.com/Xsardas1000/Search/blob/691b97f2d946a2ff736234653bea5f22c00a5bc9/big_data/04877.txt) — total_matches=50
- `github_code`: [professorsolderin/project-lighthouse: data/hilbert/deep/600_3_c034.json](https://github.com/professorsolderin/project-lighthouse/blob/c65be885c414b02e16ea6bccf7f40cffd8b8a694/data/hilbert/deep/600_3_c034.json) — total_matches=50
- `github_code`: [kaoalllex/polyhedrons: research/12-faced-polyhedron/results.md](https://github.com/kaoalllex/polyhedrons/blob/35affe80cf08344db628d8469a71d62d1494b06b/research/12-faced-polyhedron/results.md) — total_matches=50
- `github_code`: [SotoHisakawa/Polyhedra-of-Constant-Gaussian-Curvature: README.md](https://github.com/SotoHisakawa/Polyhedra-of-Constant-Gaussian-Curvature/blob/5dd8a59c0082b9f71180b82ba11d5f7a03a93298/README.md) — total_matches=50
- `github_code`: [kaoalllex/polyhedrons: research/12-faced-polyhedron/code/immersion_sat.py](https://github.com/kaoalllex/polyhedrons/blob/35affe80cf08344db628d8469a71d62d1494b06b/research/12-faced-polyhedron/code/immersion_sat.py) — total_matches=50
- `github_code`: [tamnd/wikipedia-math: content/markdown/0883/8834365.md](https://github.com/tamnd/wikipedia-math/blob/3c7d6486ce6986856da402e7bb30dc5a2d85fa2e/content/markdown/0883/8834365.md) — total_matches=50
- `github_code`: [kaoalllex/polyhedrons: research/12-faced-polyhedron/code/immersion_anneal.py](https://github.com/kaoalllex/polyhedrons/blob/35affe80cf08344db628d8469a71d62d1494b06b/research/12-faced-polyhedron/code/immersion_anneal.py) — total_matches=50
- `github_code`: [kaoalllex/polyhedrons: research/12-faced-polyhedron/code/local_viol.py](https://github.com/kaoalllex/polyhedrons/blob/35affe80cf08344db628d8469a71d62d1494b06b/research/12-faced-polyhedron/code/local_viol.py) — total_matches=50
- `github_code`: [kaoalllex/polyhedrons: research/12-faced-polyhedron/README.md](https://github.com/kaoalllex/polyhedrons/blob/35affe80cf08344db628d8469a71d62d1494b06b/research/12-faced-polyhedron/README.md) — total_matches=50
- `github_code`: [valentinhofmann/flota: data/arxiv_maths_1e+02_train.csv](https://github.com/valentinhofmann/flota/blob/f7b2a8b57f1fcc8ca9e1ca800acf202bc51395cf/data/arxiv_maths_1e+02_train.csv) — total_matches=6
- `github_code`: [Lumi-node/1stProof-Opus-Experiment: responses/Q8/extended_thinking_continued.md](https://github.com/Lumi-node/1stProof-Opus-Experiment/blob/11d595b245e6f0b75c63c056298634b3701a9320/responses/Q8/extended_thinking_continued.md) — total_matches=6
- `github_code`: [kaoalllex/polyhedrons: research/12-faced-polyhedron/literature/literature-review.md](https://github.com/kaoalllex/polyhedrons/blob/35affe80cf08344db628d8469a71d62d1494b06b/research/12-faced-polyhedron/literature/literature-review.md) — total_matches=6
- `github_code`: [AlexenderSokolov/cross-theory-formal-database: editable-corpus/sources/183617/source0.tex](https://github.com/AlexenderSokolov/cross-theory-formal-database/blob/3b9207c03d9dc146f393f68bcb683bbc4583979a/editable-corpus/sources/183617/source0.tex) — total_matches=6
- `github_code`: [valentinhofmann/flota: data/arxiv_maths_1e+03_test.csv](https://github.com/valentinhofmann/flota/blob/f7b2a8b57f1fcc8ca9e1ca800acf202bc51395cf/data/arxiv_maths_1e+03_test.csv) — total_matches=6
- `github_code`: [sagemath/sage: src/sage/combinat/crystals/polyhedral_realization.py](https://github.com/sagemath/sage/blob/a80cb5260dcf375e17f1923aea15ced01714d024/src/sage/combinat/crystals/polyhedral_realization.py) — total_matches=1714
- `github_code`: [colodnerdata/PolyGraph: README.md](https://github.com/colodnerdata/PolyGraph/blob/7a8fe39d97315ce922f06b5f6b9bf4f91a8fc78c/README.md) — total_matches=1714
- `github_code`: [11011110/blog: _posts/2023-07-20-well-spaced-spring.md](https://github.com/11011110/blog/blob/e92cdf670efc02e4c959a1c620a97dad047d043c/_posts/2023-07-20-well-spaced-spring.md) — total_matches=1714
- `github_code`: [sagemathinc/smc-sage: src/sage/combinat/crystals/polyhedral_realization.py](https://github.com/sagemathinc/smc-sage/blob/f524d58c3db07856140f5557aa57cfa21a5895b3/src/sage/combinat/crystals/polyhedral_realization.py) — total_matches=1714
- `github_code`: [VladimirReshetnikov/ProveIt: docs/theorems/README.md](https://github.com/VladimirReshetnikov/ProveIt/blob/ba380725db03bb007e985658ffe781ecc9df7219/docs/theorems/README.md) — total_matches=1714
- `github_code`: [sagemath/documentation: html/en/reference/combinat/_sources/sage/combinat/crystals/polyhedral_realization.rst.txt](https://github.com/sagemath/documentation/blob/55e612505a8daaadfbe521ca771018058700de2f/html/en/reference/combinat/_sources/sage/combinat/crystals/polyhedral_realization.rst.txt) — total_matches=1714
- `github_code`: [ajb2969/MLInformationRetrieval: documents/15-765.txt](https://github.com/ajb2969/MLInformationRetrieval/blob/e7682cc2537f31fabfbc0175c61f9b5cdef1fc9a/documents/15-765.txt) — total_matches=1714
- `github_code`: [ysykimura/ModSeminar: 2018/2018-12-14.md](https://github.com/ysykimura/ModSeminar/blob/5e22992eaee471647757172ff675bc2aa5626ee3/2018/2018-12-14.md) — total_matches=1714
- `github_code`: [dwkrider/Math-Art: docs/generators/notable_polyhedron.md](https://github.com/dwkrider/Math-Art/blob/1322c243932e5b3715250083837cb5d2ac89d7da/docs/generators/notable_polyhedron.md) — total_matches=1714
- `github_code`: [swkim101/cspapers.org: index/0/3/7463819](https://github.com/swkim101/cspapers.org/blob/876af300dc0b91b7958b8d7edce9f9e7b0857c1b/index/0/3/7463819) — total_matches=37
- `github_code`: [simpcomp-team/simpcomp: lib/DMT.gd](https://github.com/simpcomp-team/simpcomp/blob/b02edc1f50f5a7bd5124a06c08a9e206f5eb014d/lib/DMT.gd) — total_matches=37
- `github_code`: [vintageplayer/SciBase-ACMTemp: Journals/JACM/Volumes/Volume 62 Issue 4, August 2015/Article No.: 26/abstract.txt](https://github.com/vintageplayer/SciBase-ACMTemp/blob/ffc9cb3f5cb7cbf0a9d9c91d485b1a63bc421db4/Journals/JACM/Volumes/Volume 62 Issue 4, August 2015/Article No.: 26/abstract.txt) — total_matches=37
- `github_code`: [fingolfin/gap-snapshots: pkg/simpcomp/doc/gapdoc/DMT.gd](https://github.com/fingolfin/gap-snapshots/blob/182d85f5dfac887516665ab356a6934f1c6f5b00/pkg/simpcomp/doc/gapdoc/DMT.gd) — total_matches=37
- `github_code`: [fingolfin/gap-snapshots: pkg/simpcomp/lib/DMT.gd](https://github.com/fingolfin/gap-snapshots/blob/182d85f5dfac887516665ab356a6934f1c6f5b00/pkg/simpcomp/lib/DMT.gd) — total_matches=37
- `github_code`: [AareyanManzoor/Characteristic-Classes: ch20/the combinatorial case.tex](https://github.com/AareyanManzoor/Characteristic-Classes/blob/a5480f0350a48b08c38718e29b539d5cb03c05c9/ch20/the combinatorial case.tex) — total_matches=37
- `github_code`: [fingolfin/gap-snapshots: pkg/simpcomp/doc/chap2.txt](https://github.com/fingolfin/gap-snapshots/blob/182d85f5dfac887516665ab356a6934f1c6f5b00/pkg/simpcomp/doc/chap2.txt) — total_matches=37
- `github_code`: [simpcomp-team/simpcomp: doc/theory.xml](https://github.com/simpcomp-team/simpcomp/blob/b02edc1f50f5a7bd5124a06c08a9e206f5eb014d/doc/theory.xml) — total_matches=37
- `github_code`: [robertconnelly/Connelly-web-site: scripts/scholar-google.list](https://github.com/robertconnelly/Connelly-web-site/blob/c158c9d204ba5c031171ef34fa2d7bfb460bff4b/scripts/scholar-google.list) — total_matches=37
- `github_code`: [danberlyne/graph-braid-presenter: README.md](https://github.com/danberlyne/graph-braid-presenter/blob/04170e5722e23e92853c99cd209c20135b771a2e/README.md) — total_matches=28
- `github_code`: [LyzanderAndrylie/tbi-tp2: trie_collections/1/0708.0397.txt](https://github.com/LyzanderAndrylie/tbi-tp2/blob/5490abddc6b47dbcdf97e807088e1ea65b1b7f5b/trie_collections/1/0708.0397.txt) — total_matches=28
- `github_code`: [LyzanderAndrylie/tbi-tp2: arxiv_collections/1/0708.0397.txt](https://github.com/LyzanderAndrylie/tbi-tp2/blob/5490abddc6b47dbcdf97e807088e1ea65b1b7f5b/arxiv_collections/1/0708.0397.txt) — total_matches=28
- `github_code`: [danberlyne/graph-braid-presenter: splitting_tools/README.md](https://github.com/danberlyne/graph-braid-presenter/blob/04170e5722e23e92853c99cd209c20135b771a2e/splitting_tools/README.md) — total_matches=28
- `github_code`: [wgabrielong/cohomology-tables: records/N_4_cb3d2878.homology.Q.json](https://github.com/wgabrielong/cohomology-tables/blob/4b3f8074ea03681627e048f43a5bcd3f6478ba51/records/N_4_cb3d2878.homology.Q.json) — total_matches=28
- `github_code`: [wgabrielong/cohomology-tables: records/N_4_cb3d2878.homology.Z.json](https://github.com/wgabrielong/cohomology-tables/blob/4b3f8074ea03681627e048f43a5bcd3f6478ba51/records/N_4_cb3d2878.homology.Z.json) — total_matches=28
- `github_code`: [wgabrielong/cohomology-tables: records/N_4_cb3d2878.homology.F3.json](https://github.com/wgabrielong/cohomology-tables/blob/4b3f8074ea03681627e048f43a5bcd3f6478ba51/records/N_4_cb3d2878.homology.F3.json) — total_matches=28
- `github_code`: [wgabrielong/cohomology-tables: records/N_4_cb3d2878.homology.F2.json](https://github.com/wgabrielong/cohomology-tables/blob/4b3f8074ea03681627e048f43a5bcd3f6478ba51/records/N_4_cb3d2878.homology.F2.json) — total_matches=28
- `github_code`: [wgabrielong/cohomology-tables: records/N_4_cb3d2878.homology.F7.json](https://github.com/wgabrielong/cohomology-tables/blob/4b3f8074ea03681627e048f43a5bcd3f6478ba51/records/N_4_cb3d2878.homology.F7.json) — total_matches=28
- `github_code`: [robertconnelly/Connelly-web-site: publications.html](https://github.com/robertconnelly/Connelly-web-site/blob/c158c9d204ba5c031171ef34fa2d7bfb460bff4b/publications.html) — total_matches=2
- `arxiv` (2016-06-15): [Non-existence of polyhedral immersions of triangulated surfaces in $\mathbb{R}^3$](http://arxiv.org/abs/1606.04848v1) — Undine Leopold
- `arxiv` (2026-11-11): [Ideal polyhedral surfaces with prescribed cusped hyperbolic metric and their degeneration](http://arxiv.org/abs/2611.15708v1) — Wai Yeung Lam, Carl O. R. Lutz
- `arxiv` (2026-07-03): [Euler Constraints and the Cubic Criticality of Complete Bipartite Preference Structures](http://arxiv.org/abs/2607.03167v1) — Yoshiteru Ishida
- `arxiv` (2026-05-09): [Young tableau descriptions for the polyhedral realizations of crystal bases in type $A_n$](http://arxiv.org/abs/2605.08602v1) — Shaolong Han
- `arxiv` (2025-04-16): [A new description of the bicrystal $B(\infty)$ and the extended crystal](http://arxiv.org/abs/2504.12106v2) — Taehyeok Heo
- `arxiv` (2025-03-09): [A conjecture on monomial realizations and polyhedral realizations for crystal bases](http://arxiv.org/abs/2503.06417v2) — Yuki Kanakubo
- `arxiv` (2024-03-02): [Polyhedral realizations for crystal bases and Young walls of classical affine types](http://arxiv.org/abs/2403.01190v1) — Yuki Kanakubo
- `arxiv` (2023-01-14): [Polyhedral realizations for crystal bases of integrable highest weight modules and combinatorial objects of type ${\rm A}^{(1)}_{n-1}$, ${\rm C}^{(1)}_{n-1}$, ${\rm A}^{(2)}_{2n-2}$, ${\rm D}^{(2)}_{n}$](http://arxiv.org/abs/2301.05800v2) — Yuki Kanakubo
- `arxiv` (2022-07-17): [An algorithm for Berenstein-Kazhdan decoration functions and trails for classical Lie algebras](http://arxiv.org/abs/2207.08065v1) — Yuki Kanakubo, Gleb Koshevoy, Toshiki Nakashima
- `arxiv` (2021-12-05): [Polyhedral realization of the crystal bases for extremal weight modules over quantized hyperbolic Kac-Moody algebras of rank 2](http://arxiv.org/abs/2112.02493v1) — Ryuta Hiasa
- `arxiv` (2021-10-27): [Polyhedral realizations for $B(\infty)$ and extended Young diagrams, Young walls of type ${\rm A}^{(1)}_{n-1}$, ${\rm C}^{(1)}_{n-1}$, ${\rm A}^{(2)}_{2n-2}$, ${\rm D}^{(2)}_{n}$](http://arxiv.org/abs/2110.14140v1) — Yuki Kanakubo
- `arxiv` (2016-03-15): [Polyhedral Embeddings and Immersions of Many Triangulated 2-Manifolds with Few Vertices](http://arxiv.org/abs/1603.04877v1) — Ulrich Brehm, Undine Leopold
- `arxiv` (2019-10-01): [About the Bloch-Connelly-Henderson Theorem on the simplexwise linear homeomorphisms of a convex 2-disk](http://arxiv.org/abs/1910.00240v1) — Jean Cerf
- `arxiv` (2009-11-26): [Stacked polytopes and tight triangulations of manifolds](http://arxiv.org/abs/0911.5037v3) — Felix Effenberger
- `arxiv` (2007-08-02): [A presentation for the mapping class group of the closed non-orientable surface of genus 4](http://arxiv.org/abs/0708.0397v1) — Błażej Szepietowski
- `arxiv` (2006-09-30): [Isomorphism-free lexicographic enumeration of triangulated surfaces and 3-manifolds](http://arxiv.org/abs/math/0610022v3) — Thom Sulanke, Frank H. Lutz
- `openalex` (1966-01-01): [Polyhedral immersions](https://doi.org/10.1017/s0305004100039529) — M. C. Irwin · Mathematical Proceedings of the Cambridge Philosophical Society
- `openalex` (1997-11-13): [Tightness for Smooth and Polyhedral Immersions of the Projective Plane with One Handle](https://doi.org/10.1017/9781009701815.004) — Davide P. Cervone · Cambridge University Press eBooks
- `openalex` (2001-05-01): [A tight polyhedral immersion of the twisted surface of Euler characteristic −3](https://doi.org/10.1016/s0040-9383(99)00075-0) — Davide P. Cervone · Topology
- `openalex` (2000-11-01): [A tight polyhedral immersion in three-space of the real projective plane with one handle](https://doi.org/10.2140/pjm.2000.196.113) — Davide P. Cervone · Pacific Journal of Mathematics
- `openalex` (2016-10-07): [Non-existence of polyhedral immersions of triangulated surfaces in $$\mathbb R^3$$ R 3](https://doi.org/10.1007/s13366-016-0319-1) — Undine Leopold · Beiträge zur Algebra und Geometrie / Contributions to Algebra and Geometry
- `openalex` (1992-01-01): [Tightness, torsion, and tubes](https://doi.org/10.1007/bf00136866) — Wolfgang K�hnel · Annals of Global Analysis and Geometry
- `openalex` (1997-01-01): [Tight and taut submanifolds : papers in memory of Nicolaas H. Kuiper](https://ci.nii.ac.jp/ncid/BA3421096X) — Thomas E. Cecil, Shiing-Shen Chern, Nicolaas H. Kuiper · Cambridge University Press eBooks
- `openalex` (2003-07-28): [Tight surfaces in three-dimensional compact Euclidean space forms](https://doi.org/10.1090/s0002-9947-03-03112-x) — Marc-Oliver Otto · Transactions of the American Mathematical Society
- `openalex` (2004-06-01): [Every tight immersion in three-space of the projective plane with one handle is asymmetric](https://doi.org/10.2140/pjm.2004.215.223) — Davide P. Cervone · Pacific Journal of Mathematics
- `openalex` (2017-10-30): [Twisted surfaces in the Pseudo-Galilean space](https://doi.org/10.20852/ntmsci.2017.216) — Ahmet Kazan, H. Bayram Karadağ · New Trends in Mathematical Science
- `openalex` (2006-01-01): [Nested Complexes and their Polyhedral Realizations](https://doi.org/10.4310/pamq.2006.v2.n3.a3) — Andrei V. Zelevinsky · Pure and Applied Mathematics Quarterly
- `openalex` (1997-10-01): [Polyhedral Realizations of Crystal Bases for Quantized Kac–Moody Algebras](https://doi.org/10.1006/aima.1997.1670) — Toshiki Nakashima, Andrei V. Zelevinsky · Advances in Mathematics
- `openalex` (1999-09-01): [Polyhedral Realizations of Crystal Bases for Integrable Highest Weight Modules](https://doi.org/10.1006/jabr.1999.7920) — Toshiki Nakashima · Journal of Algebra
- `openalex` (2021-04-11): [On Polyhedral Realization with Isosceles Triangles](https://doi.org/10.1007/s00373-021-02314-9) — David Eppstein · Graphs and Combinatorics
- `openalex` (1987-12-01): [Maximally symmetric polyhedral realizations of Dyck's regular map](https://doi.org/10.1112/s0025579300013474) — Ulrich Brehm · Mathematika
- `openalex` (1971-12-01): [Polyhedral realization in R3 of triangulations of the torus and 2-manifolds in cyclic 4-polytopes](https://doi.org/10.1016/0012-365x(71)90011-2) — Amos Altshuler · Discrete Mathematics
- `openalex` (2014-03-27): [Polyhedral Realization of a Thurston Compactification](https://doi.org/10.5802/afst.1398) — Matthieu Gendulphe, Yohei Komori · Annales de la faculté des sciences de Toulouse Mathématiques
- `openalex` (2005-11-01): [Polyhedral realizations of crystal bases for quantum algebras of finite types](https://doi.org/10.1063/1.2121308) — Ayumu Hoshino · Journal of Mathematical Physics
- `openalex` (1985-12-01): [A Polyhedral Realization of Felix Klein's Map {3, 7}8 on a Riemann Surface of Genus 3](https://doi.org/10.1112/jlms/s2-32.3.539) — Egon Schulte, J. M. Wills · Journal of the London Mathematical Society
- `openalex` (2020-06-19): [Adapted sequence for polyhedral realization of crystal bases](https://doi.org/10.1080/00927872.2020.1770274) — Yuki Kanakubo, Toshiki Nakashima · Communications in Algebra
- `openalex` (1969-02-01): [On Polyhedral Realizability of Certain Sequences](https://doi.org/10.4153/cmb-1969-004-1) — Ernest Jucovič · Canadian Mathematical Bulletin
- `openalex` (2026-07-03): [Euler Constraints and the Cubic Criticality of Complete Bipartite Preference Structures](https://doi.org/10.48550/arxiv.2607.03167) — Yoshiteru Ishida · arXiv
- `openalex` (2016-03-15): [Polyhedral Embeddings and Immersions of Many Triangulated 2-Manifolds with Few Vertices](https://doi.org/10.48550/arxiv.1603.04877) — Ulrich Brehm, Undine Leopold · arXiv
- `openalex` (1997-01-01): [70th birthday of Professor Ernest Jucovič](http://hdl.handle.net/10338.dmlcz/136705) — Marián Trenkler · Czech digital mathematics library
- `openalex` (1983-01-01): [On the face-vectors of trivalent convex polyhedra](http://hdl.handle.net/10338.dmlcz/136327) — Stanislav Jendrol′ · Czech digital mathematics library
- `openalex` (1986-01-01): [Životné jubileum profesora Ernesta Jucoviča](http://hdl.handle.net/10338.dmlcz/136428) — Mirko Horňák, Stanislav Jendrol′ · Czech digital mathematics library
- `openalex` (2024-10-05): [An E³ embedding of Coxeter’s regular map {8, 4 | 3} results in a regular Leonardo polyhedron](https://doi.org/10.26493/2590-9770.1561.1e8) — Jürgen Bokowski, Jörg M. Wills · The Art of Discrete and Applied Mathematics
- `openalex` (1970-01-01): [Polytopes, graphs, and complexes](https://doi.org/10.1090/s0002-9904-1970-12601-5) — Branko Grünbaum · Bulletin of the American Mathematical Society
- `openalex` (2005-02-01): [Synthesis of Optimal Strategies Using HyTech](https://doi.org/10.1016/j.entcs.2004.07.006) — Patricia Bouyer, Franck Cassez, Emmanuel Fleury · Electronic Notes in Theoretical Computer Science
- `openalex` (1984-12-01): [Normal Curvatures and Euler Classes for Polyhedral Surfaces in 4-Space](https://doi.org/10.1090/s0002-9939-1984-0760950-4) — Thomas Banchoff · Proceedings of the American Mathematical Society
- `openalex` (1986-11-01): [Simplexwise Linear Untangling](https://doi.org/10.1090/s0002-9947-1986-0857440-3) — David W. Henderson · Transactions of the American Mathematical Society
- `openalex` (1984-01-01): [The space of simplexwise linear homeomorphisms of a convex 2-disk](https://doi.org/10.1016/0040-9383(84)90037-5) — Ethan D. Bloch, Robert Connelly, David W. Henderson · Topology
- `openalex` (1985-02-01): [Strictly Convex Simplexwise Linear Embeddings of a 2-Disk](https://doi.org/10.1090/s0002-9947-1985-0776400-3) — Ethan D. Bloch · Transactions of the American Mathematical Society
- `openalex` (1985-02-01): [Simplexwise Linear Near-Embeddings of a 2-Disk Into R 2](https://doi.org/10.1090/s0002-9947-1985-0776399-x) — Ethan D. Bloch · Transactions of the American Mathematical Society
- `openalex` (1987-02-01): [Simplexwise linear near-embeddings of a 2-disk into R2. II](https://doi.org/10.1016/0166-8641(87)90078-2) — Ethan D. Bloch · Topology and its Applications
- `openalex` (1989-01-01): [Simplexwise linear and piecewise linear near self-homeomorphisms of surfaces](https://doi.org/10.4064/fm-132-2-151-162) — Ethan D. Bloch · Fundamenta Mathematicae
- `openalex` (2019-10-01): [About the Bloch-Connelly-Henderson Theorem on the simplexwise linear homeomorphisms of a convex 2-disk](https://doi.org/10.48550/arxiv.1910.00240) — Jean Cerf · arXiv
- `openalex` (1989-08-01): [Complexes whose boundaries cannot be pushed around](https://doi.org/10.1007/bf02187737) — Ethan D. Bloch · Discrete & Computational Geometry
- `openalex` (2022-01-10): [Strongly-Delaunay starshaped polygons](https://doi.org/10.1007/s13366-021-00610-2) — Ethan D. Bloch · Beiträge zur Algebra und Geometrie / Contributions to Algebra and Geometry
- `openalex` (2000-12-01): [A CENSUS OF TIGHT TRIANGULATIONS](https://doi.org/10.1023/a:1004807427002) — Wolfgang Kühnel, Frank H. Lutz · Periodica Mathematica Hungarica
- `openalex` (2009-04-22): [Compact non-orientable surfaces of genus 4 with extremal metric discs](https://doi.org/10.1090/s1088-4173-09-00194-5) — Gou Nakamura · Conformal Geometry and Dynamics of the American Mathematical Society
- `openalex` (2009-03-14): [A presentation for the mapping class group of the closed non-orientable surface of genus 4](https://doi.org/10.1016/j.jpaa.2009.02.009) — Błażej Szepietowski · Journal of Pure and Applied Algebra
- `openalex` (2016-06-03): [The topological complexity and the homotopy cofiber of the diagonal map for non-orientable surfaces](https://doi.org/10.1090/proc/13219) — Alexander Nikolaevich Dranishnikov · Proceedings of the American Mathematical Society
- `openalex` (2009-01-14): [Isomorphism-free lexicographic enumeration of triangulated surfaces and 3-manifolds](https://doi.org/10.1016/j.ejc.2008.12.016) — T. Sulanke, Frank H. Lutz · European Journal of Combinatorics
- `openalex` (2026-09-24): [Equivelar Maps on Non-Orientable Surfaces](https://doi.org/10.47191/ijmcr/v14i9.08) — Hardeep Singh, Nandini Nilakantan, Keerti Vardhan Madahar · INTERNATIONAL JOURNAL OF MATHEMATICS AND COMPUTER RESEARCH
- `openalex` (2019-01-09): [EVOLUTION OF OBJECTS OF PARAMETRISM](https://doi.org/10.29039/article_5c35ef4e8a6876.70629170) — Галина Кравченко, Elena V. Trufanova, Антон Болдырев · Construction and Architecture
- `openalex` (2021-09-29): [Homology of polyomino tilings on flat surfaces](https://doi.org/10.2298/aadm210307031l) — Edin Liđan, Djordje Borisav Baralic · Applicable Analysis and Discrete Mathematics
- `openalex` (2013-02-28): [Compact Klein surfaces of genus 5 with a unique extremal disc](https://doi.org/10.1090/s1088-4173-2013-00251-8) — Gou Nakamura · Conformal Geometry and Dynamics of the American Mathematical Society
- `openalex` (2017-07-19): [Generating the mapping class group of a nonorientable surface by crosscap transpositions](https://doi.org/10.1016/j.topol.2017.07.006) — Marta Leśniak, Błażej Szepietowski · Topology and its Applications
- `openalex` (2021-01-01): [A brute force computer aided proof of an existence result about extremal hyperbolic surfaces](https://doi.org/10.1090/conm/766/15379) — Ernesto Girondo, Cristian Reyes · Contemporary mathematics - American Mathematical Society
- `openalex` (1975-01-01): [An attack on rigidity. I, II](https://doi.org/10.1090/s0002-9904-1975-13739-6) — Robert Connelly · Bulletin of the American Mathematical Society
- `openalex` (1978-01-01): [The rigidity of suspensions](https://doi.org/10.4310/jdg/1214434607) — Robert Connelly · Journal of Differential Geometry
- `openalex` (2015-01-01): [An Attack on Flexibility and Stoker's Problem](https://doi.org/10.3929/ethz-a-010608234) — M. Hempel · arXiv
- `openalex` (2018-02-05): [Flexible polyhedra - Exploring finite mechanisms of triangulated polyhedra](https://doi.org/10.17863/cam.18803) — I Lijingjiao · Apollo (University of Cambridge)
- `openalex` (2022-01-01): [Polyhedral approximation by Lagrangian and isotropic tori](https://doi.org/10.4310/jsg.2022.v20.n6.a4) — Yann Rollin · Journal of Symplectic Geometry
- `openalex` (2011-01-01): [Алгебраические методы решения многогранников](https://doi.org/10.4213/rm9396) — I. Kh. Sabitov · Успехи математических наук
- `openalex` (2017-03-19): [On $H^2$-gradient Flows for the Willmore Energy](https://doi.org/10.48550/arxiv.1703.06469) — Henrik Schumacher · arXiv
- `hexagon` (2026-11-11): [Positive bases and polytopes for Laurent phenomenon algebras](https://hexagonmath.org/abs/2611.00284v1) — Qiyue Tang · math.CO
- `zenodo` (2026-12-04): [A pentagonal sphere with no dodecahedral set filling](https://doi.org/10.5281/zenodo.24810124) — He, Zixuan
- `zenodo` (2026-02-10): [Chiral Geometrogenesis: Deriving Gauge Structure, Quantum Mechanics, Mass, and Gravity from Geometric Foundations](https://doi.org/10.5281/zenodo.18602278) — Robert, Massman
- `zenodo` (2026-01-23): [Deltahedra Realization Dataset](https://doi.org/10.5281/zenodo.18344653) — Tsuruta, Naoya
- `zenodo` (2026-10-25): [Maximal Gaps between PL and Linear Embedding Dimensions](https://doi.org/10.5281/zenodo.23631404) — Ferudun, Alper
- `zenodo` (2026-12-04): [Exact variance, median and mode of the crosscap number of two-bridge knots](https://doi.org/10.5281/zenodo.24808703) — He, Zixuan
- `zenodo` (2026-10-21): [The Formula Returns 4, and at That One Point the Proof Does Not Reach ── Heawood's Formula Is a Theorem for g>=1 and Merely Returns the Right Value at g=0 ── The Simplest Surface Was Settled 78 Years Later, and by Computer ── [Paper 303]](https://doi.org/10.5281/zenodo.23531034) — Yuuki YAMAGISHI
- `zenodo` (2026-11-12): [Closed polyhedral surfaces with regular n-gon faces do not exist for n ≥ 6](https://doi.org/10.5281/zenodo.24159960) — Na, Sungsoo
