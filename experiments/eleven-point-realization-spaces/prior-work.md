## Prior-art check

- Checked at (UTC): `2026-12-04T13:47:53Z`
- Overall status: `hits_found` (zero hits does not prove novelty; also verify domain databases and re-check before publication)
- Terms: queries=['real realization space connected components rank 3 matroid', 'oriented matroid realization space eleven elements', 'rigid oriented matroid two realizations same chirotope', 'isotopy problem point configurations small number of points'], declarations=[], constants=[]
- Results kept per query and venue: `5` (a venue can hold more than it shows here)

| Venue | Status | Queries | Hits | Notes |
| :--- | :--- | ---: | ---: | :--- |
| `upstream_prs_issues` | `ok` | 4 | 1 |  |
| `github_issues` | `ok` | 4 | 5 |  |
| `github_repositories` | `ok` | 4 | 0 |  |
| `github_code` | `ok` | 4 | 0 |  |
| `palomar` | `ok` | 4 | 0 |  |
| `lefttosolve` | `ok` | 1 | 0 |  |
| `arxiv` | `ok` | 4 | 0 |  |
| `openalex` | `ok` | 4 | 0 |  |
| `hexagon` | `ok` | 4 | 0 |  |
| `zenodo` | `ok` | 4 | 0 |  |

### Matched external items

- `upstream_prs_issues` (2025-05-13): [google-deepmind/formal-conjectures#3 [issue/open] Sorting of files in docgen4](https://github.com/google-deepmind/formal-conjectures/issues/3) — comments=0
- `github_issues` (2014-10-06): [voxelgon/voxelgon.github.io#3 [issue/closed] Add info to footer](https://github.com/Voxelgon/Voxelgon.github.io/issues/3) — comments=0
- `github_issues` (2014-10-10): [drupal-fancy/fancy_features#3 [issue/open] <small> tag should be allowed in headline text format](https://github.com/drupal-fancy/fancy_features/issues/3) — comments=0
- `github_issues` (2014-10-15): [tuwiendsg/comot#3 [issue/closed] Using log library](https://github.com/tuwiendsg/COMOT/issues/3) — comments=1
- `github_issues` (2014-10-15): [autopkg/jaharmi-recipes#3 [issue/closed] Error with Java7JDK munki recipe](https://github.com/autopkg/jaharmi-recipes/issues/3) — comments=4
- `github_issues` (2014-10-07): [msemenistyi/connect-image-optimus#3 [issue/closed] Please update browser versions by Mobile/desktop](https://github.com/msemenistyi/connect-image-optimus/issues/3) — comments=3

## Reading of the hits

- No hit concerns realization spaces of oriented matroids. The matched items are unrelated issues and code.
- The question comes from `experiments/smallest-disconnected-realization-space`: rank-3 oriented matroids on 12
  elements have disconnected realization spaces. Tsukamoto, *New examples of oriented matroids with disconnected
  realization spaces* (Discrete Comput. Geom. 2013, arXiv:1201.2560), gave the 13-element examples and writes
  that every oriented matroid on fewer than 9 elements has a contractible realization space;
  Ziegler, Anderson and Knauer, *Oriented Matroids Today* (Electron. J. Combin. DS4, 2024, section 3.1), name 13
  as the smallest size known before the 12-element examples.
- Corey and Luber, *Singular matroid realization spaces* (arXiv:2307.11915), list every simple rank-3 matroid on
  9, 10 and 11 elements with the 3-lines property, sort the realizable ones over C by the shape of the ideal of
  their realization space, and prove that the complex realization spaces of matroids on at most 11 elements are
  smooth. Their data (github.com/dcorey2814/matroidRealizationSpaces at commit 9b1a60a, MIT licence) is the
  list of cores on 10 and 11 elements used here. They study complex realization spaces and do not decide connectedness of real realization spaces of
  oriented matroids.
- Liwski and Mohammadi (SIAM J. Discrete Math. 2026, DOI 10.1137/25m1811938) show that the complex realization
  spaces of inductively connected matroids are smooth, irreducible and Zariski open. They do not consider real chirotopes.
- Kuhrs and Lisitsyn, *Positive Geometry of Oriented Matroid Strata* (arXiv:2611.32956), study uniform rank-3
  oriented matroids on at most 9 elements through positive geometry. Their objects are uniform; this work
  treats non-uniform matroids on 9 to 11 elements and constructible classes, so the two do not overlap.
- No source found by the searches above or in these papers decides, for a class of rank-3 oriented matroids on
  10 or 11 elements, whether every realization space is connected.
