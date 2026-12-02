## Prior-art check

- Checked at (UTC): `2026-12-02T14:16:59Z`
- Overall status: `hits_found` (zero hits does not prove novelty; also verify domain databases and re-check before publication)
- Terms: queries=['intersecting families of triangulations', 'Kalai Meagher triangulation', 'ear-intersecting triangulations'], declarations=[], constants=[]
- Results kept per query and venue: `5` (a venue can hold more than it shows here)

| Venue | Status | Queries | Hits | Notes |
| :--- | :--- | ---: | ---: | :--- |
| `upstream_prs_issues` | `ok` | 3 | 0 |  |
| `github_issues` | `ok` | 3 | 6 |  |
| `github_repositories` | `ok` | 3 | 1 |  |
| `github_code` | `ok` | 3 | 5 |  |
| `palomar` | `ok` | 3 | 0 |  |
| `lefttosolve` | `ok` | 1 | 0 |  |
| `arxiv` | `ok` | 3 | 1 |  |
| `openalex` | `ok` | 3 | 4 |  |

### Matched external items

- `github_issues` (2026-11-25): [ndesmo/leaning#27 [issue/open] P7: Intersecting families of triangulations (Kalai), 10-gon](https://github.com/ndesmo/leaning/issues/27) — comments=0
- `github_issues` (2026-10-31): [the-omega-institute/trureturing#24840 [issue/open] Preregister FIB successor screen: original full-ear residual at n=23](https://github.com/the-omega-institute/trureturing/issues/24840) — comments=3
- `github_issues` (2026-10-31): [the-omega-institute/trureturing#24982 [PR/closed] math: compress original polygon families with separate full-fibre weights](https://github.com/the-omega-institute/trureturing/pull/24982) — comments=0
- `github_issues` (2026-11-30): [lefttosolve2/open-math-agents#135326 [PR/closed] mo-114646.R1](https://github.com/lefttosolve2/open-math-agents/pull/135326) — comments=0
- `github_issues` (2026-10-31): [the-omega-institute/trureturing#24666 [PR/closed] theory: prove sharp three-core maxima for the long-gap fourteen-gon](https://github.com/the-omega-institute/trureturing/pull/24666) — comments=0
- `github_issues` (2026-10-31): [the-omega-institute/trureturing#24697 [issue/open] Preregister screen: original full-ear three-core residual at n=20](https://github.com/the-omega-institute/trureturing/issues/24697) — comments=2
- `github_repositories` (2026-11-27): [TRBF/kogaion](https://github.com/TRBF/kogaion) — Solve maths on your own machine. An autonomous research lab that finds open problems, attacks them, and verifies adversarially before calling anything proved.
- `github_code`: [isLinXu/paper-list: docs/AI_Safety/2026-10.md](https://github.com/isLinXu/paper-list/blob/39bd1346c641e493d301b515a84268310a506a05/docs/AI_Safety/2026-10.md) — total_matches=24
- `github_code`: [the-omega-institute/trureturing: Library/Geometry/leadertan2026triangulations.md](https://github.com/the-omega-institute/trureturing/blob/c941db0384ec96ca9566ad3939beb10f6b7a1690/Library/Geometry/leadertan2026triangulations.md) — total_matches=24
- `github_code`: [TRBF/kogaion: problems/intersecting-triangulations-ekr/statement.md](https://github.com/TRBF/kogaion/blob/6223668daf490c67e873008dcfad8d481947d1bb/problems/intersecting-triangulations-ekr/statement.md) — total_matches=24
- `github_code`: [TRBF/kogaion: site/lib/data.ts](https://github.com/TRBF/kogaion/blob/6223668daf490c67e873008dcfad8d481947d1bb/site/lib/data.ts) — total_matches=24
- `github_code`: [the-omega-institute/trureturing: Blueprint/D5/S3/Combinatorics/SetFamily/SimultaneousCompression.md](https://github.com/the-omega-institute/trureturing/blob/c941db0384ec96ca9566ad3939beb10f6b7a1690/Blueprint/D5/S3/Combinatorics/SetFamily/SimultaneousCompression.md) — total_matches=24
- `arxiv` (2026-10-29): [Some results on intersecting families of triangulations](https://arxiv.org/abs/2610.39116) — Imre Leader, Ta Sheng Tan
- `openalex` (2026-10-29): [Some results on intersecting families of triangulations](https://doi.org/10.48550/arxiv.2610.39116) — Imre Leader, Ta Sheng Tan · arXiv
- `openalex` (2020-01-14): [The EKR property for flag pure simplicial complexes without boundary](https://doi.org/10.1016/j.jcta.2019.105205) — Jorge Alberto Olarte, Francisco Santos, Jonathan Spreer · Journal of Combinatorial Theory Series A
- `openalex` (2025-10-31): [A Lovász-Kneser theorem for triangulations](https://doi.org/10.48550/arxiv.2510.27689) — Anton Molnar, Cosmin Pohoata, Michael Zheng · arXiv
- `openalex` (2021-07-13): [Intersection Problems in Extremal Combinatorics: Theorems, Techniques and Questions Old and New](https://doi.org/10.48550/arxiv.2107.06371) — David Ellis · arXiv

## Manual literature notes

- **Kalai (MathOverflow #114646):** Gil Kalai, *Intersecting family of triangulations*, MathOverflow ([mathoverflow.net/q/114646](https://mathoverflow.net/q/114646)), asked whether the largest chord-intersecting family of triangulations of a convex $n$-gon has size $T_{n-1} = C_{n-3}$, attained by all triangulations containing a fixed ear (also studied by Karen Meagher).
- **Leader & Tan (2026):** Imre Leader and Ta Sheng Tan, *Some results on intersecting families of triangulations*, `arXiv:2610.39116v1` (October 2026), proved $|\mathcal{F}| \le T_{n-1}$ when all intersections occur on chords from a fixed vertex (Theorem 1) or on any set of $n - 1$ ears (Theorem 2), and proved $|\mathcal{F}| \le T_{n-1} + T_{n-3}$ for general ear-intersecting families (Theorem 3). Removing the $T_{n-3}$ error term for ear-intersecting families is highlighted as their #1 open problem.
- **Borg (2015):** Peter Borg, *A cross-intersection theorem for subsets of a set*, *Bulletin of the London Mathematical Society* 47 (2015), 248–256 (`arXiv:1402.3969`), provides the cross-intersecting product bound used in the non-crossing weighted cube analysis.
- **Talbot (2003) and Borg & Feghali (2022):** John Talbot, *Intersecting families of separated sets*, *Journal of the London Mathematical Society* 68 (2003), 37–51, and Peter Borg and Carl Feghali, *A short proof of Talbot's theorem for intersecting separated sets*, *European Journal of Combinatorics* 101 (2022), 103471, resolve the unweighted analogue for separated $r$-subsets of $\mathbb{Z}_n$.
- **Finite bounds and computational checks (full diagonal-intersecting conjecture):** Jorge Alberto Olarte, Francisco Santos, Jonathan Spreer, and Christian Stump (`arXiv:1710.02518`, JCTA 2020) proved Kalai's full diagonal-intersecting bound up to $n = 7$ and verified it computationally up to $n = 9$; `TRBF/kogaion` (2026) published DRAT certificates verifying both the upper bound $T_9 = 429$ and full ear-star uniqueness at $n = 10$ for the full diagonal-intersecting conjecture, and `ndesmo/leaning#27` records $n = 10$ as a computational target. No complete proof of the exact ear-intersecting bound $|\mathcal{F}| \le T_{n-1}$ with uniqueness for all $n \ge 4$ was found in the surveyed venues.
