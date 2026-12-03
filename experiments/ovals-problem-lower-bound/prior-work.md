# Prior work for the ovals problem lower bound

## What the sources say

Sources read for this folder, with the form in which each was read.

- D. Suragan, "An Improved Bound for the Ovals Problem", arXiv:2609.10775v1, submitted 9 September 2026.
  Read: the TeX source of v1. The arXiv listing shows v1 only, with the comment that a version was
  submitted to a journal on 6 August 2026. Proposition 3.1 is the inequality (1) of `README.md`.
  Lemma 2.2 is the closure identity `∫₀^π ℓ(β − t) sin t dt = 2π`. Lemma 3.2 bounds `J(β)` by Hölder's
  inequality and gives `λ_γ ≥ (√π/2)(Γ(7/6)/Γ(5/3))³ = 0.9618316523…`. Remark 3.5 names the two-arc
  Poincaré inequalities and the Hölder estimate as the two lossy steps and does not compute what the
  method gives without the Hölder step. Proposition 4.1 states the reduction to planar, real-analytic,
  strictly convex curves with positive curvature, from Theorems 1.1, 3.1, 3.3 and 3.4 of Denzler's paper.
  The proofs of Theorem 1.1 and Corollary 1.2 use the constant only through Lemma 3.2 and through
  `1 > c`. The two-state kinetic Lieb–Thirring inequality and the two-eigenvalue bound of the same paper
  use it only through Theorem 1.1.
- M. J. Colbrook, "A certified lower bound for the ovals problem", note dated 3 November 2026, file
  `research/solutions/1034-ovals-certified-lower-bound/aim1034.tex` in the public repository
  `MColbrook/AIM`, read at commit `b2ec0fac559f532fc0ed04fce81deea0ce07c68b`. It adds a total-variation
  constraint on the profile to Suragan's argument, symmetrizes the profile, and gives a dual certificate
  with a comparison function equal to `a` on `[0, t_a]`, `c sin^{1/3} t` on `[t_a, t_b]` and `2a` on
  `[t_b, π/2]`, with `a = 5467/10000` and `c = 54893/50000`. Its certified constant is
  `C₀ ∈ (0.962217776056501568384828, 0.962217776056501568384870)`. Its last section says that numerical
  optimization of the constrained scalar problem "suggests a best constant around 0.9622183981" and that
  this "is not asserted as a certified optimum". The note states that it makes no claim of priority or
  independent peer review.
- The arXiv listings of H. Linde, "A lower bound for the ground state energy of a Schroedinger operator
  on a loop", arXiv:math-ph/0508023 (bound `0.6085`), and "An improved bound for the ground state of a
  Schrödinger operator on a loop", arXiv:2504.20229v2 (bound `0.81`). Abstracts only.
- The arXiv listing of Y. Chitour, J. Denzler, F. Jean, E. Trélat, "Solution of the Ovals problem",
  arXiv:2503.02431v2. Its comment says that the proposed solution contains a mistake and that the
  conjecture remains open.

Cited from Suragan's bibliography and not read: R. D. Benguria and M. Loss, Contemp. Math. 362 (2004),
53–61 (arXiv:math-ph/0402048); A. Burchard and L. E. Thomas, J. Geom. Anal. 15 (2005), 543–563
(arXiv:math/0505123); J. Denzler, Trans. Amer. Math. Soc. 367 (2015), 3829–3845 (arXiv:1301.6322);
J. Bernstein and T. Mettler, Comm. Math. Phys. 336 (2015), 933–952; B. Georgiev, J. Gómez-Serrano,
T. Tao, A. Z. Wagner, arXiv:2511.02864v3.

## Consequence for this folder

Theorem 1 of `README.md` reproduces Colbrook's bound by an equivalent certificate and exceeds its constant
by about `4.2·10⁻⁷`. It is not claimed as a new bound. The certified upper bound of Proposition 2, the
half-angle weight, and the measurements were not found in these sources.

## Prior-art check

- Checked at (UTC): `2026-12-03T12:34:48Z`
- Overall status: `hits_found` (zero hits does not prove novelty; also verify domain databases and re-check before publication)
- Terms: queries=['ovals problem Benguria Loss lower bound', 'Schrödinger operator curvature closed curve lowest eigenvalue lower bound', 'isoperimetric inequality Schrödinger operator depending on the curvature of a loop', 'improved bound ovals problem Hölder estimate antipodal arcs', 'two-state kinetic Lieb-Thirring inequality orthonormal functions one dimension'], declarations=[], constants=['0.9618316523', '0.962218']
- Results kept per query and venue: `5` (a venue can hold more than it shows here)

| Venue | Status | Queries | Hits | Notes |
| :--- | :--- | ---: | ---: | :--- |
| `upstream_prs_issues` | `ok` | 7 | 0 |  |
| `github_issues` | `ok` | 7 | 1 |  |
| `github_repositories` | `ok` | 7 | 0 |  |
| `github_code` | `ok` | 7 | 9 |  |
| `palomar` | `ok` | 7 | 0 |  |
| `lefttosolve` | `ok` | 1 | 0 |  |
| `arxiv` | `ok` | 7 | 0 |  |
| `openalex` | `ok` | 7 | 6 |  |

### Matched external items

- `github_issues` (2023-04-28): [huggingface/datasets#5804 [PR/closed] Set dev version](https://github.com/huggingface/datasets/pull/5804) — comments=3
- `github_code`: [MColbrook/AIM: research/solutions/1034-ovals-certified-lower-bound/aim1034.tex](https://github.com/MColbrook/AIM/blob/b2ec0fac559f532fc0ed04fce81deea0ce07c68b/research/solutions/1034-ovals-certified-lower-bound/aim1034.tex) — total_matches=4
- `github_code`: [MColbrook/AIM: research/solution-status-audit-2026-11-03/lane-d/1034.json](https://github.com/MColbrook/AIM/blob/b2ec0fac559f532fc0ed04fce81deea0ce07c68b/research/solution-status-audit-2026-11-03/lane-d/1034.json) — total_matches=4
- `github_code`: [MColbrook/AIM: research/solution-status-audit-2026-11-03/lane-d/batch-1032-1035.json](https://github.com/MColbrook/AIM/blob/b2ec0fac559f532fc0ed04fce81deea0ce07c68b/research/solution-status-audit-2026-11-03/lane-d/batch-1032-1035.json) — total_matches=4
- `github_code`: [len067/VAST: db/epoch_77/cat_match_RACS-low2_78923-VAST_0151-06.csv](https://github.com/len067/VAST/blob/b08576c274957a3b4415bd6200a629e6084c5a10/db/epoch_77/cat_match_RACS-low2_78923-VAST_0151-06.csv) — total_matches=4
- `github_code`: [zhangty019/S3_DeformFDM: DataSet/TOOL_PATH/34.txt](https://github.com/zhangty019/S3_DeformFDM/blob/a77ef04115b1383a58f228a7f67ce4434c9d09f3/DataSet/TOOL_PATH/34.txt) — total_matches=2792
- `github_code`: [zhangty019/S3_DeformFDM: DataSet/TOOL_PATH/58.txt](https://github.com/zhangty019/S3_DeformFDM/blob/a77ef04115b1383a58f228a7f67ce4434c9d09f3/DataSet/TOOL_PATH/58.txt) — total_matches=2792
- `github_code`: [zhangty019/S3_DeformFDM: DataSet/TOOL_PATH/133.txt](https://github.com/zhangty019/S3_DeformFDM/blob/a77ef04115b1383a58f228a7f67ce4434c9d09f3/DataSet/TOOL_PATH/133.txt) — total_matches=2792
- `github_code`: [enjalot/EnjaParticles: data/arm1_normal.txt](https://github.com/enjalot/EnjaParticles/blob/99e56a01ef036ffb579f977961da0cf18c6bd74e/data/arm1_normal.txt) — total_matches=2792
- `github_code`: [zhangty019/Support_Generation_for_Curved_RoboFDM: DataSet/TOOL_PATH/2754.txt](https://github.com/zhangty019/Support_Generation_for_Curved_RoboFDM/blob/fbb2699ef4cc06f27301e83bfddc9792cacb534a/DataSet/TOOL_PATH/2754.txt) — total_matches=2792
- `openalex` (2026-09-09): [An Improved Bound for the Ovals Problem](https://doi.org/10.48550/arxiv.2609.10775) — Durvudkhan Suragan · arXiv
- `openalex` (2005-05-01): [ANALYSIS OF QUANTITATIVE DATA OBTAINED FROM TOXICITY STUDIES SHOWING NON-NORMAL DISTRIBUTION](https://doi.org/10.2131/jts.30.127) — Katsumi Kobayashi · The Journal of Toxicological Sciences
- `openalex` (2007-01-01): [An Estimate of Iran's Underground Economy: A Monetary Approach.](https://mpra.ub.uni-muenchen.de/26619/1/MPRA_paper_26619.pdf) — Hamid Zangeneh · Munich Personal RePEc Archive (Ludwig Maximilian University of Munich)
- `openalex` (2026-01-01): [On sums of two primes and several powers of different bases](https://doi.org/10.3934/fcnt.2026013) — Yafang Kong · Frontiers in Combinatorics and Number Theory
- `openalex` (2018-03-07): [FORMULATION AND OPTIMIZATION OF ITRACONAZOLE PRONIOSOMES USING BOX BEHNKEN DESIGN](https://doi.org/10.22159/ijap.2018v10i2.23382) — Ahmed Mohamed Samy, Afaf A. Ramadan, Amal Saber Mohammed Abu El-Enin · International Journal of Applied Pharmaceutics
- `openalex` (2020-11-01): [Screening and verifying key genes with poor prognosis in colon cancer through bioinformatics analysis](https://doi.org/10.21037/tcr-20-2309) — Buyuan Dong, Mengyu Chai, Hao Chen · Translational Cancer Research

Reading of the matched items: the `MColbrook/AIM` files are the note described above and its status
records. `10.48550/arxiv.2609.10775` is Suragan's paper. The other matched items come from the numeric
strings `0.9618316523` and `0.962218` or from common words and are unrelated to the problem.
