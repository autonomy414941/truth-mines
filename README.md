# Truth Mines

Truth Mines is the canonical living repository for machine-checked Lean 4 proofs, independently verified computational certificates, and a frontier map of open problems across mathematics.

## Selected results

| Area | Result | Verification | Entry |
| --- | --- | --- | --- |
| Additive combinatorics | Uniform 12-colour bound $\operatorname{minColours}(a) \le 12$ for all non-regular 3-variable Rado equations (halving Fox–Kleitman 2006's 24; Ben Green Problem #21), plus 11-colour height $10^{126}$ / fourth-power-free / $abc$ quality $> \frac{17}{5}$ reductions and Lean-kernel 4-regularity of $x + 14y = 2z$ | Lean 4, [`PALOMAR-2026-12-07-000044`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-07-000044&version=1) | [TruthMines/RadoBoundedness](TruthMines/RadoBoundedness/README.md) |
| Automata theory | Unconditional all-$n$ cubic reset-threshold bound $\operatorname{rt}(A) \le \frac{41}{250}n^3 + 42n^2$ ($n \ge 1$, strictly improving Borisov's $\frac{24646}{149769}n^3 + 50n^2$ for every $n \ge 1$), asymptotic sub-$\frac{7}{48}$ bound $\operatorname{rt}(A) \le (\frac{7}{48} - 10^{-13})n^3$, and source-defect / fiber-multiplicity all-rank corank-gap theorems with infinite separation family | Lean 4 | [TruthMines/CernyCubicResetBound](TruthMines/CernyCubicResetBound/README.md) |
| Complex analysis | Bergman kernel zeros on convex and strongly convex real-analytic domains in $\mathbb{C}^2$ (Boas 2000 Problem 5) | Lean 4, [`PALOMAR-2026-12-05-000038`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-05-000038&version=1), [`hexagon:2612.00612v1`](https://hexagonmath.org/2612.00612v1) | [TruthMines/LuQiKengBergmanZeros](TruthMines/LuQiKengBergmanZeros/README.md) |
| Complex analysis | Eighth-coefficient bound $|a_8| < \frac{19}{25}$ globally ($< \frac{2}{e}$ outside $|f(0)| \in (e^{-27/8}, e^{-181/200})$) and uniform all-$n$ bound $|a_n| < \frac{85084}{100000}$ for Krzyż's conjecture | Lean 4, [`PALOMAR-2026-12-03-000074`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-03-000074&version=1) (v1: $<\frac{86587}{100000}$), [`hexagon:2612.00913v1`](https://hexagonmath.org/2612.00913v1) | [TruthMines/KrzyzUniformBound](TruthMines/KrzyzUniformBound/README.md) |
| Discrete geometry | 8-dimensional Borsuk partition into at most 86 parts with squared diameter $\le \frac{599{,}677}{600{,}000}D^2$ (improving Tolmachev's $b(8) \le 89$) | Lean 4, [`hexagon:2612.00805v1`](https://hexagonmath.org/2612.00805v1) | [TruthMines/BorsukEightDimensionalCover](TruthMines/BorsukEightDimensionalCover/README.md) |
| Discrete geometry | 4-dimensional polytope realizability of Firsching's 12-vertex neighborly 3-sphere $F_{374225}$ (Firsching 2017, Question 4) | Lean 4, [`PALOMAR-2026-12-05-000095`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-05-000095&version=1) | [TruthMines/FirschingPolytopality](TruthMines/FirschingPolytopality/README.md) |
| Discrete geometry | Higher-dimensional Erdős–Szekeres and convex-hole lower bounds $g^{(5)}(9), h^{(5)}(9), g^{(4)}(8), h^{(4)}(8) \ge 13$ | Lean 4, [`PALOMAR-2026-12-05-000096`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-05-000096&version=1) | [TruthMines/HigherDimErdosSzekeres](TruthMines/HigherDimErdosSzekeres/README.md) |
| Discrete geometry | Kuperberg's quadrilateral conjecture bound $\mathrm{Area}(Q) \le \frac{141}{100}\,\mathrm{Area}(K)$ for every planar convex body | Lean 4, [`PALOMAR-2026-12-05-000045`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-05-000045&version=1) | [TruthMines/KuperbergQuadrilateral](TruthMines/KuperbergQuadrilateral/README.md) |
| Discrete geometry | Radó's unit-ball covering non-sharpness of Blichfeldt's lattice bound for all $d \ge 2$, with records in $d = 2, 3, 4, 8$ | Lean 4, [`PALOMAR-2026-12-05-000039`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-05-000039&version=1) | [TruthMines/RadoLatticeCovering](TruthMines/RadoLatticeCovering/README.md) |
| Discrete geometry | Planar opaque set lower bounds for the unit square ($2.001472$ unrestricted, $2.00331$ interior), unit disk ($\pi + \frac{894}{10^7}$), and equilateral triangle ($1.500166$) | Lean 4, [`PALOMAR-2026-12-05-000065`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-05-000065&version=1) | [TruthMines/OpaqueSets](TruthMines/OpaqueSets/README.md) |
| Discrete geometry | Sharp orthoplex-range spherical soft-packing energy limit $\lim_{t \to +\infty} \inf_{C \in (S^{n-1})^{n+k}} \sum_{i \neq h} e^{t\langle c_i, c_h\rangle} = 4k(k-1)$ for all $2 \le k \le n$ (Zlatanov Conjecture 1) | Lean 4, [`PALOMAR-2026-12-08-000077`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-08-000077&version=1) | [TruthMines/SphericalSoftPacking](TruthMines/SphericalSoftPacking/README.md) |
| Discrete geometry | Universal tolerant Tverberg lower bound $N(d, k, t) \ge k(t + d + 1) - (d - 2)$ for all $d \ge 2, k \ge 3, t \ge 1$ (including $N(2,3,1) \ge 12$, $N(3,3,1) \ge 14$, $N(2,4,1) \ge 16$, $N(2,3,2) \ge 15$) | Lean 4, [`PALOMAR-2026-12-08-000053`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-08-000053&version=1) | [TruthMines/TolerantTverberg](TruthMines/TolerantTverberg/README.md) |
| Extremal combinatorics | Exact ear-intersecting Kalai–Meagher conjecture for convex $n$-gon triangulations ($|\mathcal{F}| \le C_{n-3}$ with ear-star uniqueness, all $n \ge 4$) | Lean 4, [`PALOMAR-2026-12-06-000008`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-06-000008&version=1) | [TruthMines/EarIntersectingTriangulations](TruthMines/EarIntersectingTriangulations/README.md) |
| Extremal combinatorics | Hypercube $C_6$ edge Turán density $\pi_e(C_6) \le \frac{36{,}037{,}459}{100{,}663{,}296} < \frac{179}{500}$ | Lean 4, [`PALOMAR-2026-12-03-000065`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-03-000065&version=1), [`hexagon:2612.00648v1`](https://hexagonmath.org/2612.00648v1) | [TruthMines/HypercubeC6Turan](TruthMines/HypercubeC6Turan/README.md) |
| Functional analysis | Exact characterization of PSD Global Alignment Kernels ($K$ PSD iff $h = k/(1+k)$ PSD, converse to Cuturi–Vert–Birkenes–Matsui 2007) and explicit four-word Gaussian counterexample for every bandwidth $\gamma > 0$ (Blondel–Mensch–Vert 2021) | Lean 4, [`PALOMAR-2026-12-07-000043`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-07-000043&version=1) | [TruthMines/GlobalAlignmentKernel](TruthMines/GlobalAlignmentKernel/README.md) |
| Graph theory | Bondy's 1980 longest-cycle conjecture (minimum-degree version, $k = 4$, all finite graph orders $n$) | Lean 4, [`PALOMAR-2026-12-05-000066`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-05-000066&version=1) | [TruthMines/BondyLongestCycle](TruthMines/BondyLongestCycle/README.md) |
| Graph theory | Disproof of Schauz's On-line List Edge Coloring Conjecture via an 8-vertex cubic graph $G_8$ with $\chi'(G_8) = \chi'_\ell(G_8) = 3 < 4 = \chi'_P(G_8)$ | Lean 4, [`PALOMAR-2026-12-06-000053`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-06-000053&version=1) | [experiments/online-list-edge-colouring-counterexample](experiments/online-list-edge-colouring-counterexample/README.md) |
| Graph theory | Gallai's path decomposition conjecture (Erdős Problem #583) sub-$\frac{2}{3}n$ linear bounds for $d$-regular graphs ($d \ge 4$) and bounded-ratio connected graphs | Lean 4, [`PALOMAR-2026-12-05-000070`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-05-000070&version=1) | [TruthMines/GallaiPathDecomposition](TruthMines/GallaiPathDecomposition/README.md) |
| Graph theory | Universal minimum-degree bound $\delta(G) < \frac{33}{100}|V(G)| + 6$ and regular-graph exclusions for minimally unit-tough graphs (Kriesell's conjecture) | Lean 4, [`PALOMAR-2026-12-06-000009`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-06-000009&version=1) | [TruthMines/KriesellMinimallyTough](TruthMines/KriesellMinimallyTough/README.md) |
| Graph theory | Complete classification of well-covered Cartesian squares $G \mathbin{\square} G$ (every connected component of $G$ is complete; Ma–Vu–Zhang Question 1.2) | Lean 4, [`PALOMAR-2026-12-06-000054`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-06-000054&version=1) | [TruthMines/WellCoveredCartesianSquares](TruthMines/WellCoveredCartesianSquares/README.md) |
| Graph theory | Complete characterization of well-covered prisms $G \mathbin{\square} K_2$ of finite triangle-free graphs (proving Hartnell–Rall–Wash Conjecture 4.1 without $C_4$) | Lean 4, [`PALOMAR-2026-12-06-000083`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-06-000083&version=1) | [experiments/well-covered-prisms](experiments/well-covered-prisms/README.md) |
| Matrix analysis | Exact dimension cutoff ($n \le 5$) for least numerical range rearrangements of weighted cyclic shifts, with open sets of counterexamples and distinct positive rational counterexamples for every $n \ge 6$ | Lean 4, [`PALOMAR-2026-12-07-000034`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-07-000034&version=1) | [TruthMines/CyclicShiftRearrangement](TruthMines/CyclicShiftRearrangement/README.md) |
| Matrix analysis | Direct-sum disproof (minimal order $3$, all $n \ge 3$), sharp $\Omega_3$ transposition-edge classification ($x \in \{0, 1\} \cup [\frac{1}{16}, \frac{15}{16}]$), and permutation isolation for permanental star matrices | Lean 4, [`PALOMAR-2026-12-08-000032`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-08-000032&version=1) | [TruthMines/PermanentalStars](TruthMines/PermanentalStars/README.md) |
| Number theory | Subexponential $abc$ inequality over every fixed number field $K$, with $h_K(x)\le C_{K,\varepsilon}\exp(\varepsilon r_K(x))$ for each $\varepsilon>0$ and normalized logarithmic radical $r_K(x)$ | Lean 4 | [TruthMines/NumberFieldSubexponentialAbc](TruthMines/NumberFieldSubexponentialAbc/README.md) |
| Operations research | Alpern's symmetric rendezvous value on the line, $4.199 \le R^s \le 4.25452$, cutting 47.3% of the 2008 benchmark interval | Lean 4, [`PALOMAR-2026-12-05-000052`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-05-000052&version=1) | [TruthMines/AlpernRendezvous](TruthMines/AlpernRendezvous/README.md) |
| Polyhedral combinatorics | Fixed-objective shortest shadow paths and simultaneous endpoint catalogs on every realized combinatorial $d$-cube (Black Open Problem 3.5) | Lean 4, [`PALOMAR-2026-12-06-000010`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-06-000010&version=1) | [experiments/shortest-shadow-paths-on-cubes](experiments/shortest-shadow-paths-on-cubes/README.md) |
| Oriented matroids | 12-element rank-3 oriented matroid with a disconnected realization space (improving Tsukamoto's 2013 record of 13) | Lean 4, [`PALOMAR-2026-12-05-000064`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-05-000064&version=1) | [TruthMines/DisconnectedRealizationSpace](TruthMines/DisconnectedRealizationSpace/README.md) |
| Special functions | Sharp positive-parameter Turánian threshold ($a + \alpha + \beta \ge 1$), unique simple positive zero below threshold, and sharp log-concavity half-line $[1, \infty)$ for reciprocal-gamma series | Lean 4, [`PALOMAR-2026-12-07-000035`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-07-000035&version=1) | [TruthMines/ReciprocalGammaLogConcavity](TruthMines/ReciprocalGammaLogConcavity/README.md) |
| Spectral theory | Sharp Hausdorff convergence criterion ($\operatorname{int}\sigma(A) = \varnothing$) and resolution of Böttcher, Embree, and Lindner (2002) Conjectures 7.1 to 7.4 | Proof + rational verifiers | [experiments/laurent-local-perturbations](experiments/laurent-local-perturbations/README.md) |
| Spectral theory | Disproof of Böttcher and Grudsky (2002) Conjecture 2.3 at minimal band span $p + q = 3$ and iff hole-selection criterion for analytic Toeplitz symbols | Proof + rational verifiers | [experiments/toeplitz-spectral-value-jumps](experiments/toeplitz-spectral-value-jumps/README.md) |
| Spectral PDE | Planar Dirichlet Laplacian eigenvalue ratio bounds $\lambda_3/\lambda_1 < \frac{3{,}775{,}663}{1{,}024{,}000}$ and $(\lambda_2+\lambda_3)/\lambda_1 < \frac{5{,}400{,}747}{1{,}024{,}000}$ (improving Ashbaugh–Benguria 1996 and Chen–Zheng 2011), plus $< \frac{1{,}345{,}251}{256{,}000}$ under the reciprocal-gap inequality | Lean 4 | [TruthMines/DirichletEigenvalueRatioBounds](TruthMines/DirichletEigenvalueRatioBounds/README.md) |
| Spectral PDE | Universal upper bounds in every dimension $n \ge 2$ on the first-two-eigenvalue ratios $\Lambda_2/\Lambda_1$ (buckling) and $\Gamma_2/\Gamma_1$ (clamped plate) | Proof + exact verifiers, [`hexagon:2612.00376v1`](https://hexagonmath.org/2612.00376v1) | [experiments/buckling-plate-ratio-all-dimensions](experiments/buckling-plate-ratio-all-dimensions/README.md) |

Browse Lean 4 packages under [`TruthMines/`](TruthMines/) (shared foundations in [TruthMines/README.md](TruthMines/README.md)) and standalone LaTeX manuscripts in [papers/README.md](papers/README.md). Standalone Lean 4 packages prepared for independent kernel verification live under [github.com/truth-mines](https://github.com/truth-mines).

## Repository layout

| Path | Contents |
| --- | --- |
| `TruthMines/` | Lean 4 formalizations built on Mathlib (`lean-toolchain`), discovered automatically via `lakefile.toml` globs, including shared foundations (`Core/`, `KroneckerSDP`), `@[open_question]` declarations, proofs, and refutations. See [TruthMines/README.md](TruthMines/README.md). |
| `experiments/` | Computational certificates, standalone verifiers, unit tests, and unedited `prior-work.md` search records. |
| `papers/` | Standalone LaTeX manuscripts built from verified results in this repository. See [papers/README.md](papers/README.md). |
| `frontier/` | Unified open-problem frontier: curated catalog across all 30 arXiv `math.*` subjects, structured evidence ledger, living research notes and testable hypotheses (`notes/`), pre-flight checks, and Lean `@[open_question]` inspection (`python3 -B -m frontier`). See [frontier/README.md](frontier/README.md). |
| `tools/` | Kernel-level Lean axiom auditor (`verify_lean.py`), external prior-art checker (`check_prior_art.py`), prior-work gate (`check_records.py`), pre-merge submission gate (`check_submission.py`), clean weekly release auditor (`weekly_release.py`), and Formal Conjectures indexer (`index_formal_conjectures.py`). See [tools/README.md](tools/README.md). |

## Verification

Incoming pull requests are verified in GitHub Actions ([`.github/workflows/ci.yml`](.github/workflows/ci.yml)), which runs `tools/check_submission.py --run-verifiers` under `python3 -E -B -O`, `tools/check_records.py`, changed test suites, and PR-scoped Lean 4 verification (`lake build` and `tools/verify_lean.py --compiled` for zero `sorry` warnings and standard axioms only: `propext`, `Classical.choice`, and `Quot.sound`). Substantive review criteria are documented in [REVIEW.md](REVIEW.md). Weekly releases are cut from a pinned `main` commit only after a clean, cache-free full build and full `tools/verify_lean.py` audit pass (`tools/weekly_release.py`), with the machine-generated `verify_report.json` attached to each GitHub Release. Selected results packaged as standalone repositories under [github.com/truth-mines](https://github.com/truth-mines) also undergo independent third-party Lean 4 kernel verification on [Palomar Registry](https://palomar-registry.org/).

Anyone can independently re-verify any commit from the repository root:

```sh
lake build
python3 -B -m frontier
python3 -B -m frontier --lean
python3 -B tools/check_records.py
python3 -B -m unittest discover -s tools -p 'test_*.py' -v
python3 -B -m unittest discover -s frontier -p 'test_*.py' -v
```

To run the pre-merge submission gate on a branch or directory:

```sh
python3 -E -B -O tools/check_submission.py --diff main --run-verifiers
```

To audit a Lean module directly against the kernel environment:

```sh
python3 -B tools/verify_lean.py --compiled --allow-no-theorems --json TruthMines/Frontier.lean
```

## Archival, timestamping, and citation

- **Citation.** Cite this repository using [CITATION.cff](CITATION.cff) or the Zenodo metadata in [.zenodo.json](.zenodo.json).
- **Releases.** Weekly dated GitHub releases are created by `tools/weekly_release.py` from a pinned `main` commit only after a clean, cache-free full build and full axiom audit pass, attaching `verify_report.json` and archiving to Zenodo with persistent DOIs.
- **Automated timestamping.** Whenever `TruthMines/` or `experiments/` changes on `main` (or via manual dispatch for a commit in `main` history), `.github/workflows/timestamp.yml` builds a deterministic `SHA256SUMS` manifest of tracked `TruthMines/` and `experiments/` files, signs a Sigstore-backed GitHub build provenance attestation for that manifest, and submits a best-effort Software Heritage Save-Code-Now archival request. Timestamping records existence time only and is independent of proof verification.

To verify a checkout against the Sigstore provenance attestation:

```sh
git ls-files -z -- TruthMines experiments | LC_ALL=C sort -z | xargs -0 sha256sum > SHA256SUMS
gh attestation verify SHA256SUMS --repo tomato414941/truth-mines
```

## License

Released under the [MIT License](LICENSE).
