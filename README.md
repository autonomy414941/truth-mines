# Truth Mines

Truth Mines is the canonical living repository for machine-checked Lean 4 proofs and independently verified computational certificates across mathematics and the exact theoretical sciences.

## Selected highlights

A small curated sample of results in this repository (not an exhaustive catalog). Each topic lives in its own directory under [`TruthMines/`](TruthMines/) or [`certificates/`](certificates/) with its own `README.md`.

| Area | Result | Verification | Entry |
| --- | --- | --- | --- |
| Combinatorics | Diagonal Ramsey upper bound $R(k, k) \le \lfloor (623/200)^k \rfloor = \lfloor 3.115^k \rfloor$ for all sufficiently large $k$ (Erdős Problem #77) | Lean 4 | [TruthMines/DiagonalRamsey](TruthMines/DiagonalRamsey/README.md) |
| Distributed computing | Wait-free linearizable FIFO queues from atomic read/write registers and test-and-set for every $n \ge 2$ ($\mathrm{Common}_2$ / TCS-3416, refuting Li's conjecture) | Lean 4 | [TruthMines/CommonTwoQueue](TruthMines/CommonTwoQueue/README.md) |
| Extremal combinatorics | Full Kalai–Meagher conjecture for intersecting families of convex $n$-gon triangulations ($|\mathcal{F}| \le C_{n-3}$ with ear-star uniqueness, all $n \ge 4$) | Lean 4 | [TruthMines/KalaiMeagher](TruthMines/KalaiMeagher/README.md) |
| Spectral PDE | Planar Payne–Pólya–Weinberger eigenvalue sum conjecture $(\lambda_2(\Omega) + \lambda_3(\Omega))/\lambda_1(\Omega) \le 2\,j_{1,1}^2/j_{0,1}^2$ | Lean 4 + certified Barta cover | [TruthMines/PPWEigenvalueSumConjecture](TruthMines/PPWEigenvalueSumConjecture/README.md) |
| Matrix analysis | Exact optimal two-dimensional arbitrary-norm Kreiss matrix constant $C(2) = 4$ (LeVeque–Trefethen 1984; Spijker 1991) | Lean 4 | [TruthMines/ArbitraryNormQuadraticKreiss](TruthMines/ArbitraryNormQuadraticKreiss/README.md) |
| Number theory | Unconditional subexponential $abc$ inequality $h_K(x) \le C_{K,\varepsilon}\exp(\varepsilon r_K(x))$ over every fixed number field $K$ | Lean 4, [`PALOMAR-2026-12-12-000033`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-12-000033&version=1), [`hexagon:2612.02221v1`](https://hexagonmath.org/2612.02221v1) | [TruthMines/NumberFieldSubexponentialAbc](TruthMines/NumberFieldSubexponentialAbc/README.md) |
| Discrete geometry | 8-dimensional Borsuk partition into at most 86 parts ($b(8) \le 86$, improving Tolmachev's $89$) | Lean 4, [`PALOMAR-2026-12-10-000012`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-10-000012&version=1), [`hexagon:2612.00805v1`](https://hexagonmath.org/2612.00805v1) | [TruthMines/BorsukEightDimensionalCover](TruthMines/BorsukEightDimensionalCover/README.md) |

Browse all Lean 4 packages under [`TruthMines/`](TruthMines/) (shared foundations in [TruthMines/README.md](TruthMines/README.md)), computational proof certificates under [`certificates/`](certificates/), standalone LaTeX manuscripts in [papers/README.md](papers/README.md), and standalone Lean 4 packages prepared for independent third-party kernel verification under [github.com/truth-mines](https://github.com/truth-mines).

## Repository layout

| Path | Contents |
| --- | --- |
| `TruthMines/` | Lean 4 formalizations built on Mathlib (`lean-toolchain`), discovered automatically via `lakefile.toml` globs, including shared foundations (`Core/`, `KroneckerSDP`), proofs, and refutations. See [TruthMines/README.md](TruthMines/README.md). |
| `certificates/` | Declarative computational proof certificates and manifest-driven independent verifiers (`manifest.toml`). |
| `papers/` | Standalone LaTeX manuscripts built from verified results in this repository. See [papers/README.md](papers/README.md). |
| `tools/` | Kernel-level Lean axiom auditor (`verify_lean.py`), declarative certificate verifier (`verify_certificates.py`), external prior-art checker (`check_prior_art.py`), pre-merge submission gate (`check_submission.py`), clean weekly release auditor (`weekly_release.py`), and Formal Conjectures indexer (`index_formal_conjectures.py`). See [tools/README.md](tools/README.md). |

## Verification

Incoming pull requests are verified in GitHub Actions ([`.github/workflows/ci.yml`](.github/workflows/ci.yml)), which runs `tools/check_submission.py` under `python3 -E -B -O`, `tools/verify_certificates.py --tier standard` on changed `certificates/` families (and automatically runs `tools/verify_certificates.py --tier heavy` in a dedicated `heavy-certificates` job with up to a 6-hour budget as a required `CI Gate` check whenever any changed family declares `tier = "heavy"` claims), changed test suites, and PR-scoped Lean 4 verification (`lake build` and `tools/verify_lean.py --compiled` for zero `sorry` warnings, zero `native_decide`, and standard axioms only: `propext`, `Classical.choice`, and `Quot.sound`). Contribution workflow and local verification commands live in [CONTRIBUTING.md](CONTRIBUTING.md), and substantive review criteria are documented in [REVIEW.md](REVIEW.md). Weekly releases are cut from a pinned `main` commit only after a clean, cache-free full build and full `tools/verify_lean.py` audit pass (`tools/weekly_release.py`), with the machine-generated `verify_report.json` attached to each GitHub Release. Selected results packaged as standalone repositories under [github.com/truth-mines](https://github.com/truth-mines) also undergo independent third-party Lean 4 kernel verification on [Palomar Registry](https://palomar-registry.org/).

Anyone can independently re-verify any commit from the repository root:

```sh
lake build
python3 -E -B -O tools/verify_certificates.py --all --tier standard
python3 -B -m unittest discover -s tools -p 'test_*.py' -v
```

To run the pre-merge submission gate on a branch or directory:

```sh
python3 -E -B -O tools/check_submission.py --diff main
```

To audit a Lean module directly against the kernel environment:

```sh
python3 -B tools/verify_lean.py --compiled --json TruthMines/RadoBoundedness/MainBound.lean
```

## Archival, timestamping, and citation

- **Citation.** Cite this repository using [CITATION.cff](CITATION.cff) or the Zenodo metadata in [.zenodo.json](.zenodo.json).
- **Releases.** Weekly dated GitHub releases are created by `tools/weekly_release.py` from a pinned `main` commit only after a clean, cache-free full build and full axiom audit pass, attaching `verify_report.json` and archiving to Zenodo with persistent DOIs.
- **Automated timestamping.** Whenever `TruthMines/` or `certificates/` changes on `main` (or via manual dispatch for a commit in `main` history), `.github/workflows/timestamp.yml` builds a deterministic `SHA256SUMS` manifest of tracked `TruthMines/` and `certificates/` files, signs a Sigstore-backed GitHub build provenance attestation for that manifest, and submits a best-effort Software Heritage Save-Code-Now archival request. Timestamping records existence time only and is independent of proof verification.

To verify a checkout against the Sigstore provenance attestation:

```sh
git ls-files -z -- TruthMines certificates | LC_ALL=C sort -z | xargs -0 sha256sum > SHA256SUMS
gh attestation verify SHA256SUMS --repo tomato414941/truth-mines
```

## License

Released under the [MIT License](LICENSE).
