# Truth Mines

Truth Mines is the canonical living repository for machine-checked Lean 4 proofs, independently verified computational certificates, and a frontier map of open problems across mathematics.

## Selected results

| Area | Result | Verification | Entry |
| --- | --- | --- | --- |
| Complex analysis | Bergman kernel zeros on convex and strongly convex real-analytic domains in $\mathbb{C}^2$ (Boas 2000 Problem 5) | Lean 4 | [TruthMines/LuQiKengBergmanZeros](TruthMines/LuQiKengBergmanZeros/README.md) |
| Discrete geometry | Kuperberg's quadrilateral conjecture: explicit $\mathrm{Area}(Q) \le \frac{141}{100}\,\mathrm{Area}(K)$ for every planar convex body | Lean 4 | [TruthMines/KuperbergQuadrilateral](TruthMines/KuperbergQuadrilateral/README.md) |
| Extremal combinatorics | Hypercube $C_6$ edge Turán density $\pi_e(C_6) \le \frac{36{,}037{,}459}{100{,}663{,}296} < \frac{179}{500}$ | Lean 4 | [TruthMines/HypercubeC6Turan](TruthMines/HypercubeC6Turan/README.md) |
| Discrete geometry | Radó's unit-ball covering problem: universal non-sharpness of Blichfeldt's lattice bound for all $d \ge 2$, plus records in $d = 2, 3, 4, 8$ | Lean 4 | [TruthMines/RadoLatticeCovering](TruthMines/RadoLatticeCovering/README.md) |
| Operations research | Alpern's symmetric rendezvous value on the line: $4.199 \le R^s \le 4.25452$, cutting 47.3% of the 2008 benchmark interval | Lean 4 | [TruthMines/AlpernRendezvous](TruthMines/AlpernRendezvous/README.md) |
| Oriented matroids | 12-point rank-3 point configuration with a disconnected realization space (improving Tsukamoto's 2013 record of 13) | Exact rational certificate | [experiments/smallest-disconnected-realization-space](experiments/smallest-disconnected-realization-space/README.md) |
| Spectral theory | Sharp Hausdorff convergence criterion ($\operatorname{int}\sigma(A) = \varnothing$) and resolution of Böttcher–Embree–Lindner (2002) Conjectures 7.1–7.4 | Proof + rational verifiers | [experiments/laurent-local-perturbations](experiments/laurent-local-perturbations/README.md) |
| Spectral theory | Disproof of Böttcher–Grudsky (2002) Conjecture 2.3 at minimal band span $p + q = 3$ and iff hole-selection criterion for analytic Toeplitz symbols | Proof + rational verifiers | [experiments/toeplitz-spectral-value-jumps](experiments/toeplitz-spectral-value-jumps/README.md) |
| Spectral PDE | Universal upper bounds in every dimension $n \ge 2$ on the first-two-eigenvalue ratios $\Lambda_2/\Lambda_1$ (buckling) and $\Gamma_2/\Gamma_1$ (clamped plate) | Proof + exact verifiers | [experiments/buckling-plate-ratio-all-dimensions](experiments/buckling-plate-ratio-all-dimensions/README.md) |

## Repository layout

| Path | Contents |
| --- | --- |
| `TruthMines/` and `TruthMines.lean` | Lean 4 formalizations built on Mathlib (`lean-toolchain`), including `@[open_question]` declarations, proofs, and refutations. |
| `experiments/` | Computational certificates, standalone verifiers, unit tests, and unedited `prior-work.md` search records. |
| `papers/` | Standalone LaTeX manuscripts and submission bundles built from verified results in this repository. |
| `frontier-map/` | Unified open-problem catalog across all 30 arXiv `math.*` subjects, with a self-contained visual atlas ([frontier-map/atlas.html](frontier-map/atlas.html)). See [frontier-map/README.md](frontier-map/README.md). |
| `mining/` | Lean frontier inspection and investigation ranking. See [mining/README.md](mining/README.md). |
| `tools/` | Kernel-level Lean axiom auditor (`verify_lean.py`), ten-venue prior-art checker (`check_prior_art.py`), prior-work gate (`check_records.py`), pre-merge submission gate (`check_submission.py`), blind portfolio evaluator (`blind_eval.py`), and Formal Conjectures indexer (`index_formal_conjectures.py`). See [tools/README.md](tools/README.md). |

## Verification

Every Lean file in `TruthMines/` is audited in CI (`.github/workflows/verify.yml`) for zero `sorry` warnings and standard axioms only (`propext`, `Classical.choice`, and `Quot.sound`).

Run the local checks from the repository root:

```sh
lake build
python3 -B -m mining
python3 -B tools/check_records.py
python3 -B -m unittest discover -s tools -p 'test_*.py' -v
python3 -B -m unittest discover -s mining -p 'test_*.py' -v
python3 -B -m unittest discover -s frontier-map -p 'test_*.py' -v
```

To run the pre-merge submission gate on a branch or directory:

```sh
python3 -E -B tools/check_submission.py --diff main --run-verifiers
```

To audit a Lean module directly against the kernel environment:

```sh
python3 -B tools/verify_lean.py --compiled --allow-no-theorems --json TruthMines/Frontier.lean
```

## Archival, timestamping, and citation

- **Citation.** Cite this repository using [CITATION.cff](CITATION.cff) or the Zenodo metadata in [.zenodo.json](.zenodo.json).
- **Releases.** Tagged GitHub releases are archived on Zenodo with persistent DOIs.
- **Automated timestamping.** After `Verify` succeeds on `main`, `.github/workflows/timestamp.yml` builds a deterministic `SHA256SUMS` manifest of tracked `TruthMines.lean`, `TruthMines/`, and `experiments/` files, signs a Sigstore-backed GitHub build provenance attestation for that manifest, and submits a best-effort Software Heritage Save-Code-Now archival request.

To verify a checkout against the Sigstore provenance attestation:

```sh
git ls-files -z -- TruthMines.lean TruthMines experiments | LC_ALL=C sort -z | xargs -0 sha256sum > SHA256SUMS
gh attestation verify SHA256SUMS --repo tomato414941/truth-mines
```

## License

Released under the [MIT License](LICENSE).
