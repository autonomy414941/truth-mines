# Truth Mines

Truth Mines is the canonical living repository for machine-checked Lean 4 proofs, independently verified computational certificates, and a frontier map of open problems across mathematics.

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
