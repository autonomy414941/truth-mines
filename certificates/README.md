# Computational Proof Certificates (`certificates/`)

This directory holds independently machine-checked computational proof certificates for results that are not (or not yet) formalized end-to-end inside the Lean 4 kernel.

Each problem family lives in its own directory `certificates/<family>/` and must provide a declarative `manifest.toml` (schema version `1`) validated by [`tools/verify_certificates.py`](../tools/verify_certificates.py).

## Directory Contract

Every `certificates/<family>/manifest.toml` declares:

- `schema_version = 1`, `family` (matching the directory name), and a short `description`.
- One or more `[[claims]]` entries, each specifying:
  - `id`, `summary`, and resource `tier` (`"standard"` for CI-runnable checks up to 600s, or `"heavy"` for long-running / high-memory verifiers up to 86400s).
  - Optional `lean_reduction` references pointing to `TruthMines.*` modules when Lean formalizes the reduction and the certificate discharges a finite computation.
  - Pinned inputs (`[[claims.inputs]]`): every certificate data input is pinned by lowercase SHA-256 digest (`path` + `sha256` for repository-tracked files, or `zenodo_doi` + `filename` + `sha256` for externalized large archives).
  - Optional deterministic `[[claims.build]]` steps (writing compiled binaries to `{build_dir}`, never modifying `{family_dir}`).
  - `[[claims.checks]]` containing **at least one `positive` check** (valid certificate passes with exit 0) and **at least one `negative` check** (genuinely tampered certificate or invalid bound is rejected with non-zero exit).

Python verifiers run under `python3 -E -B -O` using only the Python standard library and pinned packages in [`tools/verifier-requirements.txt`](../tools/verifier-requirements.txt), and must never rely on bare `assert` statements.

## Verification

From the repository root:

```sh
# Verify all standard-tier certificate families (run automatically in CI on diffs)
python3 -E -B -O tools/verify_certificates.py --all --tier standard

# Verify a single family across all tiers (including heavy)
python3 -E -B -O tools/verify_certificates.py certificates/<family> --tier all

# Validate all manifests and SHA-256 input digests without executing verifiers
python3 -E -B -O tools/verify_certificates.py --all --manifest-only
```
