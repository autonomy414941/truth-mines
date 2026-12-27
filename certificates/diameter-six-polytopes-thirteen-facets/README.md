# Simplicial polytope diameters: path enumerations, CNF encodings, and certification records

Exact combinatorial enumerations, dual independent CNF encodings, rational real-polytope satisfiability controls, and recorded `cake_lpr` certification tables for end-disjoint candidate shortest-path non-realizability instances (via the Klee–Walkup-type reduction) in simplicial $d$-polytopes with $n$ vertices (equivalently, dual simple $d$-polytopes with $n$ facets) and shortest-path length $k$:

- **Path-type enumeration completeness (`path-type-enumeration-completeness`)**: end-disjoint canonical shortest-path type lists for $(6,12,7)$ (10 types), $(5,12,8)$ (3,059 types), $(6,13,8)$ (486 types), and $(7,14,8)$ match brute-force labelled-path counts from `count_labelled_paths.c` (`(6,12,7)` is recomputed directly in the standard tier; the larger cases are cross-checked against recorded counts in `labelled-counts.txt`).
- **CNF encoding and `cake_lpr` records (`cnf-encoding-and-cake-lpr-records`)**: in the standard tier, `verify_cnf_writers.py` checks a sample of instances across two independent CNF writers (`encode_path.py`, `encode_path_second.py`) for clause-by-clause agreement and SHA-256 digest matches against the certification tables; exact rational realizations of actual polytopes satisfy the generated CNFs (`verify_real_polytopes.py`); and `check_certificates.py` validates hash syntax and recorded verdict fields in the `cake_lpr` tables covering all 10 types of $(6,12,7)$, all 3,059 types of $(5,12,8)$, and 414 of 486 types of $(6,13,8)$.

## Scope

The raw LRAT proof streams checked offline by `cake_lpr` are not stored in this repository because of their size; this certificate package verifies path-type completeness, independent CNF generation, exact rational satisfiability controls, and manifest/digest integrity of the recorded `cake_lpr` verdicts. Seventy-two shortest-path types of $(6,13,8)$ remain open.

## Contents

- `enumerate_paths.py`, `verify_path_types.py`, `count_labelled_paths.c`, `labelled-counts.txt`, `paths/d*.txt` — canonical path-type enumerations and brute-force labelled-path cross-checks.
- `encode_path.py`, `encode_path_second.py`, `verify_cnf_writers.py` — dual independent CNF writers and hash consistency verifier.
- `verify_real_polytopes.py` — exact rational real-polytope satisfiability controls.
- `check_certificates.py`, `certificates/d*.tsv` — `cake_lpr` verdict tables and integrity checker.
- `manifest.toml` — certificate manifest (`schema_version = 1`).

## Verification

Requires Python 3 (standard library only) and `gcc`. From the repository root:

```sh
python3 -E -B -O tools/verify_certificates.py certificates/diameter-six-polytopes-thirteen-facets --tier all
```
