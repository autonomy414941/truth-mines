# Verification and problem-indexing tools

These standalone Python scripts require only Python 3.10 or later.

## Verify a Lean 4 file

`verify_lean.py` runs Lean on one or more `.lean` files and enforces three checks:

- The file compiles with exit status 0.
- Every non-private `theorem` or `lemma` depends only on the standard Lean axioms (`propext`, `Classical.choice`, and `Quot.sound`). This blocks `sorryAx`, custom axioms, and `native_decide` compiler axioms.
- The JSON output includes the kernel-elaborated type (`#check @_root_.<name>`) for each verified theorem, exposing all implicit and explicit binders so downstream consumers can check statement correspondence.
- The file does not use broad `import Mathlib` or `import FormalConjecturesUtil` imports, unless you pass `--allow-broad-mathlib`. Narrow `Mathlib.*` imports reduce per-process memory use during parallel verification.

When a `lakefile.toml` or `lakefile.lean` exists in a parent directory, `verify_lean.py` runs `lake env lean`. Otherwise it runs `lean` directly.

```sh
python3 tools/verify_lean.py experiments/output-projections/ProjectionCertificate.lean
python3 tools/verify_lean.py --json path/to/Proof.lean
```

To verify on a disposable remote compute host without storing repository state there, sync the checkout to a temporary directory on that host and run `python3 tools/verify_lean.py` remotely.

## Index open problems from Formal Conjectures

`index_formal_conjectures.py` scans a local checkout of [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures) and writes deterministic JSONL records for tagged statements.

```sh
python3 tools/index_formal_conjectures.py --root /path/to/formal-conjectures --summary
python3 tools/index_formal_conjectures.py --root /path/to/formal-conjectures --ams 11 --questions-only
```

## Run unit tests

```sh
python3 -m unittest discover -s tools -p 'test_*.py'
```
