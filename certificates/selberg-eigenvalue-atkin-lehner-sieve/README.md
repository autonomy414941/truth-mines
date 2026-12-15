# Selberg's Eigenvalue Conjecture via Atkin-Lehner Sieve

Rigorous integer interval-arithmetic Selberg trace-formula certificates proving that no Maass newform of trivial character has Laplace eigenvalue in $(0, 1/4)$ for:

- $\Gamma_0(2310)$ (all 32 divisors, 486 Atkin-Lehner sign and parity classes),
- $\Gamma_0(8610)$ (all 32 divisors, 486 classes, up to support size 28), and
- a 542-level squarefree family with $\kappa(N) = \prod_{p \mid N,\; p > 2} (p-1)/2 \le 120$ (190 levels exceeding 880), recorded in `family_certificates.tsv` with replay verification.

## Contents

- `ball.py`, `reduced_forms.py`, `spline_basis.py`, `class_trace.py`, `positivity_certificate.py`, `level_certificates.py` — integer ball arithmetic, binary quadratic form enumeration, B-spline basis, sieved class traces, and positivity certificates (depends on `numpy`).
- `verify_gamma0_2310.py`, `verify_gamma0_8610.py` — full divisor-lattice verifiers for $\Gamma_0(2310)$ and $\Gamma_0(8610)$.
- `family_certificates.tsv`, `run_family_certificates.py`, `verify_family_table.py` — recorded 543-level certificate table and replay verifier.
- `verify_arithmetic_core.py`, `check_transform_identities.py`, `check_known_maass_forms.py`, `verify_negative_controls.py` — independent arithmetic, identity, known-form, and negative-control checks.
- `manifest.toml` — declarative manifest for `tools/verify_certificates.py`.

## Verification

From the repository root:

```bash
python3 -E -B -O tools/verify_certificates.py certificates/selberg-eigenvalue-atkin-lehner-sieve --tier all
```

Or run individual verifiers inside this directory:

```bash
python3 -E -B -O verify_gamma0_2310.py
python3 -E -B -O verify_family_table.py
python3 -E -B -O verify_gamma0_8610.py
```
