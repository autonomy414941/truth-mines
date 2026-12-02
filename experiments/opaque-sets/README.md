# Opaque Sets Experiments and Prior-Work Audit

This directory holds the reproducible numerical certificate checks and prior-work audit accompanying
`TruthMines/OpaqueSets/`.

## Contents

- [`prior-work.md`](prior-work.md) — Unedited output of `tools/check_prior_art.py` across all
  eight venues (`upstream_prs_issues`, `github_issues`, `github_repositories`, `github_code`,
  `palomar`, `lefttosolve`, `arxiv`, `openalex`).
- [`verify_opaque_bounds.py`](verify_opaque_bounds.py) — Standalone pure-Python exact rational
  (`fractions.Fraction`, zero floating-point arithmetic) verifier checking the Taylor polynomial
  trigonometric enclosures and rational certificate inequalities used in the Lean 4 proofs for:
  1. Unrestricted unit square (`2 + 1472 / 10^6`)
  2. Interior unit square (`2 + 331 / 10^5`)
  3. Unrestricted unit disk (`π + 894 / 10^7`, including all `3^6 = 729` extreme points of `(Δ_2)^6`)
  4. Unrestricted unit equilateral triangle (`3/2 + 166 / 10^6`, including all 4 Pythagorean
     tangent-dual endpoint derivations from 3 rational unit vectors, all 11 Lagrange subintervals,
     and the final linear + negative-discriminant quadratic bounds)

## Usage

```bash
python3 experiments/opaque-sets/verify_opaque_bounds.py
```
