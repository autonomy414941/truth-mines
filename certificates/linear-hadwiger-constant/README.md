# Linear Hadwiger Constant (`493000`)

Exact rational certificates and independent audits verifying the numerical, exponential, ceiling-residue, and piecewise-linear side conditions for the universal factor `493000` in the two-scale linear Hadwiger bound (the graph-theoretic modifications to Wood's Proposition 8.1 and Lemma 9.2 are proved in `papers/linear-hadwiger-constant/main.tex` and are not machine-checked).

## Files

- `verify.py` — primary exact-rational verifier checking the two-scale bootstrap, hinge potential discount, integer ceiling residues, root cutoffs, and 8 negative mutations.
- `independent_scale.py` — independent audit of Table 4, the two-scale bootstrap schedule, Proposition 8.1 linear forms, Section 9 constants, and premise/proposal mutations.
- `independent_potential.py` — independent piecewise-linear (`PL`) audit of the hinge potential, rounding residues, side hypotheses, exhaustive scaled-down recursion grid, and negative controls.
- `manifest.toml` — declarative verification manifest.

## Verification

Run through the repository certificate runner:

```bash
python3 -E -B -O tools/verify_certificates.py certificates/linear-hadwiger-constant --tier all
```
