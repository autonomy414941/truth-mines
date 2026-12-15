# Neighbourly Simplices and Triangle-Free Neighbourly Codes

Combinatorial, SAT, and oriented-matroid chirotope certificates for triangle-free neighbourly codes ($T_3 = 5$, $T_4 = 10$, tree codes $C_k$), based neighbourly 4-simplices ($b_4 = 9$), non-realisability of 21-word 5-codes, and rainbow transversals ($\tau(V) \le \Delta(V)$).

## Files

- `tree_code.py`, `check_code.py` — construction of triangle-free neighbourly tree codes $C_k$ (`|C_k| = floor(2^(k+1)/3)`) and neighbourly/triangle-free code verifier.
- `cube_bounds.py`, `largest_column_cubes.py` — largest-column cube exclusion and CaDiCaL (`python-sat`) SAT encoding for $T_3 \le 5$ and $T_4 \le 10$.
- `based_family_chirotope.py`, `paper_chirotope_check.py`, `ten-word-codes.txt` — chirotope SAT encoding for based neighbourly 4-simplices, exact determinant validation on the paper's 9-simplex family, and UNSAT proof for all 66 candidate 10-word codes ($b_4 \le 9$).
- `family_chirotope.py`, `paper_family_chirotope_check.py`, `four-word-obstruction-code.txt`, `sat-found-21-word-code.txt` — unbased family chirotope SAT encoding with lazy Grassmann–Plücker cuts, exact determinant validation on the paper's 18-simplex family, and UNSAT refutations of the 4-word obstruction, $C_5$, and the SAT-found 21-word 5-code.
- `classify_largest.py`, `rainbow_transversals.py` — isomorphism classification of extremal neighbourly codes (using pure-Python canonical graph refinement, requiring no external `pynauty`) and exhaustive verification of $\tau(V) \le \Delta(V)$.
- `certify.sh`, `certify_based.sh`, `certify_families.sh` — optional scripts generating DIMACS CNFs for standalone `cadical` + formally verified `cake_lpr` LRAT proof checking (`s VERIFIED UNSAT`).
- `manifest.toml` — declarative verification manifest.

## Verification

Run through the repository certificate runner (requires `numpy` and `python-sat` from `tools/verifier-requirements.txt`; four claims are `standard`, while `based-families-b4-eq-9` is `heavy`):

```bash
python3 -E -B -O tools/verify_certificates.py certificates/neighbourly-simplices --tier standard
python3 -E -B -O tools/verify_certificates.py certificates/neighbourly-simplices --tier all
```
