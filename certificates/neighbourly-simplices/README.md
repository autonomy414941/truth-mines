# Neighbourly Simplices and Triangle-Free Neighbourly Codes

Combinatorial, SAT, and oriented-matroid chirotope certificates for triangle-free neighbourly codes ($T_3 = 5$, $T_4 = 10$, tree codes $C_k$), based neighbourly 4-simplices ($b_4 = 9$), non-realisability of 21-word 5-codes, and rainbow transversals ($\tau(V) \le \Delta(V)$ for every class in six finite $(k, R)$ regimes, listed below).

## Files

- `tree_code.py`, `check_code.py` — construction of triangle-free neighbourly tree codes $C_k$ (`|C_k| = floor(2^(k+1)/3)`) and neighbourly/triangle-free code verifier.
- `cube_bounds.py`, `largest_column_cubes.py` — largest-column cube exclusion and CaDiCaL (`python-sat`) SAT encoding for $T_3 \le 5$ and $T_4 \le 10$.
- `based_family_chirotope.py`, `paper_chirotope_check.py`, `ten-word-codes.txt` — chirotope SAT encoding for based neighbourly 4-simplices, exact determinant validation on the paper's 9-simplex family, and UNSAT proof for all 66 candidate 10-word codes ($b_4 \le 9$). `--verify-coverage` first checks each code as written, before any pure shared column is split: each must be a triangle-free neighbourly 4-code with distinct supports. It then checks exact equality of the sets of canonical classes after `split_pure`: the 66 classes returned by `classify_largest.py 4 10 5` reduce to 48 classes, all covered by `ten-word-codes.txt` with no extras. Splitting pure shared columns preserves chirotope realisability, so coverage at this level suffices for the refutation.
- `family_chirotope.py`, `paper_family_chirotope_check.py`, `four-word-obstruction-code.txt`, `sat-found-21-word-code.txt` — unbased family chirotope SAT encoding with lazy Grassmann–Plücker cuts, exact determinant validation on the paper's 18-simplex family, and UNSAT refutations of the 4-word obstruction, $C_5$, and the SAT-found 21-word 5-code.
- `classify_largest.py`, `rainbow_transversals.py` — isomorphism classification of neighbourly codes with $R$ words, exhaustive up to splitting pure shared columns (`split_pure`), and verification of $\tau(V) \le \Delta(V)$ in exactly six finite regimes: triangle-free neighbourly codes with $(k, R) = (4, 10)$, and neighbourly codes with triangles allowed for $(k, R) = (2, 3), (3, 6), (4, 10), (4, 11), (4, 12)$. The inequality depends only on conflict positions, which splitting leaves unchanged, so checking every returned class covers every code in these regimes. Nothing is claimed for other $(k, R)$. Classification uses pure-Python canonical graph refinement, requiring no external `pynauty`; a SAT enumeration that would exceed `--cap` fails instead of truncating.
- `certify.sh`, `certify_based.sh`, `certify_families.sh` — optional scripts generating DIMACS CNFs for standalone `cadical` + formally verified `cake_lpr` LRAT proof checking (`s VERIFIED UNSAT`).
- `manifest.toml` — declarative verification manifest.

## Side bounds for general neighbourly codes

The words that carry the same bit at one position, with that position deleted, form a neighbourly $(k-1)$-code. So each side of a column has at most $M_{k-1}$ words, where $M_j$ is the largest size of a neighbourly $j$-code.

With `side_max` $\ge M_{k-1}$, `classify_largest.py k R side_max --triangles` is exhaustive **up to splitting pure shared columns**. A pure shared column carries the same bit in every word using it. `split_pure` replaces it with a separate private position for each such word. This preserves $k$, $R$, and every pair's unique conflict, cannot create a triangle, and keeps distinct supports distinct. It can separate equal supports, which is why the coverage check validates the original codes before splitting.

Let $t$ be the size of a largest mixed column. The encoding limits every other shared column to $t$ bits and each of its sides to $\min(\texttt{side\_max}, t-1)$ bits. It also uses $N$ slots for all shared columns, although `cube_bounds.py` bounds only the number of mixed columns by $N$. Pure shared columns need not fit these limits. After splitting, every remaining shared column is mixed, so there are at most $N$ of them, each has size at most $t$, and each side has size at most $\min(M_{k-1}, t-1)$. Thus any code with $R$ words has a split form represented by the enumeration. The output can still distinguish classes that coincide after splitting.

In particular, zero classes rules out any code of that size, not just codes without pure shared columns. The manifest's `verify-general-side-bounds` check uses this implication inductively:

- $M_1 = 1$: two 1-words conflict only if their one bit is at the same position, and then their supports are equal, which a code forbids.
- $M_2 \le 3$: `classify_largest.py 2 4 1 --triangles` finds 0 classes of neighbourly 2-codes with 4 words, and a larger code would contain one.
- $M_3 \le 6$: `classify_largest.py 3 7 3 --triangles` finds 0 classes of neighbourly 3-codes with 7 words, and a larger code would contain one.

The classifications for $(2, 3)$ and $(3, 6)$ find one class each, so $M_2 = 3$ and $M_3 = 6$. The general runs for $k = 4$ therefore use `side_max` 6. The triangle-free run for $(4, 10)$ uses `side_max` 5, because $T_3 \le 5$ (claim `upper-bounds-t3-t4`); the same coverage argument applies with $T_{k-1}$ in place of $M_{k-1}$.

## Verification

Run through the repository certificate runner (requires `numpy` and `python-sat` from `tools/verifier-requirements.txt`; four claims are `standard`, while `based-families-b4-eq-9` is `heavy`):

```bash
python3 -E -B -O tools/verify_certificates.py certificates/neighbourly-simplices --tier standard
python3 -E -B -O tools/verify_certificates.py certificates/neighbourly-simplices --tier all
```
