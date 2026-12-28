# Hard-Square Phase Coexistence ($\lambda \ge 949/200$)

## Theorem

For every real activity $\lambda \ge 949/200 = 4.745$, the nearest-neighbor hard-core model on $\mathbb{Z}^2$ admits at least two Gibbs measures.

## Claims

1. **Signed corner catalogue and exact small controls (`geometry-and-small-controls`, standard tier):**
   - `templates.py` validates all 2,582 signed turn words in `corners.txt` as impossible for large contours ($m \ge 16$, where the bounding rectangle is small relative to $U_m$ so the interior-escape check is sound) via finite local lattice-geometry implications and flood-fill trapping checks.
   - `controls.py` checks parameter sharpness for $(\lambda_0, r, \sigma) = (949/200, 90881/100000, 77409/50000)$, tests small exact Peierls contours and translated-window shifts, and exercises positive/negative acceptance on the compiled `verify` binary at small loop bound `12`.
2. **Weighted Peierls contour contraction (`peierls-contraction-48`, heavy tier, ~9.3 GiB peak RSS):**
   - `verify.cpp` enumerates all 9,413,204 simple Manhattan return words of length at most 48, builds the Aho-Corasick trie together with the 2,582 signed patterns from `corners.txt` (75,206,591 reachable product states), and certifies exact 128-bit integer contraction of $(A/\sigma)^{16}$ from iteration 80 to 96 with minimum decrease 31,084.

## Verification

```sh
python3 -E -B -O tools/verify_certificates.py certificates/hard-square-phase-coexistence --tier standard
python3 -E -B -O tools/verify_certificates.py certificates/hard-square-phase-coexistence --tier all
```
