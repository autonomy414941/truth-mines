---
status: obstructed
---

# Zarankiewicz number z(23, 24; 3, 3)

Checked on 2026-12-03. The $K_{3,3}$-free Zarankiewicz number $z(m, n; 3, 3)$
asks for the maximum number of $1$s in an $m \times n$ binary matrix containing
no $3 \times 3$ all-$1$ submatrix.

Per Jason Davies's live Zarankiewicz repository
([z24-k33 @ 1774191](https://github.com/jasondavies/zarankiewicz-numbers/tree/1774191d696070c53e32c3e211cae2fb9b6690d7/z24-k33),
updated 2026-12-02), the open interval for $23 \times 24$ stands at
$230 \le z(23, 24; 3, 3) \le 232$, with two known $230$-edge constructions
(including a circulant $24 \times 24$ deletion). Prior-art checks via
`tools/check_prior_art.py` (all 8 venues `ok`) confirmed no newer record.

## Verified obstructions for first-pass approaches

- **13-row anchoring inside Davies's circulant $24 \times 24$ matrix.**
  Fixing any $13$ rows of Davies's circulant $24 \times 24$ matrix and leaving
  the remaining $10$ rows completely free cannot reach $231$ edges. All
  $104{,}006$ rotation classes of $11$ dropped rows were exhausted (candidate
  generation cross-checked against $16$ direct enumerations and the $230$-edge
  positive control).
- **17-row anchoring inside the known $23 \times 23$ ($225$-edge) matrix.**
  Fixing any $17$ rows of the known $23 \times 23$ construction with $225$ edges
  and choosing the new column and remaining $6$ rows freely cannot reach $231$
  edges in either orientation (including transpose): $1{,}993$ row-deletion
  classes and $1{,}065{,}704$ column candidates per orientation.
- **22-cell deletion from circulant $230$ plus one full diagonal ($253$ cells).**
  Deleting any $22$ cells from the $253$-cell union of the circulant $230$
  construction and one extra diagonal cannot yield a $K_{3,3}$-free $231$-edge
  matrix across all $9$ equivalence classes (`drat-trim` 9/9 `VERIFIED`).
