# Spatial and Higher-Dimensional Erdős–Szekeres and Hole Lower Bounds

This directory contains the exact-integer companion verifier, unit test suite, and prior-work record for explicit integer realizations establishing spatial ($\mathbb{R}^3$), four-dimensional ($\mathbb{R}^4$), and five-dimensional ($\mathbb{R}^5$) Erdős–Szekeres and $k$-hole lower bounds.

## Main results and provenance

For integers $d \ge 2$ and $k \ge d + 1$:

- $g^{(d)}(k)$ is the smallest integer $n$ such that every set of $n$ points in $\mathbb{R}^d$ in general position (no $d + 1$ points on a common hyperplane) contains $k$ points in convex position (a *convex $k$-gon*).
- $h^{(d)}(k)$ is the smallest integer $n$ such that every such set contains a *$k$-hole* (a convex $k$-gon whose convex hull contains no other point of the set). Since every $k$-hole is a convex $k$-gon, $g^{(d)}(k) \le h^{(d)}(k)$ whenever $h^{(d)}(k)$ exists.

### Unconditional lower bounds certified here and in Lean 4

We construct and verify explicit integer point sets in strict general position:

1. **Spatial $7$-gons ($\mathbb{Z}^3$, $12$ points):** `SPATIAL_TWELVE_POINTS` $\subset \{0, \dots, 1334\}^3$ contains no convex $7$-gon, establishing $g^{(3)}(7) \ge 13$ and $h^{(3)}(7) \ge 13$ (matching Scheucher's upper bound $g^{(3)}(7) \le 13$).
2. **Spatial $8$-gons ($\mathbb{Z}^3$, $16$ points — new record):** `SPATIAL_SIXTEEN_POINTS` $\subset \{0, \dots, 7784\}^3$ contains no convex $8$-gon, establishing
   $$g^{(3)}(8) \ge 17 \quad \text{and} \quad h^{(3)}(8) \ge 17,$$
   strictly improving the previously best-known lower bounds $g^{(3)}(8) \ge 16$ and $h^{(3)}(8) \ge 16$ of Deep Bhattacharjee and Ushashi Bhattacharya (2026-10-20, Zenodo `10.5281/zenodo.23485633`).
3. **Spatial $9$-gons and $10$-gons ($\mathbb{Z}^3$, $19$ and $20$ points — new records):** `SPATIAL_NINETEEN_POINTS` $\subset \{0, \dots, 118424\}^3$ contains no convex $9$-gon, and adjoining $(0, 0, 1)$ gives `SPATIAL_TWENTY_POINTS` in strict general position with no convex $10$-gon, establishing
   $$g^{(3)}(9) \ge 20, \quad h^{(3)}(9) \ge 20, \quad g^{(3)}(10) \ge 21, \quad \text{and} \quad h^{(3)}(10) \ge 21,$$
   strictly improving $g^{(3)}(9) \ge 19$, $h^{(3)}(9) \ge 19$, and $g^{(3)}(10) \ge 20$ of Bhattacharjee and Bhattacharya (`10.5281/zenodo.23485633`).
4. **Four dimensions ($\mathbb{Z}^4$, $12$ points):** `FOUR_DIM_TWELVE_POINTS` $\subset \{0, \dots, 10^8\}^4$ contains no convex $8$-gon, establishing $g^{(4)}(8) \ge 13$ and $h^{(4)}(8) \ge 13$ (hence $g^{(4)}(8) = h^{(4)}(8) = 13$ with Scheucher's upper bound).
5. **Five dimensions ($\mathbb{Z}^5$, $12$ points):** `FIVE_DIM_TWELVE_POINTS` $\subset \{0, \dots, 2000\}^5$ contains no convex $9$-gon, establishing $g^{(5)}(9) \ge 13$ and $h^{(5)}(9) \ge 13$ (hence $g^{(5)}(9) = h^{(5)}(9) = 13$ with Scheucher's upper bound).

## Exact verification metrics

| Witness | Points | Simplices nonzero | $\min \lvert\det\rvert$ | Barycentric certificates | $k$-subsets covered | Greedy cover size |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| `SPATIAL_TWELVE_POINTS` ($d=3, k=7$) | $12$ | $495 / 495$ | $120$ | $248$ | $792 / 792$ | $84$ |
| `SPATIAL_SIXTEEN_POINTS` ($d=3, k=8$) | $16$ | $1{,}820 / 1{,}820$ | $624{,}087$ | $1{,}148$ | $12{,}870 / 12{,}870$ | $263$ |
| `SPATIAL_NINETEEN_POINTS` ($d=3, k=9$) | $19$ | $3{,}876 / 3{,}876$ | $33{,}888$ | $3{,}331$ | $92{,}378 / 92{,}378$ | $385$ |
| `SPATIAL_TWENTY_POINTS` ($d=3, k=10$) | $20$ | $4{,}845 / 4{,}845$ | $33{,}888$ | $3{,}331$ | $184{,}756 / 184{,}756$ | $385$ |
| `FOUR_DIM_TWELVE_POINTS` ($d=4, k=8$) | $12$ | $792 / 792$ | $822{,}703{,}309{,}656{,}664{,}389$ | $251$ | $495 / 495$ | $64$ |
| `FIVE_DIM_TWELVE_POINTS` ($d=5, k=9$) | $12$ | $924 / 924$ | $462{,}936{,}000$ | $156$ | $220 / 220$ | $41$ |

## Running the verifier and tests

Run from the repository root:

```bash
python3 -B experiments/higher-dim-erdos-szekeres/verify_higher_dim_erdos_szekeres.py
python3 -B -m unittest discover -s experiments/higher-dim-erdos-szekeres -v
python3 -O -B -m unittest discover -s experiments/higher-dim-erdos-szekeres -v
python3 -B tools/check_records.py
```
