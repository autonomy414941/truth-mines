## Prior-art check

- Checked at (UTC): `2026-12-07T10:27:47Z`
- Overall status: `hits_found` (zero hits does not prove novelty; also verify domain databases and re-check before publication)
- Terms: queries=['Graham pebbling Lemke', 'Lemke graph pebbling number'], declarations=[], constants=[]
- Results kept per query and venue: `8` (a venue can hold more than it shows here)

| Venue | Status | Queries | Hits | Notes |
| :--- | :--- | ---: | ---: | :--- |
| `upstream_prs_issues` | `ok` | 2 | 0 |  |
| `github_issues` | `ok` | 2 | 1 |  |
| `github_repositories` | `ok` | 2 | 0 |  |
| `github_code` | `ok` | 2 | 0 |  |
| `palomar` | `ok` | 2 | 0 |  |
| `lefttosolve` | `ok` | 1 | 0 |  |
| `arxiv` | `ok` | 2 | 0 |  |
| `openalex` | `ok` | 2 | 0 |  |
| `hexagon` | `ok` | 2 | 0 |  |
| `zenodo` | `ok` | 2 | 3 |  |
| `isitsolved` | `ok` | 2 | 0 |  |
| `live_miners` | `ok` | 6 | 0 |  |

### Matched external items

- `github_issues` (2026-11-17): [elder-plinius/v3r1t4s#1127 [PR/open] [bank] Graham's pebbling conjecture on the Lemke square](https://github.com/elder-plinius/V3R1T4S/pull/1127) — comments=0
- `zenodo` (2026-12-03): [64 ≤ π(L₁ □ L₁) ≤ 78 in Lean 4: An Upper Bound for the Lemke Square and Exact t-Pebbling Thresholds of the Lemke Graph](https://doi.org/10.5281/zenodo.24765088) — Uyar, Ali
- `zenodo` (2026-11-30): [The pebbling number of the Lemke square is at most 94](https://doi.org/10.5281/zenodo.24687850) — Nobles, Landon Hugh
- `zenodo` (2026-11-28): [The 2-Pebbling Property, Sharp t-Pebbling Numbers, and Graham's Conjecture for Split Graphs](https://doi.org/10.5281/zenodo.24641968) — Eriksson, Lluis

## Primary-source comparison

Kenter, Skipper and Wilson denote the original Lemke graph by $L$. Their Table 3 reports 85 for its square. The paper identifies its integer optimizer as floating point. [Full text and Table 3](https://arxiv.org/html/1905.08683v1)

Pulaj, Wood and Yerger prove in Theorem 1 that the conjectured bound holds on every product of eight-vertex Lemke graphs for placements supported on at most four vertices. The theorem here covers placements of arbitrary support on the original Lemke square. [Theorem 1](https://arxiv.org/html/2411.19314v1)

Ali Uyar's deposit is dated December 3, 2026. The first theorem certifies 78 for the full square in Lean. The supplementary integer certificates give 64 at 27 labelled roots, comprising seven of the 21 representatives. Root $(2,2)$ in one-based coordinates is the only root above 76 in that table. The paper combines rooted core weights with inter-fiber transfers, path and meeting packets, and case splits. Our certificate reuses selected weight vectors as input data and verifies them internally. Its new inequalities charge simultaneous net imports and exports by multiple fibers through a common hub. [Deposit](https://doi.org/10.5281/zenodo.24765088) · [Inspected source and root certificates](https://github.com/aliuyar1234/verified-combinatorics/tree/53f9cc7a50b6ce0a482190250e4e9317190caa9e/34-graham-pebbling)

The open V3R1T4S problem-bank item identifies 75 as its target for a partial upper-bound result. The strongest all-root certificate found in the two searches was Uyar's. [Problem-bank discussion](https://github.com/elder-plinius/V3R1T4S/pull/1127)

## Opening search

The report at the top of this file is the final search.

## Prior-art check

- Checked at (UTC): `2026-12-07T09:29:28Z`
- Overall status: `hits_found` (zero hits does not prove novelty; also verify domain databases and re-check before publication)
- Terms: queries=['Graham pebbling Lemke', 'Lemke graph pebbling number'], declarations=[], constants=[]
- Results kept per query and venue: `8` (a venue can hold more than it shows here)

| Venue | Status | Queries | Hits | Notes |
| :--- | :--- | ---: | ---: | :--- |
| `upstream_prs_issues` | `ok` | 2 | 0 |  |
| `github_issues` | `ok` | 2 | 1 |  |
| `github_repositories` | `ok` | 2 | 0 |  |
| `github_code` | `ok` | 2 | 0 |  |
| `palomar` | `ok` | 2 | 0 |  |
| `lefttosolve` | `ok` | 1 | 0 |  |
| `arxiv` | `ok` | 2 | 0 |  |
| `openalex` | `ok` | 2 | 0 |  |
| `hexagon` | `ok` | 2 | 0 |  |
| `zenodo` | `ok` | 2 | 3 |  |
| `isitsolved` | `ok` | 2 | 0 |  |
| `live_miners` | `ok` | 6 | 0 |  |

### Matched external items

- `github_issues` (2026-11-17): [elder-plinius/v3r1t4s#1127 [PR/open] [bank] Graham's pebbling conjecture on the Lemke square](https://github.com/elder-plinius/V3R1T4S/pull/1127) — comments=0
- `zenodo` (2026-12-03): [64 ≤ π(L₁ □ L₁) ≤ 78 in Lean 4: An Upper Bound for the Lemke Square and Exact t-Pebbling Thresholds of the Lemke Graph](https://doi.org/10.5281/zenodo.24765088) — Uyar, Ali
- `zenodo` (2026-11-30): [The pebbling number of the Lemke square is at most 94](https://doi.org/10.5281/zenodo.24687850) — Nobles, Landon Hugh
- `zenodo` (2026-11-28): [The 2-Pebbling Property, Sharp t-Pebbling Numbers, and Graham's Conjecture for Split Graphs](https://doi.org/10.5281/zenodo.24641968) — Eriksson, Lluis
