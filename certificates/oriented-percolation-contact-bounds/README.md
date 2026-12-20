# Lower bounds for the 1D contact process and 2D oriented percolation

## Theorems

For the nearest-neighbor contact process on $\mathbb{Z}$ with recovery rate $1$ and infection rate $\lambda$ per occupied neighbor, and for independent oriented bond and site percolation on $\mathbb{Z}^2$ with two forward neighbors, the following strict lower bounds hold:

| Model | Critical parameter | Certified lower bound | Rooted window | States checked |
| --- | --- | ---: | ---: | ---: |
| 1D contact process | $\lambda_c$ | $159/100 = 1.59$ | $33$ | $4{,}294{,}967{,}296$ |
| 2D oriented bond percolation | $p_c^{\mathrm{bond}}$ | $5247/8192 = 0.6405029296875$ | $32$ | $2{,}147{,}483{,}648$ |
| 2D oriented site percolation | $p_c^{\mathrm{site}}$ | $1751/2500 = 0.7004$ | $31$ | $15{,}346{,}786$ |

## Proof reduction

See [right-edge.md](right-edge.md) for the domination and extinction proof and [finite-computation.md](finite-computation.md) for the finite integer inequalities and certificate formats:

1. **Right-edge domination.** In each model, filling every site at distance $\ge L$ behind the right edge produces a finite-state Markov chain whose right edge stochastically dominates the original process. A bounded integer potential $h$ with strictly negative drift across all states implies negative asymptotic speed and hence extinction.
2. **Contact process (`dotmax.cpp`, `contact_verify.py`, `certificates/contact.npz`).** Uses a rank-56 factored potential $U V^T$ plus a 14-bit head correction $f$ across all $2^{32}$ window states. Exact signed 64-bit arithmetic (with explicit overflow bounds) certifies maximum drift numerator $-66{,}133{,}412{,}266$ over denominator $50{,}000{,}000{,}000{,}000$.
3. **Oriented site percolation (`site_transfer.cpp`, `certificate.py`, `site_verify.py`, `certificates/site.npz`).** Identifies width-31 rooted words having identical child availability masks, collapsing $2^{30}$ states to $15{,}346{,}786$ exact classes. Exact upward-rounded integer transfer certifies maximum drift numerator $-61{,}266$ over denominator $10^9$.
4. **Oriented bond percolation (`bond_edge_verify.cpp`, `npz_to_raw.py`, `certificates/bond.npz`).** Expands the rank-48 factors directly in memory (with 4,106 arbitrary-precision Python integer cross-check samples: 10 corner states plus 4,096 random states) and applies three exact upward-rounded scaled integer upper-transfer steps across all $2^{31}$ states (`max_diff`: $+3921 \to +587 \to -119$ over scale $10^6$, keeping 6 additional fractional bits). Requires $\approx 25$ GiB RAM (`tier = "heavy"`).

## Verification

Requires a C++20 compiler with OpenMP and 128-bit integers, Python 3, and NumPy. All three claims are marked `tier = "heavy"` (site percolation uses ~4.1 GiB RAM and ~2.7 min combined, contact process scans $2^{32}$ states in ~10 min combined, and oriented bond percolation requires ~24.3 GiB RAM):

```sh
python3 -E -B -O tools/verify_certificates.py certificates/oriented-percolation-contact-bounds --tier all
```

## Files

- `contact_verify.py`, `dotmax.cpp`, `certificates/contact.npz` — contact process $\lambda_c > 1.59$ verifier and certificate.
- `site_verify.py`, `site_transfer.cpp`, `certificate.py`, `certificates/site.npz` — oriented site percolation $p_c > 0.7004$ verifier and certificate.
- `bond_edge_verify.cpp`, `npz_to_raw.py`, `certificates/bond.npz` — oriented bond percolation $p_c > 5247/8192$ verifier and certificate.
- `right-edge.md`, `finite-computation.md` — domination proof and finite-computation specification.
- `manifest.toml` — certificate manifest (`schema_version = 1`).
