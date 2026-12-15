# Finite-block upper bounds for cubic-lattice site percolation

Independent integer-arithmetic verification proving $p_c^{\mathrm{site}}(\mathbb{Z}^3) < 0.43650$
starting from Ashton's upper bound $0.44270$ (DOI `10.5281/zenodo.23489793`).

## Contents

- `block_coupling.cpp`: C++20 exact $3 \times 3 \times 3$ block enumeration and
  128-bit integer verification of stochastic domination across all 3,066 entry
  laws and 7,579 nontrivial increasing events on the five exit faces.
- `verify.py`: Exact rational (`fractions.Fraction`) dyadic enclosure generator
  feeding lower-rounded state weights ($2^{-60}$) and upper-rounded comparison
  weights ($2^{-52}$) to `block_coupling exact`.
- `manifest.toml`: Declarative certificate manifest for the nine-link chain
  from $0.44280$ down to $0.43650$ and two negative controls.

## Verification

Run via the repository certificate harness:

```sh
python3 -E -B -O tools/verify_certificates.py certificates/percolation-z3-upper --tier all
```

Each $3 \times 3 \times 3$ exact enumeration enumerates all $2^{27}$ site
configurations (~43–67 s per link, ~1.05 GiB RAM). Because the full nine-link
chain plus two negative controls takes ~584 s total, the claim is assigned
`tier = "heavy"`.
