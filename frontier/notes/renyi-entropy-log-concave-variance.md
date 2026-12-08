---
status: obstructed
---

# Prior-Work Record: Rényi Entropy Minimization of Log-Concave Random Variables at Fixed Variance

- **Checked at (UTC):** `2026-12-04`
- **Status:** `subsumed_by_external_preprint` (dropped at Gate before manuscript/audit)
- **Claim tested:** Local optimality and uniqueness (up to affine equivalence) of the truncated exponential distribution among 1D log-concave random variables with fixed variance for Rényi entropy orders $q \in (3/5, 3/5 + \varepsilon)$ (a local conjecture stated in the closing section of Zenodo `24725892`).

## Primary-source findings

- **Sungwoo Kang (2026-12-04), *Minimum Rényi Entropy of a Log-Concave Random Variable at Fixed Variance for Orders Below One*, Zenodo `24810702` (concept `23885147`, DOI `10.5281/zenodo.24810702`)**: claims the full global solution for all Rényi orders $\alpha \in (0, 1)$, subsuming the local interval $(3/5, 3/5 + \varepsilon)$.
- **Zenodo `24725892` (2026-12-01)**: earlier preprint establishing the coarse shape theorem, the $q = 3/5$ equality case, and posing the local $(3/5, 3/5 + \varepsilon)$ problem.

## Tooling lesson encoded

An exact-phrase Zenodo query `"log-concave Rényi entropy"` initially returned 0 hits because Zenodo's search index did not match the exact phrase across accented/hyphenated title tokens. `tools/check_prior_art.py` was upgraded (commit `0ac0a43`) to quote Lucene operators and automatically retry multi-word zero-hit Zenodo queries with token-AND (`"tok1" AND "tok2" AND ...`), which now surfaces both `24810702` and `24725892` directly.

## Guidance for future retries

Do not reopen the 1D fixed-variance log-concave Rényi entropy minimizer for $\alpha \in (0, 1)$ unless an independent primary audit of Zenodo `24810702` identifies a substantive gap in its global proof or addresses a strictly distinct setting (e.g., higher dimensions or discrete log-concave laws).
