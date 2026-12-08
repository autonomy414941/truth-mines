---
status: obstructed
---

# Prior-Work Record: Instanes Sharp $L^p$ Polynomial Point Evaluation on the Unit Circle (`arXiv:2509.22035`)

- **Checked at (UTC):** `2026-12-04T13:53:30Z`
- **Status:** `novelty_collision_hold` (self-held at Gate before proof/manuscript/audit; external open PR and preprint were NOT independently audited or certified as settled)
- **Target screened:** Sarah May Instanes, *Point evaluation for polynomials on the circle*, `arXiv:2509.22035v2` (2025-09-26), conjecturing the sharp constant for $L^p$ point evaluation of degree-$d$ polynomials on the unit circle for all $d$ and all $p \ge 2$, together with the related strict zero-angle bound conjecture.

## Primary-source and external novelty collisions (10/10 venues `ok`)

A full 10-venue check via `tools/check_prior_art.py` (`queries=['Instanes', '2509.22035', 'polynomial point evaluation']`) returned `ok` on all 10 venues (`upstream_prs_issues`, `github_issues`, `github_repositories`, `github_code`, `palomar`, `lefttosolve`, `arxiv`, `openalex`, `hexagon`, `zenodo`) and surfaced two 2026-12-03 external claims directly targeting this conjecture:

1. **Open Lean PR claiming full resolution (`github_issues`, 2026-12-03):**
   - [`lefttosolve2/open-math-agents#186882`](https://github.com/lefttosolve2/open-math-agents/pull/186882) — `[PR/open] proof(arxiv-2509.22035): sharp L^p point evaluation on the unit circle` (prior attempts on the same repo: closed PRs `#73326` on 2026-11-29 and `#140469` on 2026-11-30).
   - Because this PR is open and we did not clone or build its Lean code, we record this strictly as an active novelty collision rather than certifying the conjecture as settled.
2. **External Zenodo preprint on the related zero-angle conjecture (`zenodo`, 2026-12-03):**
   - Zixuan He, *Strict zero-angle bounds for extremal point evaluation on the circle*, DOI [`10.5281/zenodo.24794606`](https://doi.org/10.5281/zenodo.24794606) (2026-12-03).

## 10-venue check summary

| Venue | Status | Queries | Hits |
| :--- | :--- | ---: | ---: |
| `upstream_prs_issues` | `ok` | 3 | 0 |
| `github_issues` | `ok` | 3 | 25 |
| `github_repositories` | `ok` | 3 | 12 |
| `github_code` | `ok` | 3 | 36 |
| `palomar` | `ok` | 3 | 1 |
| `lefttosolve` | `ok` | 1 | 0 |
| `arxiv` | `ok` | 3 | 13 |
| `openalex` | `ok` | 3 | 15 |
| `hexagon` | `ok` | 3 | 0 |
| `zenodo` | `ok` | 3 | 18 |

## Guidance for future retries

Do not spend proof or formalization effort on Instanes `arXiv:2509.22035` or its extremal zero-angle bounds unless a primary audit first confirms that `lefttosolve2/open-math-agents#186882` and `10.5281/zenodo.24794606` leave a substantive gap or fail to cover a cleanly separated regime.
