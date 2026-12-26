# Rectilinear Crossing Number of `K_n`: Improved Upper Bounds for `n ∈ {70, 74, 78, 85, 94, 96, 98}`

This package establishes seven pure-kernel Lean 4 upper-bound improvements on the rectilinear
crossing number $\overline{\mathrm{cr}}(K_n)$ (OEIS [A014540](https://oeis.org/A014540)), defined
directly over `Mathlib`'s planar convex hull (`convexHull ℝ`) as the minimum number of 4-element
subsets in convex position across all $n$-point general-position subsets $S \subset \mathbb{R}^2$.

## Summary of Results

| Order $n$ | Best Known Lower Bound | Previous Best Upper Bound | New Upper Bound (Lean 4) | Improvement | Theorem |
| --- | --- | --- | --- | --- | --- |
| $70$ | $338,913$ | $339,237$ | **$339,235$** | **$-2$** | `rectilinearCrossing_K70_le_339235` |
| $74$ | $425,980$ | $426,381$ | **$426,372$** | **$-9$** | `rectilinearCrossing_K74_le_426372` |
| $78$ | $528,738$ | $529,258$ | **$529,257$** | **$-1$** | `rectilinearCrossing_K78_le_529257` |
| $85$ | $752,217$ | $752,965$ | **$752,963$** | **$-2$** | `rectilinearCrossing_K85_le_752963` |
| $94$ | $1,135,377$ | $1,136,563$ | **$1,136,549$** | **$-14$** | `rectilinearCrossing_K94_le_1136549` |
| $96$ | $1,237,263$ | $1,238,548$ | **$1,238,547$** | **$-1$** | `rectilinearCrossing_K96_le_1238547` |
| $98$ | $1,346,029$ | $1,347,493$ | **$1,347,486$** | **$-7$** | `rectilinearCrossing_K98_le_1347486` |

### Prior-Art Baselines

- **$n = 70$**: Lower bound $338,913$ by Ábrego, Cetina, Fernández-Merchant, Leaños, and Salazar (*Discrete Comput. Geom.* 48, 2012, 192–215); upper bounds $339,254$ ([Fabila-Monroy & López, *JGAA* 18, 2014, 393–399](https://arxiv.org/abs/1403.1288)), $339,252$ ([Aichholzer's rectilinear crossing table](http://www.ist.tugraz.at/staff/aichholzer/crossings.html), 2015-05-26), $339,238$ (Chappell, `rcn-records`, 2026-08-04), and $339,237$ ([Leaps in Bounds `rectilinear-crossing-70`](https://leapsinbounds.org/constants/rectilinear-crossing-70/), [certificate `rectilinear-crossing-70-upper-339237.yml`](https://github.com/daniel-munro/leaps-in-bounds/blob/main/certificates/rectilinear-crossing/rectilinear-crossing-70-upper-339237.yml), 2026-12-07).
- **$n = 74$**: Lower bound $425,980$ (Ábrego et al., 2012); upper bounds $426,419$ ([Fabila-Monroy & López, 2014](https://arxiv.org/abs/1403.1288)), $426,398$ ([Aichholzer](http://www.ist.tugraz.at/staff/aichholzer/crossings.html), 2015-05-26), $426,382$ (Chappell, `rcn-records`, 2026-08-04), and $426,381$ ([Leaps in Bounds `rectilinear-crossing-74`](https://leapsinbounds.org/constants/rectilinear-crossing-74/), [certificate `rectilinear-crossing-74-upper-426381.yml`](https://github.com/daniel-munro/leaps-in-bounds/blob/main/certificates/rectilinear-crossing/rectilinear-crossing-74-upper-426381.yml), 2026-12-07).
- **$n = 78$**: Lower bound $528,738$ (Ábrego et al., 2012); upper bounds $529,291$ ([Fabila-Monroy & López, 2014](https://arxiv.org/abs/1403.1288)), $529,278$ ([Aichholzer](http://www.ist.tugraz.at/staff/aichholzer/crossings.html), 2015-05-26), $529,260$ (Chappell, 2026-08-04), and $529,258$ ([Leaps in Bounds `rectilinear-crossing-78`](https://leapsinbounds.org/constants/rectilinear-crossing-78/), [certificate `rectilinear-crossing-78-upper-529258.yml`](https://github.com/daniel-munro/leaps-in-bounds/blob/main/certificates/rectilinear-crossing/rectilinear-crossing-78-upper-529258.yml), 2026-12-07).
- **$n = 85$**: Lower bound $752,217$ (Ábrego et al., 2012); upper bounds $753,013$ ([Fabila-Monroy & López, 2014](https://arxiv.org/abs/1403.1288)), $752,971$ ([Aichholzer](http://www.ist.tugraz.at/staff/aichholzer/crossings.html), 2015-05-26), $752,967$ (Leaps in Bounds, 2026-12-04), and $752,965$ ([Leaps in Bounds `rectilinear-crossing-85`](https://leapsinbounds.org/constants/rectilinear-crossing-85/), [certificate](https://github.com/daniel-munro/leaps-in-bounds/tree/main/certificates/rectilinear-crossing), 2026-12-11).
- **$n = 94$**: Lower bound $1,135,377$ (Ábrego et al., 2012); upper bounds $1,136,655$ ([Fabila-Monroy & López, 2014](https://arxiv.org/abs/1403.1288)), $1,136,586$ ([Aichholzer](http://www.ist.tugraz.at/staff/aichholzer/crossings.html), 2015-05-26), $1,136,571$ (Chappell, 2026-08-04), $1,136,568$ (Leaps in Bounds, 2026-12-04), and $1,136,563$ ([Leaps in Bounds `rectilinear-crossing-94`](https://leapsinbounds.org/constants/rectilinear-crossing-94/), [certificate](https://github.com/daniel-munro/leaps-in-bounds/tree/main/certificates/rectilinear-crossing), 2026-12-11).
- **$n = 96$**: Lower bound $1,237,263$ (Ábrego et al., 2012); upper bounds $1,238,918$ ([Fabila-Monroy & López, 2014](https://arxiv.org/abs/1403.1288)), $1,238,662$ ([Aichholzer](http://www.ist.tugraz.at/staff/aichholzer/crossings.html), 2015-05-26), $1,238,567$ (Chappell, 2026-08-04), $1,238,552$ (Leaps in Bounds, 2026-12-07), and $1,238,548$ ([Leaps in Bounds `rectilinear-crossing-96`](https://leapsinbounds.org/constants/rectilinear-crossing-96/), [certificate `rectilinear-crossing-96-upper-1238548.yml`](https://github.com/daniel-munro/leaps-in-bounds/blob/main/certificates/rectilinear-crossing/rectilinear-crossing-96-upper-1238548.yml), 2026-12-08).
- **$n = 98$**: Lower bound $1,346,029$ (Ábrego et al., 2012); upper bounds $1,348,070$ ([Fabila-Monroy & López, 2014](https://arxiv.org/abs/1403.1288)), $1,347,559$ ([Aichholzer](http://www.ist.tugraz.at/staff/aichholzer/crossings.html), 2015-05-26), $1,347,501$ (Chappell, 2026-08-04), and $1,347,493$ ([Leaps in Bounds `rectilinear-crossing-98`](https://leapsinbounds.org/constants/rectilinear-crossing-98/), [certificate `rectilinear-crossing-98-upper-1347493.yml`](https://github.com/daniel-munro/leaps-in-bounds/blob/main/certificates/rectilinear-crossing/rectilinear-crossing-98-upper-1347493.yml), 2026-12-07).

## Architecture

- `PlanarCrossingFoundations.lean`: Defines planar general position (`GeneralPosition`), 4-point convex position (`InConvexPosition` via `convexHull ℝ`), and `rectilinearCrossingCount`, and proves the exact pairwise imbalance identity $8\,\overline{\mathrm{cr}}(S) = \sum_{(p,q) \in \mathrm{offDiag}(S)} D(S,p,q)^2 - n(n-1)(n-2)$ (`eight_mul_cr_eq_sum_imbalance_sq`).
- `AngularSweepCertificate.lean`: Formalizes an $O(n^2 \log n)$ pure-kernel `Nat` angular-sweep and binary radix-tree (`PTree`) certificate verifier `verifyNatSweepCert` and proves its soundness theorem `rectCrossingUpperBound_of_natSweepCert` without `native_decide`.
- `WitnessK70.lean`, `WitnessK74.lean`, `WitnessK78.lean`, `WitnessK85.lean`, `WitnessK94.lean`, `WitnessK96.lean`, `WitnessK98.lean`: Explicit non-negative integer-coordinate point sets and pure-kernel `decide` proofs of `rectilinearCrossing_K70_le_339235`, `rectilinearCrossing_K74_le_426372`, `rectilinearCrossing_K78_le_529257`, `rectilinearCrossing_K85_le_752963`, `rectilinearCrossing_K94_le_1136549`, `rectilinearCrossing_K96_le_1238547`, and `rectilinearCrossing_K98_le_1347486`.
- `Statement.lean` and `Solution.lean`: Exports the seven improved upper-bound theorems and registers the corresponding open optimality lower-bound questions (`@[open_question, search_keys ...]`).

## Verification

```bash
lake build TruthMines.Results.RectilinearCrossingNumber.Questions
python3 tools/verify_lean.py --compiled TruthMines/Results/RectilinearCrossingNumber/*.lean
```
