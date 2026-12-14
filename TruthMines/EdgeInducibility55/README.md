# `(5, 5)`-Edge-Inducibility Foundations and Order-8 Flag-Algebra Reduction

## Problem Statement and References

For integers `0 ≤ ℓ ≤ C(κ, 2)`, the `(κ, ℓ)`-edge-inducibility problem introduced by Alon,
Hefetz, Krivelevich, and Tyomkyn (*Combin. Probab. Comput.* **29**(1), 2020, 92–109) asks for the
asymptotic maximum density

$$\lambda_{\kappa, \ell} = \lim_{n \to \infty} \frac{\Lambda_{\kappa, \ell}(n)}{\binom{n}{\kappa}}$$

of `κ`-element vertex subsets inducing exactly `ℓ` edges over all `n`-vertex simple graphs.
In *Some Exact Inducibility-type Results for Graphs via Flag Algebras* (*Electron. J. Combin.*
**33**(2), #P2.39, May 22, 2026, `https://doi.org/10.37236/14612`, Section 6 & Table 4),
Levente Bodnár and Oleg Pikhurko conjectured $\lambda_{5, 5} = 45 / 128 = 0.3515625$ from the
balanced 4-part looped-path blow-up `P = (4, {00, 01, 12, 23, 33})`.

## Archived Lean 4 Modules and Order-8 Dual Gap Finding

* `Defs.lean`, `BlowupLowerBound.lean`, `AsymptoticSqueeze.lean`: Unconditional blow-up lower bound
  `45 / 128 - 45 / n ≤ maxEdgeInducibilityDensity 5 5 n` (`n ≥ 20`) and quantitative asymptotic
  squeeze bridge (`0 sorry`).
* `PTree.lean`, `Canon8Soundness.lean`, `DoubleCounting.lean`, `PackedSOS.lean`, `FlagEval.lean`,
  `FlagSoundness.lean`: Inductive `4 → 5 → 6 → 7 → 8` graph canonization soundness and order-8
  flag-algebra sum-of-squares reduction (`tendsto_maxEdgeInducibilityDensity_55_of_cert`, `0 sorry`).
* **Order-8 SDP Dual Gap**: Primal-dual interior-point cutting-plane verification across all
  `6,178` complement-paired 8-vertex orbits (`12,346` unlabeled 8-vertex graphs, `74` flag types,
  mandatory `233`-codimension 0/1-flip perpendicular subspace) established an intrinsic order-8
  dual gap $\lambda_{5, 5}^{(N=8)} - 45 / 128 \approx +1.877 \times 10^{-9} > 0$, explaining why
  order-8 floating-point SDP matrices cannot be rounded to an exact rational proof of `45 / 128`
  (`N ≥ 9` is required).
