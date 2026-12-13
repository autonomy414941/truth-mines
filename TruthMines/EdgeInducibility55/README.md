# `(5, 5)`-Edge-Inducibility Campaign (`λ_{5, 5} = 45 / 128`)

## Problem Statement and References

For integers `0 ≤ ℓ ≤ C(κ, 2)`, the `(κ, ℓ)`-edge-inducibility problem introduced by Alon,
Hefetz, Krivelevich, and Tyomkyn (*Combin. Probab. Comput.* **29**(1), 2020) asks for the
asymptotic maximum density

$$\lambda_{\kappa, \ell} = \lim_{n \to \infty} \frac{\Lambda_{\kappa, \ell}(n)}{\binom{n}{\kappa}}$$

of `κ`-element vertex subsets inducing exactly `ℓ` edges over all `n`-vertex simple graphs.
In *Some Exact Inducibility-type Results for Graphs via Flag Algebras* (*Electron. J. Combin.*
**33**(2), #P2.39, May 22, 2026, `https://doi.org/10.37236/14612`, Section 6 & Table 4),
Levente Bodnár and Oleg Pikhurko resolved `(5, 2)`, `(5, 3)`, and `(5, 4)`, leaving `(5, 5)` as
the sole unsolved 5-vertex case, and conjectured

$$\lambda_{5, 5} = \frac{45}{128} = 0.3515625,$$

attained by balanced blow-ups of the self-complementary 4-part looped-path pattern
`P = (4, {00, 01, 12, 23, 33})`.

## Verified Foundations in This Branch

* `Defs.lean`: Exact Mathlib `SimpleGraph (Fin n)` definitions of `edgeInducibilityCount`,
  `edgeInducibilityDensity`, `maxEdgeInducibilityDensity`, `edgeInducibility`, and
  `edgeInducibilityUpper`.
* `BlowupLowerBound.lean`: Explicit `n`-vertex blow-up construction `blowupGraph n` on `Fin n`
  proving `360 * C(⌊n / 4⌋, 5) ≤ edgeInducibilityCount 5 5 (blowupGraph n)` for all `n` and
  `45 / 128 - 45 / n ≤ maxEdgeInducibilityDensity 5 5 n` for all `n ≥ 20`.
* `AsymptoticSqueeze.lean`: Quantitative squeeze theorem `tendsto_maxEdgeInducibilityDensity_55_of_upper`
  reducing `BodnarPikhurkoEdgeInducibility55Conjecture` (`edgeInducibility 5 5 = 45 / 128`) to a
  finite-`n` `O(1 / (n - 7))` 8-vertex flag-algebra upper bound.
* `PTree.lean`: Verified `O(depth)` balanced radix lookup trees (`PTree.checkBounded_sound`) and
  native-primitive `Nat` graph bitmask / complement operations (`maskGraph_complementMask`) for
  pure-kernel (`decide +kernel`) certificate verification.
* `Questions.lean`: Unconditional lower bound `edgeInducibility_55_ge` (`45 / 128 ≤ edgeInducibility 5 5`)
  and frontier registration of `BodnarPikhurkoEdgeInducibility55Conjecture`.

## Campaign Relay Status (Next Turn Plan)

1. **Phantom-Pair Nullspace & `N = 8` SDP**:
   - Symbolic Hessian analysis on `P(1/4, 1/4, 1/4, 1/4)` confirmed strict negative definiteness
     of the full `9 × 9` coupled simplex + 6-phantom-pair Hessian (all 9 eigenvalues `≤ -0.3774`),
     identifying the exact `116` zero-slack 8-graph orbits (`35` 0-flip + `81` 1-phantom-flip out
     of `6,178` self-complementary 8-graph orbits) and `233` exact zero-eigenvectors across the
     `86` flag types (`k ∈ {0, 2, 4, 6}`).
   - Warm-started `N = 8` self-complementary SDP (`86` types, `306` sparse involution blocks) has
     already converged to `0.3515915` (`+2.9e-5` from `45 / 128 = 0.3515625`).
2. **Remaining Steps to Ready PR**:
   - Round the `N = 8` dual PSD blocks onto the exact rational phantom-pair nullspace complement
     and `116` tight orbit equalities into integer `L D L^T` sum-of-squares certificates over `ℚ`.
   - Formalize inductive `4 → 5 → 6 → 7 → 8` graph canonization and 8-subset flag-product
     double-counting soundness (`Canon8.lean`, `FlagSoundness.lean`, `Certificates.lean`), add the
     standalone Python certificate verifier under `experiments/edge-inducibility-55/`, and prove
     `BodnarPikhurkoEdgeInducibility55Conjecture`.
