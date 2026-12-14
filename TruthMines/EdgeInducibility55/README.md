# Proof of the Bodnár–Pikhurko `(5, 5)`-Edge-Inducibility Conjecture (`λ_{5, 5} = 45 / 128`)

## Problem Statement and References

For integers `0 ≤ ℓ ≤ C(κ, 2)`, the `(κ, ℓ)`-edge-inducibility problem introduced by Alon,
Hefetz, Krivelevich, and Tyomkyn (*Combin. Probab. Comput.* **29**(1), 2020, 92–109) asks for the
asymptotic maximum density

$$\lambda_{\kappa, \ell} = \lim_{n \to \infty} \frac{\Lambda_{\kappa, \ell}(n)}{\binom{n}{\kappa}}$$

of `κ`-element vertex subsets inducing exactly `ℓ` edges over all `n`-vertex simple graphs.
In *Some Exact Inducibility-type Results for Graphs via Flag Algebras* (*Electron. J. Combin.*
**33**(2), #P2.39, May 22, 2026, `https://doi.org/10.37236/14612`, Section 6 & Table 4),
Levente Bodnár and Oleg Pikhurko resolved `(5, 2)`, `(5, 3)`, and `(5, 4)`, leaving `(5, 5)` as
the sole open 5-vertex case, and conjectured

$$\lambda_{5, 5} = \frac{45}{128} = 0.3515625,$$

attained by balanced blow-ups of the self-complementary 4-part looped-path pattern
`P = (4, {00, 01, 12, 23, 33})`.

## Module Architecture (100% Pure-Kernel Lean 4 Proof)

* `Defs.lean`: Mathlib `SimpleGraph (Fin n)` definitions of `edgeInducibilityCount`,
  `edgeInducibilityDensity`, `maxEdgeInducibilityDensity`, `edgeInducibility`, and
  `edgeInducibilityUpper`.
* `BlowupLowerBound.lean`: Balanced 4-part blow-up `blowupGraph n` on `Fin n` proving
  `45 / 128 - 45 / n ≤ maxEdgeInducibilityDensity 5 5 n` for all `n ≥ 20`.
* `AsymptoticSqueeze.lean`: Quantitative squeeze theorem `tendsto_maxEdgeInducibilityDensity_55_of_upper`
  combining the blow-up lower bound with any `45 / 128 + C / (n - 7)` upper bound.
* `PTree.lean`: Balanced radix lookup trees (`PTree`) and bitmask graph/complement primitives for
  pure-kernel (`decide +kernel`) evaluation without `native_decide`.
* `Canon8Soundness.lean`, `Canon8Data*.lean`, `Canon8CertData.lean`: Inductive `4 → 5 → 6 → 7 → 8`
  graph canonization soundness and kernel-checked isomorphism/orbit witness tables covering all
  `12,346` canonical 8-vertex graphs and `6,178` complement-reduced orbits.
* `DoubleCounting.lean`, `PackedSOS.lean`, `FlagEval.lean`, `FlagSoundness.lean`: Exact 8-subset
  `(5, 5)` double-counting, Kronecker-packed `ℕ`-polynomial sum-of-squares verification, and
  ordered/unordered 8-flag quadratic form soundness with explicit `O(1 / (n - 7))` diagonal error.
* `SOSCertTypes0..3.lean`, `SOSCertData.lean`, `OrbitCheck0..7.lean`, `OrbitCheckAll.lean`:
  Exact integer sum-of-squares flag-algebra certificate across `k ∈ {0, 2, 4, 6}` and kernel-checked
  inequalities across all `6,178` 8-vertex orbits.
* `Questions.lean`: Frontier registration and unconditional resolution of
  `BodnarPikhurkoEdgeInducibility55Conjecture` (`bodnarPikhurkoEdgeInducibility55Conjecture`,
  `edgeInducibility_55_eq`, and `edgeInducibilityUpper_55_eq`).
