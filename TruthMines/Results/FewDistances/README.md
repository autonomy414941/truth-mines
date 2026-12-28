# Few-Distance Sets in Real Normed Spaces

This package collects the machine-checked bounds on finite few-distance sets in real normed spaces related to Swanepoel's conjecture (Discrete Math. 197–198 (1999), Conjecture 1, [arXiv:0712.0953](https://arxiv.org/abs/0712.0953)).

The top-level specification and proofs live in [Statement.lean](Statement.lean) and [Solution.lean](Solution.lean), covering seven headline claims:

- **`Claim.few_distances_bound`** ([Main.lean](Main.lean)): for any finite set `S` in a finite-dimensional real normed space with at most `k ≥ 1` positive pairwise distances (`distances S`, defined in [Statement.lean](Statement.lean)), `#S ≤ (1 + 4 * (k + 1) ^ 8) ^ (((12 * k).sqrt + 1) * Module.finrank ℝ E)`.
- **`Claim.two_distance_finset_ratio_above_two_le_thirty`** and **`Claim.six_class_finset_le_twenty_six`** ([FiniteRatio/README.md](FiniteRatio/README.md), [FiniteRatio/Assembly.lean](FiniteRatio/Assembly.lean)): in any real 3-dimensional normed space, a finite two-distance set with `0 < short` and `2 * short < long` has at most 30 points, and at most 26 points when partitioned into six nonempty short-distance classes.
- **`Claim.three_dimensional_two_distances_large_ratio_25_finset`** ([LargeRatio/README.md](LargeRatio/README.md), [LargeRatio/Main.lean](LargeRatio/Main.lean)): uniform existence of `R₀ > 3` such that any finite two-distance set in a real 3-dimensional normed space with `0 < short` and `R₀ * short < long` has at most 25 points.
- **`Claim.two_distance_finset_ratio_above_two_le_twenty_six`** ([SharpThree/README.md](SharpThree/README.md), [SharpThree/Main.lean](SharpThree/Main.lean)): 26-point upper bound in any real 3-dimensional normed space for finite two-distance sets with `0 < short` and `2 * short < long`.
- **`Claim.threeDistance64`** and **`Claim.grid64_witness`** ([ThreeDistance64/README.md](ThreeDistance64/README.md), [ThreeDistance64/MainThreeDistance64.lean](ThreeDistance64/MainThreeDistance64.lean), [ThreeDistance64/SharpGrid.lean](ThreeDistance64/SharpGrid.lean)): every finite three-distance set in a real 3-dimensional normed space has at most 64 points (with `ThreeDistance64Statement` retained verbatim in [ThreeDistance64/Questions.lean](ThreeDistance64/Questions.lean)), and the maximum norm on `Fin 3 → ℝ` attains 64 with distances in `{1, 2, 3}`.

## Subpackages

- [FiniteRatio/](FiniteRatio/README.md) — 30-point finite-ratio bound and six-class 26-point bound in dimension three.
- [LargeRatio/](LargeRatio/README.md) — uniform 25-point bound at large distance ratio in dimension three.
- [SharpThree/](SharpThree/README.md) — 26-point upper bound above ratio two in dimension three.
- [ThreeDistance64/](ThreeDistance64/README.md) — sharp 64-point bound for three distances in dimension three (with [Proof.md](ThreeDistance64/Proof.md), [ProofAlternatives.md](ThreeDistance64/ProofAlternatives.md), and [Questions.lean](ThreeDistance64/Questions.lean)).

## Verification

Build the unified entrypoint with:

```sh
lake build TruthMines.Results.FewDistances.Solution TruthMines.Results.FewDistances.ThreeDistance64.Questions
```
