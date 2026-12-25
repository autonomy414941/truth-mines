# Cubic Order of Symmetry Breaking in Newton's Problem of Least Resistance

In Newton's problem of least resistance on the unit disk `disk ⊆ ℂ` for concave bodies
of maximum height `M > 0`, the advantage of unrestricted admissible shapes over the
best body of revolution (`radialMinimum M - minimum M`) is strictly of cubic order
`Θ(M³)` as `M → 0`.

## Main Theorems

Statements live in [`Statement.lean`](Statement.lean) and machine-checked proofs in
[`Solution.lean`](Solution.lean) (namespace `TruthMines.Results.NewtonResistance`):

- **`lower_bound`** (`Claim.lower_bound`): every admissible concave height function `u`
  of height `M ≤ 1 / 10000` satisfies
  `π (1 - M + M²/2 - 10 M³) ≤ resistance u`.
- **`short_body_bounds`** (`Claim.short_body_bounds`): for every `0 < M ≤ 10⁻⁹`,
  `π (1 - M + M²/2 - 10 M³) ≤ minimum M`,
  `minimum M + π M³ / 10⁸ ≤ radialMinimum M`, and
  `radialMinimum M ≤ π (1 - M + M²/2)`.
- **`cubic_symmetry_gap`** (`Claim.cubic_symmetry_gap`): for every `0 < M ≤ 10⁻⁹`,
  `π M³ / 10⁸ ≤ radialMinimum M - minimum M ≤ 10 π M³`.

## Context and Proof Overview

Brock, Ferone, and Kawohl (1996) established that radial symmetry breaks strictly in
Newton's problem; Wachsmuth ([arXiv:2511.09177](https://arxiv.org/abs/2511.09177), §1)
reviews the concave height formulation and open optimal-shape problem.

- **Unrestricted lower bound** (`Calibration.lean`, `InteriorDeficit.lean`,
  `RimTaylor.lean`, `RimIntegral.lean`, `RimGain.lean`, `LowerBound.lean`): a global
  calibration for arbitrary concave profiles yields the uniform `π(1 - M + M²/2 - 10 M³)`
  lower bound.
- **Radial lower bound and asymmetric competitor** (`RadialBound.lean`,
  `RadialPrice.lean`, `Competitor.lean`, `AdmissibleTrial.lean`, `TrialSaving.lean`,
  `Infima.lean`): comparing a radial dual estimate with explicit angular perturbations
  produces the `π M³ / 10⁸` symmetry-breaking gain.
