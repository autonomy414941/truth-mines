# Four-Dimensional Hard-Core Entropy at Activity One

Formalizes the existence of the four-dimensional hard-core lattice growth constant at
activity one and reduces an upper bound on this constant to a positive integer majorant
of the transfer matrix on the $4 \times 4 \times 4$ periodic torus.

## Formalized Claims

All claim specifications live in [Statement.lean](Statement.lean) and are proved in
[Solution.lean](Solution.lean):

- `Claim.rate_tendsto` and `Claim.entropy_tendsto`: convergence of the per-site
  logarithm and growth constant on four-dimensional free boxes (via [Tiling.lean](Tiling.lean)).
- `Claim.entropy_bound`: reduction of the four-dimensional entropy upper bound to a
  positive majorant of the $4 \times 4 \times 4$ torus transfer matrix (via
  [Matrix.lean](Matrix.lean), [Layers.lean](Layers.lean), and [Boxes.lean](Boxes.lean)).
- `Claim.kappa_four_le`: concrete numerical implication reducing
  $\kappa_4 \le 1.41769852873$ to a finite majorant witness `Majorant torus.transfer 5027694421`,
  which is independently verified in [certificates/hard-core-four-cube/](../../../certificates/hard-core-four-cube/).
