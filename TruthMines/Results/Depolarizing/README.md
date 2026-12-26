# Exponential block lengths for the depolarizing quadratic criterion

Consider independent qubit Pauli errors of total probability $e$, with each of
$X, Y, Z$ occurring with probability $e / 3$. For every integer $m \ge 100$, if
$1/4 - 10^{-25} / m^2 \le e \le 1/4$, the symmetrized Schwarz inequality holds
on every block of length $n \le 2^m$ for every complex matrix $Z$.

The formalization separates the specification in [Statement.lean](Statement.lean)
from the proof in [Solution.lean](Solution.lean):

- `Claim.depolarizing_schwarz` / `depolarizing_schwarz`: unconditional positive
  semidefiniteness of the symmetrized Schwarz defect on `Block (Fin n)` for all
  `m ≥ 100`, `n ≤ 2^m`, and `1/4 - 1/(10^25 * m^2) ≤ e ≤ 1/4`.
