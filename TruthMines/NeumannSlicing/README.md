# Universal Neumann counting bound by slicing

For every bounded measurable set `Ω ⊂ R^d`, `d ≥ 2`, and every energy `Λ > 0`, the
Neumann counting function below `Λ` is at least

`4 ω_{d-1} / ((d+1) ω_d)`

times the Weyl term `ω_d |Ω| (√Λ / 2π)^d`, where `ω_d` is the volume of the unit ball.
Pólya's Neumann conjecture asks for the fraction one.

| `d` | here | Kröger, `2/(d+2)` |
| :-- | :-- | :-- |
| 2 | `8/(3π) = 0.848…` | `1/2` |
| 3 | `3/4` | `2/5` |
| 4 | `32/(15π) = 0.679…` | `1/3` |
| 5 | `5/8` | `2/7` |
| 6 | `64/(35π) = 0.582…` | `1/4` |

The fraction exceeds Kröger's in every dimension (`kroger_lt_slicingFraction`). It decays
like `1.6/√d`. The bound `1/4` of `NeumannCount.neumann_quarter` holds for all sets of
finite volume and is larger from dimension 40 on.

In the plane, with `0 = μ_0 ≤ μ_1 ≤ …`, the bound reads `μ_k |Ω| ≤ (3π²/2) k`, that is
`14.81 k`. Kröger gives `8πk = 25.14 k` and the conjecture is `4πk = 12.57 k`.

## Statement

`neumann_slicing` (all `d ≥ 2`) and `neumann_planar` conclude `ManyBelow Ω Λ k`: there are
`k+1` smooth functions such that every nonzero combination has positive mass on `Ω` and
Dirichlet energy strictly below `Λ` times its mass. For a domain with discrete Neumann
spectrum this is the usual count with multiplicity. No boundary regularity, compact
embedding or spectral input is assumed.

## Proof

Take `Λ = 1` and write points as `(x, y)` with `x` the first coordinate.

1. Trial functions are `u(x,y) = Σ_q W_q(x) e_q(y)`, restricted to `Ω`. The `e_q` are
   exponentials with frequencies `|q| < 1` in a fine lattice. Replacing `Ω` by a box bounds
   the `x`-energy by `∫ |W'|²` (`Box`, `Cell`). The rest of the form is `-∫ W* M W`, where
   `M ≤ 1` and `∫ tr M` is `|Ω|` times the normalised sum of `1 - |q|²` (`Level`).
2. For any path of Hermitian matrices `M ≤ 1` of size `r`, possibly indefinite, the form
   `∫ |W'|² - W* M W` with free ends has at least `π⁻¹ ∫ tr M - r` negative directions
   (`Riccati`, discrete version `path_index`). The proof eliminates the last node. The
   boundary matrix follows a Riccati step, and the sum of the arctangents of its
   eigenvalues loses at least `tr M` per unit length, apart from half turns that count
   negative directions. The needed trace inequality is of Klein type (`Angle`).
3. The loss `r` does not depend on the length of the path. One long path through many
   copies of `Ω` makes it negligible (`Copies`, `Counting`).
4. The lattice sum tends to the integral of `1 - |q|²` over the unit ball of dimension
   `d-1`, which gives the constant (`Lattice`).

## Sources

- P. Kröger, *Upper bounds for the Neumann eigenvalues on a bounded domain in Euclidean
  space*, J. Funct. Anal. 106 (1992), 353–357.
- L. Blanchi, *Lower bounds for Dirichlet eigenvalues by transverse Fourier multipliers*,
  [hexagon:2612.03994v1](https://hexagonmath.org/abs/2612.03994v1). The idea of following
  transverse Fourier coefficients along one coordinate and counting by a matrix phase comes
  from this paper, which treats Dirichlet conditions. The Neumann trial space, the bound
  `M ≤ 1`, the copies argument and the discrete proof of the index bound are different.
