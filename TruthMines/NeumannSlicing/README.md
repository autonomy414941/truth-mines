# Universal Neumann counting bound by slicing

Pólya's Neumann conjecture concerns nonempty bounded open sets `Ω ⊂ R^d` with discrete
Neumann spectrum. It says that for every `Λ > 0` the number of eigenvalues below `Λ`, with
multiplicity, is at least the Weyl term `ω_d |Ω| (√Λ / 2π)^d`, where `ω_d` is the volume of
the unit ball. This package proves, for all `d ≥ 2`, the lower bound

`4 ω_{d-1} / ((d+1) ω_d)`

times the Weyl term. The count is variational, so the theorem makes sense and is proved for
every bounded measurable set. It gives eigenvalues when the spectrum is discrete.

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

A second theorem, `neumann_uniform`, gives the fraction `27/50 = 0.54` in every dimension
`d ≥ 2`. It is the larger of the two from dimension 8 on.

For a bounded open planar set with discrete Neumann spectrum `0 = μ_0 ≤ μ_1 ≤ …`, the
min-max principle turns the bound into `μ_k |Ω| ≤ (3π²/2) k`, that is `14.81 k`. Kröger
gives `8πk = 25.14 k` and the conjecture is `4πk = 12.57 k`. This last translation is not a
separate Lean theorem.

## Statement

`neumann_slicing`, `neumann_uniform` (both for all `d ≥ 2`) and `neumann_planar` conclude `ManyBelow Ω Λ k`: there are
`k+1` smooth functions such that every nonzero combination has positive mass on `Ω` and
Dirichlet energy strictly below `Λ` times its mass. For an open set with discrete Neumann
spectrum this says that at least `k+1` eigenvalues lie below `Λ`. Without discreteness it
does not provide eigenvalues. No boundary regularity, compact embedding or spectral input
is assumed.

## Proof

Take `Λ = 1` and write points as `(x, y)` with `x` the first coordinate.

1. Trial functions are `u(x,y) = Σ_q W_q(x) e_q(y)`, restricted to `Ω`. The `e_q` are
   exponentials with frequencies `|q| < 1` in a fine lattice. Replacing `Ω` by a box bounds
   the `x`-energy by `∫ |W'|²` (`Box`, `Cell`). The rest of the form is `-∫ W* M W`, where
   `M ≤ 1` and `∫ tr M` is `|Ω|` times the normalised sum of `1 - |q|²` (`Level`).
2. On a mesh of spacing `δ` this form is dominated by `∑ (h⁻¹ |a_{j+1} - a_j|² - ⟨a_j, P_j a_j⟩)`
   over `m` steps with free ends. Here `h = δ / (1 + 4δ)` is slightly smaller than `δ`, to
   absorb interpolation errors, and the `P_j` are Hermitian matrices of size `r` with
   `P_j ≤ h` and `‖P_j‖ ≤ B h`, possibly indefinite. Its index is at least
   `π⁻¹ (∑ tr P_j - (11 + B²) h² r m) - r` (`Riccati`, theorem `path_index`). Both hypotheses on `P_j`
   are proved for the sliced potential with `B = 2` (`cellOp_upper`, `cellOp_norm`). The proof eliminates
   the last node. The boundary matrix follows a Riccati step, and the sum of the arctangents
   of its eigenvalues loses about `tr P_j` per step, apart from half turns that count negative
   directions. The needed trace inequality is of Klein type (`Angle`). Only this discrete
   estimate is formalised, not a statement for continuous matrix paths.
3. The loss `r` does not depend on the length of the path. One long path through many
   copies of `Ω` makes it negligible (`Copies`), and the error of second order in `h`
   disappears for a fine mesh (`Counting`).
4. The lattice sum tends to the integral of `1 - |q|²` over the unit ball of dimension
   `d-1`, which gives the constant (`Lattice`).

## A fraction uniform in the dimension

The bound `M ≤ 1` is wasteful in high dimension, where most of `tr M` comes from eigenvalues
of size about `1/d`. For any speed `w > 0` the operator `M - M²/(4w²)` is at most `w²`
(`Cap`). Lowering `M` to it and rescaling `x` by `w` gives an index of at least
`π⁻¹ ∫ (tr M / w - tr M² / (4w³))` up to the same errors.

1. The entries of `M` are `1 - q·q'` times a Fourier coefficient of the section at `q' - q`.
   Bessel's inequality bounds `∫ tr M²` by `|Ω|` times the largest normalised sum of
   `(1 - q·q')²` over pairs of frequencies with a given difference (`Entries`).
2. Such a sum is at most an integral of `(R² - x·(x+k))²` over the points with `|x| < R` and
   `|x+k| < R`, where `R` tends to one as the lattice is refined, uniformly in `k`
   (`LatticeOverlap`).
3. For every `k` and every dimension this integral is at most `1.293` times the integral of
   `(R² - |x|²)²` over the ball (`Overlap`). On each line parallel to `k` the ratio is
   `1 + (5/2) c² (1-c) - c⁵` with `0 ≤ c ≤ 1`, whose maximum is `1.29003`.
4. With `n = d-1` and `w² = 3·1.293/(n+4)` two thirds of the trace remain. Log-convexity of
   the Gamma function gives `(n+1) ω_{n+1}² ≤ 2π ω_n²`, and the fraction `27/50` follows
   (`Uniform`).

The argument gives a slightly larger fraction in each fixed dimension, tending to `0.5401…`.
Only `27/50` is stated in Lean.

## Nearby results

- Kröger's bound is still the one quoted for individual eigenvalues of arbitrary domains by
  Ji, [arXiv:2612.21744](https://arxiv.org/abs/2612.21744), who proves the sharp bound on an
  initial range of indices for `d ≥ 6`.
- Tang and Wang, [arXiv:2612.14211](https://arxiv.org/abs/2612.14211), prove the full
  conjecture for simply connected planar Lipschitz domains. Balls, annuli and other special
  classes are also settled.

## Sources

- P. Kröger, *Upper bounds for the Neumann eigenvalues on a bounded domain in Euclidean
  space*, J. Funct. Anal. 106 (1992), 353–357.
- L. Blanchi, *Lower bounds for Dirichlet eigenvalues by transverse Fourier multipliers*,
  [hexagon:2612.03994](https://hexagonmath.org/abs/2612.03994). The idea of following
  transverse Fourier coefficients along one coordinate and counting by a matrix phase comes
  from this paper, which treats Dirichlet conditions. The Neumann trial space, the bound
  `M ≤ 1`, the copies argument and the discrete proof of the index bound are different.
