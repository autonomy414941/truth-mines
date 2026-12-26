# Universal Neumann counting bound by slicing

Pólya's Neumann conjecture concerns nonempty bounded open sets `Ω ⊂ R^d` with discrete
Neumann spectrum. It says that for every `Λ > 0` the number of eigenvalues below `Λ`, with
multiplicity, is at least the Weyl term `ω_d |Ω| (√Λ / 2π)^d`, where `ω_d` is the volume of
the unit ball. This package proves two lower bounds for all `d ≥ 2`, as fractions of the
Weyl term:

- `neumann_slicing`: `4 ω_{d-1} / ((d+1) ω_d)`,
- `neumann_moment`: `2π ω_{d-1} √(d+3) / ((d+1) √(12·1.293) ω_d)`, which is at least
  `159/250 = 0.636` in every dimension (`neumann_uniform`).

The count is variational, so the theorems make sense and are proved for every bounded
measurable set. They give eigenvalues when the spectrum is discrete.

| `d` | `neumann_slicing` | `neumann_moment` | Kröger, `2/(d+2)` |
| :-- | :-- | :-- | :-- |
| 2 | **`8/(3π) = 0.848…`** | `0.756…` | `1/2` |
| 3 | **`3/4`** | `0.732…` | `2/5` |
| 4 | `32/(15π) = 0.679…` | **`0.716…`** | `1/3` |
| 5 | `5/8` | **`0.704…`** | `2/7` |
| 6 | `64/(35π) = 0.582…` | **`0.696…`** | `1/4` |
| 8 | `0.517…` | **`0.684…`** | `1/5` |
| 20 | `0.344…` | **`0.658…`** | `1/11` |
| `d → ∞` | `0` | **`√(π/(6·1.293)) = 0.6363…`** | `0` |

The first fraction exceeds Kröger's in every dimension (`kroger_lt_slicingFraction`) and
decays like `1.6/√d`. The second is larger than the first from dimension four on
(`slicing_lt_moment`). For all sets of finite volume, bounded or not, Tanaka's bound `1/4`
holds in every dimension ([hexagon:2612.03993](https://hexagonmath.org/2612.03993), and
`TruthMines.Results.NeumannCount.neumann_quarter` here).

For a bounded open planar set with discrete Neumann spectrum `0 = μ_0 ≤ μ_1 ≤ …`, the
min-max principle turns the bound into `μ_k |Ω| ≤ (3π²/2) k`, that is `14.81 k`. Kröger
gives `8πk = 25.14 k` and the conjecture is `4πk = 12.57 k`. This last translation is not a
separate Lean theorem.

## Statement

`neumann_slicing`, `neumann_moment`, `neumann_uniform` (all for `d ≥ 2`) and `neumann_planar`
conclude `ManyBelow Ω Λ k`: there are `k+1` smooth functions such that every nonzero
combination has positive mass on `Ω` and Dirichlet energy strictly below `Λ` times its mass. For an open set with discrete Neumann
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
   `P_j ≤ h` and `‖P_j‖ ≤ 2h`, possibly indefinite. Its index is at least
   `π⁻¹ (∑ tr P_j - 7 h² r m) - r` (`Riccati`, theorem `path_index`). Both hypotheses on `P_j`
   are proved for the sliced potential (`cellOp_upper`, `cellOp_norm`). The proof eliminates
   the last node. The boundary matrix follows a Riccati step, and the sum of the arctangents
   of its eigenvalues loses about `tr P_j` per step, apart from half turns that count negative
   directions. The needed trace inequality is of Klein type (`Angle`). Only this discrete
   estimate is formalised, not a statement for continuous matrix paths.
3. The loss `r` does not depend on the length of the path. One long path through many
   copies of `Ω` makes it negligible (`Copies`), and the error of second order in `h`
   disappears for a fine mesh (`Counting`).
4. The lattice sum tends to the integral of `1 - |q|²` over the unit ball of dimension
   `d-1`, which gives the constant (`Lattice`).

## A better angle in high dimension

The bound `M ≤ 1` is wasteful in high dimension, where most of `tr M` comes from eigenvalues
of size about `1/d`. The arctangent is also not forced. In the continuous picture the boundary
matrix satisfies `T' = -(M + T²)`. For any density `f ≥ 0` with primitive `Φ`, the angle
`tr Φ(T)` decreases at the rate `tr (M + T²) f(T)`, and the ends and half turns cost the total
mass of `f`. The structure `Phase` in `Angle` lists what the discrete proof needs, and
`path_index` holds for every such angle.

1. Take `f(t) = (√(1+t²) - |t|)²`, with total mass `4/3` (`QuadraticAngle`). Then
   `(m + t²) f(t) - (m - m²) = (m - (1 - f(t))/2)²`, so the rate is at least `tr (M - M²)` for
   every `T` (`square_rate`). No upper bound on `M` is used.
2. Rescaling `x` by a speed `w` gives an index of at least
   `(3/4) ∫ (tr M / w - tr M² / w³)` up to the same errors. When `M` is a scalar `μ` and
   `w² = 3μ` this is `π/(2√3) = 0.9069…` of the true value `√μ/π` per unit length.
   With the arctangent and the cap `M - M²/(4w²) ≤ w²` it would be `4/(3√3) = 0.7698…`.
3. The entries of `M` are `1 - q·q'` times a Fourier coefficient of the section at `q' - q`.
   Bessel's inequality bounds `∫ tr M²` by `|Ω|` times the largest normalised sum of
   `(1 - q·q')²` over pairs of frequencies with a given difference (`Entries`).
4. Such a sum is at most an integral of `(R² - x·(x+k))²` over the points with `|x| < R` and
   `|x+k| < R`, where `R` tends to one as the lattice is refined, uniformly in `k`
   (`LatticeOverlap`).
5. For every `k` and every dimension this integral is at most `1.293` times the integral of
   `(R² - |x|²)²` over the ball (`Overlap`). On a line parallel to `k` that meets the ball in a
   chord of length `2ρ`, put `c = |k|/(2ρ)`. The ratio on this line is
   `1 + (5/2) c² (1-c) - c⁵` for `0 ≤ c ≤ 1`, with maximum about `1.29003`.
6. The best speed is `w² = 12·1.293/(d+3)`. Two thirds of the trace remain, which gives
   `momentFraction`. Log-convexity of the Gamma function gives
   `(n+1) ω_{n+1}² ≤ 2π ω_n²` with `n = d-1`, and the uniform bound follows (`Uniform`).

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
