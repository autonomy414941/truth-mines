# Deterministic Upper Bound for Planar Gilbert Disk Percolation

Signed 128-bit integer outward-interval certificate proving $\lambda_c < 9/4$ for the planar Gilbert random geometric graph (unit connection distance), via triangular-lattice hexagonal microtriangle discretization ($N = 48$, side $a = 39/100$, resolution $D = 96$) and stochastic domination of $\mathrm{Bernoulli}(1/2 + 1/2000)^{\otimes 3}$ across all 13,824 entrance types and 18 nontrivial increasing events.

## Claims

1. **`planar-gilbert-disk-upper-bound` (`standard`)**: Builds `verify.cpp`, certifies $\lambda_c < 9/4$ at mesh $N=48, a=390/1000, \lambda=2250/1000, D=96$ (`conditional_slack_lower=172570636878/100000000000000`), runs `small_controls.py` cross-checking 432 exact event intervals across four $N=1$ meshes, and verifies rejection at intensity $\lambda = 2230/1000$ (`FAIL`, negative upper endpoint `-83749666562/100000000000000`).

## Files

- `verify.cpp`: C++20 128-bit outward-interval domination verifier.
- `small_controls.py`: exact rational enumeration control suite for $N=1$ meshes.
