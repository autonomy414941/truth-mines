# Deterministic lower bound for Robbins' expected rank

Status: solved

## Target

Improve the lower bound on the limiting optimal expected rank in the full-information compulsory stopping problem for n independent uniform scores. [Gnedin and Carreira](https://arxiv.org/abs/2612.20230) prove V > 2.2202. [Meng](https://hexagonmath.org/abs/2612.02716) reports deterministic bounds 2.23227310955923 < V ≤ 2.3127350390849. [Recent simulations](https://hexagonmath.org/abs/2611.01462) put the optimum near 2.306, with a much narrower statistical interval.

## Central gap

The full history enters the Bellman equation. The new comparison gives V > 2.28 for all policies. The exact value remains open. To get closer to 2.306 one needs finer information about which histories can reach a given time.

## Ruled out

- Argument: an estimated bound from simulated paths alone cannot give an unconditional deterministic inequality here.
- Computation: applying too coarse a lattice loses the margin even with the two forced decisions. Both negative controls check this failure in the integer comparison.
- Lean: positive gains on both sides of the comparison threshold at once are impossible for a fixed history, by the monotone rejection margin.

## Next

The deterministic improvement has been reviewed and merged. The allowance C shifts the continuation cost of the hyperbolic threshold 2. Each side spends 2C−C′ against its losses. Force a record below scaled height 3/2 and rank two below 1. Conditional on the set of earlier heights, the times of the two smallest are independent uniforms, reducing survival to a void and a truncated count. Centered completion by Poisson jumps and convex interpolation across the negative jumps at the score threshold bound the positive parts. The integer replay gives I ≤ 43732294691/10^12 + 1/10000 including tails. With C(1)=3/320 this leaves about 0.000126 above 2.28. Four Lean modules check deterministic parts including the policy and crossing inequalities. Poisson conditioning, continuous limits, the integral comparison and exact integer checker are outside Lean. Separate Fourier checks on 24 sample panels agree with the rounding direction.

## Branch / PR

robbins-rank-lower, [PR #592](https://github.com/tomato414941/truth-mines/pull/592), merged after both independent reviews and CI.
