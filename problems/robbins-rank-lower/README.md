# Deterministic lower bound for Robbins' expected rank

Status: open

## Target

Improve the lower bound on the limiting optimal expected rank in the full-information compulsory stopping problem for n independent uniform scores. [Gnedin and Carreira](https://arxiv.org/abs/2612.20230) prove V > 2.2202. [Meng](https://hexagonmath.org/abs/2612.02716) reports deterministic bounds 2.23227310955923 < V ≤ 2.3127350390849. [Recent simulations](https://hexagonmath.org/abs/2611.01462) put the optimum near 2.306, with a much narrower statistical interval.

## Central gap

The full history enters the Bellman equation. A global lower bound must protect against every stopping rule. Seek a deterministic comparison function whose cost of one rejection is tractable on ordered scores. A fixed number of retained scores with simple discard charges converges slowly. Move to a time-dependent correction of the cost of the hyperbolic threshold 2.

## Ruled out

- Argument: an estimated bound from simulated paths alone cannot give an unconditional deterministic inequality here.

## Next

Force acceptance of the first record with scaled score below B. The cost of this modification is at most the positive part of 1+B−exp(−B)−V. Conditional on the set of earlier scores, the time of its lowest point is uniform. Thus the event of no forced record is an exact mixture over a lower cutoff on earlier scores. Subtract a time-dependent allowance C from the comparison rule. The instantaneous gain then has a common deductible 2C−C′ in logarithmic time, which can be distributed over the two sides of the comparison threshold separately. Numerical testing suggests a bound above 2.27. Need rigorous compound Poisson integration and tail bounds.

## Branch / PR

robbins-rank-lower, exploratory.
