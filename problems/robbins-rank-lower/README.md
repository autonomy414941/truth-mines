# Deterministic lower bound for Robbins' expected rank

Status: open

## Target

Improve the lower bound on the limiting optimal expected rank in the full-information compulsory stopping problem for n independent uniform scores. [Gnedin and Carreira](https://arxiv.org/abs/2612.20230) prove V > 2.2202. [Meng](https://hexagonmath.org/abs/2612.02716) reports deterministic bounds 2.23227310955923 < V ≤ 2.3127350390849. [Recent simulations](https://hexagonmath.org/abs/2611.01462) put the optimum near 2.306, with a much narrower statistical interval.

## Central gap

The full history enters the Bellman equation. A global lower bound must protect against every stopping rule. Seek a deterministic comparison function whose cost of one rejection is tractable on ordered scores. Test functions additive in order statistics rather than additive in unordered points.

## Ruled out

- Argument: an estimated bound from simulated paths alone cannot give an unconditional deterministic inequality here.

## Next

Use scale-invariant residual time and score. For the potential C plus the sum of f_i(x_i) over ranked earlier scores, integrate over acceptance and rejection at a threshold. Check whether the resulting ordered path inequalities can be solved and verified sufficiently sharply.

## Branch / PR

robbins-rank-lower, exploratory.
