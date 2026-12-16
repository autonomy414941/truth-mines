# Large-alphabet deletion capacity at fixed deletion probability

Status: solved

## Target

Determine the additive large-q asymptotics of C_q(d) for the i.i.d. q-ary deletion channel at each fixed 0<d<1. Set s=1-d and H(d)=-d log d-s log s in nats. Compare Mercier–Tarokh–Labeau (2012), Cheraghchi–Ribeiro (arXiv:1910.07199, eq. 19), Rahmati–Duman (arXiv:1301.6599) and Tavakoli–Nguyen–Bose (arXiv:2607.19559). The reverse order of limits (d to one first) is treated by Mergen (Dec. 2026).

## Central gap

Closed through order 1/q. Lean proves q(C_q(d)-s log q+H(d)) → s(exp(2d log 2/s)-1). The infimum of normalized block information suprema is the definition of capacity, with operational equivalence external.

The first proof in #554 uses a two-lag reward on output matches to bound the correction by O_d(1/q) for all inputs. For the exact constant in #556, let α=2d log 2/s and u=exp(α)-1. At input distance k, two possible choices of a lone survivor with the same letter yield ambiguity 2sd^k log 2. The corresponding adjacent equal output pair has probability s² d^(k-1), giving the price α.

For the converse, excess first-flag ambiguity is charged injectively to output patterns aaa or abab using the earlier occurrence of a letter. Much longer skips are absorbed at arbitrarily small prices by matching at lags two and three. A boundary potential normalizes weights with a large surcharge for overlapping repeats. The lower bound uses the symmetric Markov source with transition weights s plus a bonus u on repeats, which thins to base weight one. Its swap shortfall is O_d(1/q²) by two transition bounds. A uniform last-step correction handles every positive blocklength.

## Ruled out

- Lean: corrections above s log q-H(d) larger than O_d(1/q) or smaller than Ω_d(1/q), by the explicit two-sided bound in #554.
- Lean: a different leading coefficient at any fixed d in (0,1), by capacity_coefficient in #556.

## Next

The fixed-d target is settled. Possible separate questions include a uniform crossover with high deletion, and the next-order contribution of overlapping repeated pairs. The constants in the converse grow quickly as d tends to one.

## Branch / PR

- [Merged PR #554](https://github.com/tomato414941/truth-mines/pull/554), branch large-alphabet-deletion.
- [PR #556](https://github.com/tomato414941/truth-mines/pull/556), branch thinned-markov-tilt.
