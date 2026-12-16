# Strict growth of fraction-graph capacity above the integers

Status: solved

## Target

Prove Θ(E_{p/q})>k whenever p/q>k≥2 is rational and k is integral.
[Van Soest, §7.3](https://repository.tudelft.nl/record/uuid:0244b9b4-76ec-4d17-8cab-e28a9885c537)
highlights this all-integers extension of Bohman and Holzman's result
at 2. Compare the quantitative binary bounds of
[Zhu](https://arxiv.org/abs/2402.10025).

## Central gap

The all-integer statement is verified in Lean. In particular
α(E_{p/q}) < Θ(E_{p/q}) iff q does not divide p for p≥2q>0. The
positive direction uses k^d+1 words, the converse uses disjoint
boxes and the integer grid. This addresses the integer thresholds in
[de Boer, Buys and Zuiddam, Remark 3.10](https://arxiv.org/abs/2404.16763).
The unit jump inequality for nonintegral starting points remains open.

## Ruled out

No exclusions needed.

## Construction

Relabel residues by multiplication by a. For positive differences
between 1 and ka the nonconfusable ones are 1, ka, and residues 2
through k−1 modulo k. Replace each nonzero label x by k pairs
(x+kj,kx−j), 0≤j<k. Keep the extra zero word. The new parameters
are a+k−1 and ka. Iterate until every side parameter reaches m with
k+1/m≤p/q. Rounding down preserves every separation. This recovers
Zhu's recursion at k=2, with no parity requirement on k. Even k
already follow qualitatively by integer scaling of the k=2 case.

## Next

The general unit jump and strict monotonicity problems are separate.
The binary construction does not address the directed Sperner capacity
problem, now being explored on a separate card.

## Branch / PR

[PR #626](https://github.com/tomato414941/truth-mines/pull/626)
on `integer-fraction-capacity`. The fraction graph definitions come
from merged PR #623. All five modules pass the compiled audit.
OpenAlex rate-limited the automated search. Primary sources and
independent public searches gave no prior all-integer solution.
