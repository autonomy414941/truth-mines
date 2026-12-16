# Agreement power of one swap object

Status: solved

## Result
For one-shot deterministic obstruction-free k-set agreement, m swap-only objects with unbounded domains suffice exactly when n ≤ k(m+1). For m=1 this is the full range n ≤ 2k. This closes the question of [Ovens, §6](https://arxiv.org/pdf/2305.06507v2#page=23).

## Proof
The new algorithm advances rational ranks through a cyclic bank with a summable allowance. Counting the costs of distinct rank increases proves agreement. The signed sum of gaps proves termination under solo execution. See TruthMines/SwapFrontier/README.md. No claim is made about wait-free implementations.
