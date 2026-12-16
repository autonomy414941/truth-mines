# Linear Sample Compression for VC Classes

Status: open

## Target
Prove the sample compression conjecture: every concept class of VC dimension $d$ admits a sample compression scheme of size $O(d)$ (improving on the Moran-Yehudayoff exponential-in-$d$ bound).

## Central gap
Constructing a linear-size weak-learner / minimax-sparsification or topological/combinatorial compression map that avoids the exponential blowup in the dual VC dimension.

## Ruled out
- Direct Moran-Yehudayoff dual-VC $\alpha$-net boosting (`argument`: inherently incurs dual-VC dependence $2^{O(d)}$).

## Next
Continue developing the compression construction and Lean formalization on Draft `#482`.

## Branch / PR
Draft PR `#482` (`fork/linear-sample-compression`).
