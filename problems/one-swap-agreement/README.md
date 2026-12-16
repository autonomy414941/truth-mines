# Agreement power of one swap object
Status: open

## Target
Determine whether a single swap-only object suffices for obstruction-free k-set agreement for every k < n ≤ 2k. This is the outer edge of [Ovens, Theorem 10](https://arxiv.org/pdf/2305.06507v2#page=12). The four-process case is solved by [#511](https://github.com/tomato414941/truth-mines/pull/511).

## Central gap
The actor receiving the previous decision can erase it and get reused as an eraser. Need to force a new private state for each erasure, or show an obstruction at some n.

## Next
Test protocols that recognize a message near a decision and retire its recipient. No branch yet.
