# Wait-free set agreement from swap objects
Status: open

## Target
[Ovens, page 3](https://arxiv.org/pdf/2305.06507v2#page=3) asks whether deterministic wait-free k-set agreement is solvable for 1 < k < ceil(n/2) using any number of swap or readable swap objects. Prove impossibility for n > 2k or provide a counterexample.

## Central gap
The swap-only proof transports mod-two chains through scheduling intervals. On a d-cell at most 2d private states and shared entries in total vary. A definite swap transfers uncertainty from its address to its recipient. Reads can instead copy uncertainty to arbitrarily many private states.

## Ruled out
* **Argument.** Taking the literal read at every vertex of an optional swap and retaining the whole cell fails this count. Start with one private writer and its target address varying across a 1-cell. Reading that address with an observer that remembers the reply makes three varying positions.

## Next
Try the following stronger invariant for every cell. There is a reference bank m. Given a history in the cell and any subset J of addresses, another history in the cell has bank reset on J to m and leads to the first by swaps on J by processes already varying on the cell. On a definite swap at a, reset only J minus a first and commute the replay with the swap. For an optional swap include it in the replay if a lies in J. Give each private state a parity bit to distinguish stepping from skipping.

For a fixed reader take J to be all addresses. Read m before replay, obtaining a common private response on the whole cell. Different faces can choose different responses. Fill these discrepancies by coning in a simplex of private updates over each face. Check that the resulting transport is a chain map and forces progress without skip terms on eligible cells.

## Branch / PR
Swap-only result in [#561](https://github.com/tomato414941/truth-mines/pull/561). No readable result submitted yet.
