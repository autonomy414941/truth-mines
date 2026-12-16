# Binary consensus space complexity

Status: solved for the original threshold on binary objects.

## Result
For every n ≥ 2, deterministic anonymous obstruction-free binary consensus is possible with 2n−2 **readable binary swaps**. See [#538](https://github.com/tomato414941/truth-mines/pull/538) and the proof guide in TruthMines/BitConsensus. This beats the 2n−1 upper bound in [Ovens, Table 1](https://arxiv.org/pdf/2305.06507v2#page=4). The algorithm uses individual reads and swaps, with equal consecutive collections replacing an atomic snapshot.

## Further results
With **swap-only** binary objects, [#544](https://github.com/tomato414941/truth-mines/pull/544) and [#551](https://github.com/tomato414941/truth-mines/pull/551) prove optimal order Θ(n+log q) for q proposals, with lower bound 3(n−1) ≤ 2b on b binary objects. [#532](https://github.com/tomato414941/truth-mines/pull/532) establishes linear space for n-valued consensus using ordinary binary registers.

## Outstanding
The sharp constant remains open. The 2n−2 upper bound has **no** immediate extension to swap-only bits or ordinary read/write registers. In particular treating a swap followed by a restoration as a read can admit a stale restoration after consensus. No wait-free claim.
