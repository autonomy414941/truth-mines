# Wait-free set agreement and simultaneous interference
Status: open

## Target
[Ovens, page 3](https://arxiv.org/pdf/2305.06507v2#page=3) asks whether deterministic wait-free k-set agreement is solvable for 1 < k < ceil(n/2) using any number of swap or readable swap objects. Seek a critical configuration theorem for **arbitrary** deterministic shared-state primitives subsuming both cases. Extend the interference argument of Herlihy, Wait-Free Synchronization, Theorem 4, to k-set agreement.

## Central gap
Force simultaneous conflicts. Two poised updates conflict when their state transformations neither commute nor overwrite one another. Aim to exclude even a dynamically changing matching of conflicts for n > 2k. Also compare the hot-spot lower bound of [Dwork, Herlihy and Waarts, Theorem 4.1.4](https://cs.brown.edu/people/mph/DworkHW97/p779-dwork.pdf#page=16) for ordinary consensus.

## Progress
**Lean.** The mod-two log complex works. Each completed batch has degree one less than its size. Pending events contribute one each. In each batch order by overwriting. Split off a nonempty proper lower ideal, or forget an event overwritten in the batch. Pending events can all be forgotten. The double boundary cancels by comparing the two orders of refining or forgetting. A batch has a well-defined final memory and its non-singleton participants remain inactive. Compatibility may be state dependent if it persists after any third compatible event.

**Lean.** Filter first by number of completed batches and then by decreasing completed dimension. At a fixed level only forgetting pending events survives. For any wait-free solution with more than k input values, some reachable configuration after excluding f processes has only active processes and its complex of compatible poised updates has nonzero reduced mod-two homology in dimension s−1, where f+2s ≤ 2k. Separately checked the edge deletion and explosion argument of Meshulam for finding s disjoint conflicting pairs whose endpoints dominate this graph.

## Ruled out
* **Argument.** Taking the literal read at every vertex of an optional swap and retaining the whole cell fails a 2d uncertainty count. Start with one private writer and its target address varying across a 1-cell. Reading that address with an observer that remembers the reply makes three varying positions.
* **Argument.** Novelty of the swap-only result was rejected in [review](https://github.com/tomato414941/truth-mines/pull/561#issuecomment-7761886014) via Common2 and the Herlihy–Rajsbaum bound. Even readable swap looks amenable to a reduction. In [Algorithm 1](https://www.cs.tau.ac.il/~mad/publications/podc2011-unbounded.pdf) announce the success flag along with each accessed key. A reader can snapshot and use the largest announced successful key. Later calls take larger keys and all calls completed before the snapshot are accounted for. The extension deserves verification before relying on it, but a readable-swap proof alone would carry a substantial novelty risk.

## Next
Connect the graph and protocol statements. Instantiate the interference rule for arbitrary RMW updates with a tie break by caller when both overwrite. Aim for a single critical state containing s ≤ k disjoint conflicting pairs and n−2k additional processes each conflicting with at least one endpoint. On separate objects this should force contention at least ceil(n/k) for n > 2k even counting only genuinely noninterfering RMWs. Investigate charging one frozen process per dimension in the case of stable replies to reach all n > k, while leaving ordinary registers free.

## Branch / PR
Earlier swap-only [#561](https://github.com/tomato414941/truth-mines/pull/561) closed. No submission yet for the general result.
