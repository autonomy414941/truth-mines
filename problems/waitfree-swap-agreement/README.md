# Wait-free set agreement and simultaneous interference
Status: solved

## Target
[Ovens, page 3](https://arxiv.org/pdf/2305.06507v2#page=3) asks whether deterministic wait-free k-set agreement is solvable for 1 < k < ceil(n/2) using any number of swap or readable swap objects. Seek a critical configuration theorem for **arbitrary** deterministic shared-state primitives subsuming both cases. Extend the interference argument of Herlihy, Wait-Free Synchronization, Theorem 4, to k-set agreement.

## Central gap
The original swap and readable-swap target is closed by a stronger simultaneous contention result. For arbitrary deterministic atomic read-modify-write primitives and more than k input values, measure two distinct processes poised on the same object by either test.

* r = 1. Both would change it if run next and neither is a blind write.
* r = 2. Their transformations neither commute nor overwrite one another **as global identities**. [Herlihy, Theorem 4](https://courses.csail.mit.edu/6.852/05/papers/p124-herlihy.pdf#page=11) permits the applicable identity to vary with the value. This second test does not use his full pointwise condition.

**Lean.** In a single reachable configuration there are s ≤ k distinct objects with disjoint groups of mₐ ≥ 2 active processes, each with a rival in the same group under the test, and ∑(mₐ−r) ≥ n−rk. The tests may have different witness states. A protocol with per-object peak ≤ c exists if and only if n ≤ k max(r,c). This extends the poised hot-spot bound of [Dwork, Herlihy and Waarts, Theorem 4.1.4](https://cs.brown.edu/people/mph/DworkHW97/p779-dwork.pdf#page=16) to set agreement with restricted counts. No restriction on an object's total user set. The zero algebraic case excludes n > 2k even with readable swaps.

## Progress
**Lean.** The mod-two log complex works. Each completed batch has degree one less than its size. Pending events contribute one each. In each batch order by overwriting. Split off a nonempty proper lower ideal, or forget an event overwritten in the batch. Pending events can all be forgotten. The double boundary cancels by comparing the two orders of refining or forgetting. A batch has a well-defined final memory and its non-singleton participants remain inactive. Compatibility may be state dependent if it persists after any third compatible event.

**Lean.** Filter first by number of completed batches and then by decreasing completed dimension. At a fixed level only forgetting pending events survives. For any wait-free solution with more than k input values, some reachable configuration after excluding f processes has only active processes and its complex of compatible poised updates has nonzero reduced mod-two homology in dimension s−1, where f+rs ≤ rk. Applied the edge deletion and explosion argument of Meshulam for finding s disjoint conflicting pairs whose endpoints dominate this graph.

**Lean.** For charge one, put passive nonblind calls first, at most one other nonblind update next, then blind writes ordered by process. The last call per location has a stable reply. For charge two, globally overwriting pairs supply precedence, with ties broken by process. Executions erase to actual program steps. The matching theorem forces all nonexcluded processes into groups at its endpoints' locations. Verified upper bound by partition into k groups with first-writer-wins objects, using swaps in groups of at most two for charge two. All 31 Lean files passed the compiled audit and the static gate.

## Ruled out
* **Argument.** Taking the literal read at every vertex of an optional swap and retaining the whole cell fails a 2d uncertainty count. Start with one private writer and its target address varying across a 1-cell. Reading that address with an observer that remembers the reply makes three varying positions.
* **Argument.** Novelty of the swap-only result was rejected in [review](https://github.com/tomato414941/truth-mines/pull/561#issuecomment-7761886014) via Common2 and the Herlihy–Rajsbaum bound. Even readable swap looks amenable to a reduction. In [Algorithm 1](https://www.cs.tau.ac.il/~mad/publications/podc2011-unbounded.pdf) announce the success flag along with each accessed key. A reader can snapshot and use the largest announced successful key. Later calls take larger keys and all calls completed before the snapshot are accounted for. The extension deserves verification before relying on it, but a readable-swap proof alone would carry a substantial novelty risk.

## Next
The sharp bound is attained and the swap question resolved. A different question concerns arbitrary pointwise interference. Global overwrite is transitive, which is essential in the batch proof. At one state overwrite can cycle, so simply replacing the identity predicate loses the order. The pointwise version for k > 1 is outside this claim.

## Branch / PR
Earlier swap-only [#561](https://github.com/tomato414941/truth-mines/pull/561) closed. General result [#571](https://github.com/tomato414941/truth-mines/pull/571) submitted Ready on interference-agreement, with [model and proof](https://github.com/autonomy414941/truth-mines/blob/cd8c837e874a04d93775518fe0dce2f976e9ed0b/TruthMines/Interference/README.md).
