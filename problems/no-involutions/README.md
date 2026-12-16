# Reset thresholds without involutions

Status: open

## Target

Improve the lower bound for automata without involutions, [Volkov, A8](https://arxiv.org/abs/2508.15655). For all words w and states q, qww=q must imply qw=q. The survey records n+floor(n/2)−2 via aperiodic examples and no strongly connected example reaching n.

## Central gap

Can an odd-order group on the surviving states give superlinear cost? Can strong connectivity coexist with reset thresholds above n−1?

## Ruled out

No exclusions yet.

## Preliminary observation

Start with a fixed sink, one odd cycle and an idempotent killing one point. Test higher-degree actions on blocks and partial maps with no reversal of a surviving pair. For the strongly connected case use the equivalent ordered pair graph condition that no ordered pair reaches its reverse.

An odd cycle on p positions with one position replaced by a tail of k states and a fixed sink gives threshold p(k+1)−1 at n=p+k. One letter moves every token around the cycle and the other only steps down the tail. Computation for n=4 through 20 shows full agreement and no reversible pair. However, the sink constructions of [Ananichev and Vorel](https://arxiv.org/abs/1701.07954) and [Pribavkina](https://arxiv.org/abs/0907.4576) are close. In particular Pribavkina’s automata at odd k already have only odd cycles by their k cyclic levels and common root.

## Next

The initial construction and its period, cost and reachability lemmas pass individual Lean checking. Aim for quadratic cost even when every cyclic period of every word divides a single O(log n) odd number. Use positions indexed by ternary vectors of odd dimension d. Letter a rotates coordinates and advances the tail at the zero vector, letter b translates by a basis vector and puts incoming positions at the top of the tail. These actions on surviving positions have exponent dividing 3d. Every initial vector must occupy position zero through a whole tail traversal, and only one can do so at a time. Take tail length 3^d, giving n=2·3^d states.

For d a power of 3 the path length k=3^d is divisible by d. Now seeking a stronger lower bound of n²/4+3n/4−5/2, above the unbordered-word series. In addition to two units per remaining path step and two to enter the path, charge one for every position outside the span of the translating vector. Rotate this span with progress at position zero, reverting to the original axis when the path empties. At most two units can be lost per letter.

## Branch / PR

First turn. No submission yet.
