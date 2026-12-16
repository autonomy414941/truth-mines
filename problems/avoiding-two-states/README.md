# Avoiding a pair of states

Status: open

## Target

[Ferens, Szykuła and Vorel, Lower Bounds on Avoiding Thresholds, MFCS 2021, Conjecture 14](https://doi.org/10.4230/LIPIcs.MFCS.2021.46) asks whether every avoidable pair in an n-state complete deterministic automaton is avoidable in O(n²) steps. No restriction on alphabet size or synchronization. Aim to prove this or get an unconditional subcubic bound.

The related synchronizing [Conjecture 15](https://doi.org/10.4230/LIPIcs.MFCS.2021.46) asks for O(kn). Study lower bounds for this as well, including k=2, with a binary strongly connected synchronizing construction.

## Central gap

Theorem 9 of that paper gives O(n²+n f(n)) for f(n) the one-state avoiding threshold. This currently only yields O(n³). A one-state avoiding suffix permits a short affine span test for the other state, but if the test detects a collision instead, the entire expensive suffix may have to be appended again at the next rank.

## Ruled out

- **Argument.** Subquadratic growth in full generality is impossible by the lower family for two states in the same paper. The synchronizing question is separate (Conjecture 15).
- **Argument.** A constant factor improvement in a quadratic one-state bound alone would not give the desired exponent through Theorem 9.

## Lean-checked synchronizing lower bound

For n=k+m+1 let L=⌊m/2⌋≥1. Put k targets on a cycle with an additional state x. Letter b rotates this cycle. Letter a fixes targets, sends x down a chain of m further states and fixes its end. At distance L put y. Letter b maps positions L through 2L−1 to y and all other positive distances to the successor of x. Each block of a letters followed by b acts on x,y by a rotation, an exchange before rotation, or a merger before rotation. The potential giving occupied cycle points weight 3L+2 and y weight 2L+1 decreases by at most the length of the block. The verified lower bound k(3L+2) has leading term 3kn/2 for k=o(n), in particular 3n for a pair. This *does not* disprove the O(kn) conjecture. Forward subset search has checked 120 small instances. The proof for all parameters is in [PR #581](https://github.com/tomato414941/truth-mines/pull/581).

## Next

Try extending the protected output argument from [PR #576](https://github.com/tomato414941/truth-mines/pull/576). Each prefix produces a pair of outputs which every further prefix must hit. Track the vertex cover number of these pairs and the available rank. Steering both prescribed targets simultaneously may be expensive, even if each can be steered separately. In a strongly connected synchronizing automaton, if an image cannot shrink or avoid a pair through h≥n steps, the two targets must be simultaneously covered by some continuation of length ≤n (affine span, see log). They then require more than h−n steps to merge.

## Branch / PR

[PR #581](https://github.com/tomato414941/truth-mines/pull/581), branch `binary-avoiding-lower`, proves the lower bound. The general upper-bound question remains open.
