# Avoiding a pair of states

Status: open

## Target

[Ferens, Szykuła and Vorel, Lower Bounds on Avoiding Thresholds, MFCS 2021, Conjecture 14](https://doi.org/10.4230/LIPIcs.MFCS.2021.46) asks whether every avoidable pair in an n-state complete deterministic automaton is avoidable in O(n²) steps. No restriction on alphabet size or synchronization. Aim to prove this or get an unconditional subcubic bound.

## Central gap

Theorem 9 of that paper gives O(n²+n f(n)) for f(n) the one-state avoiding threshold. This currently only yields O(n³). A one-state avoiding suffix permits a short affine span test for the other state, but if the test detects a collision instead, the entire expensive suffix may have to be appended again at the next rank.

## Ruled out

- **Argument.** Subquadratic growth in full generality is impossible by the lower family for two states in the same paper. The synchronizing question is separate (Conjecture 15).
- **Argument.** A constant factor improvement in a quadratic one-state bound alone would not give the desired exponent through Theorem 9.

## Next

Try extending the protected output argument from [PR #576](https://github.com/tomato414941/truth-mines/pull/576). Each prefix produces a pair of outputs which every further prefix must hit. Track the vertex cover number of these pairs and the available rank. Steering both prescribed targets simultaneously may be expensive, even if each can be steered separately. Also test lower constructions for the synchronizing variant (Conjecture 15). One potential route is a large subset which is hard to avoid even though a single transformation merges it to one point. The challenge is that using the same transformation earlier may allow a cheap shortcut.

## Branch / PR

No submission yet.
