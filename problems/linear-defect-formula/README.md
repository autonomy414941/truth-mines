# The linear defect formula for avoid-or-compress words

Status: open

## Target

Resolve [Wang and Dong, Conjecture 13](https://arxiv.org/abs/2610.39833v2), part of [Szykuła, Open Problem 4](https://arxiv.org/abs/2608.24245). For a strongly connected synchronizing n-state complete automaton, S a reachable image missing m≥4 states, and a nonempty proper B inside S, is the worst-case shortest time to omit an element of B from Sw or compress S exactly min(n−|B|,3m−1)? The conjecture includes binary and arbitrary finite alphabets.

## Central gap

Wang and Dong prove the matching binary lower bound and equality at defects 4 and 5. Their [further notes](https://github.com/dongxuelian2/cerny-direct-attack/pull/35) reduce each remaining defect to a finite test and give sufficient matching and rotation conditions. The unproved range is m≥6 and n−|B|≥3m.

[Ready PR #568](https://github.com/tomato414941/truth-mines/pull/568) proves an upper bound min(n−|B|,(1/3+ε)m²) for all sufficiently large m, uniformly over the other parameters. It holds for arbitrary S. Pure compression suffices when n≥C(ε)m and m is large. The previous defect term was the Frankl–Pin binomial (m+2 choose 2). The gap in order of growth remains open.

## Ruled out

- **Lean.** If the shortest compression time is at least βm² and n/m tends to infinity, a short word v chosen at a stable rank scale as in #568 has defect d with 2β−o(1) ≤ (d/m)² ≤ 1−β+o(1). In particular neither negligible short defect nor short defect m−o(m) supports a positive quadratic coefficient. This follows by taking the precision in `tradeoff` arbitrarily high.
- **Argument.** An isolated slow core without strong connectivity cannot certify a violation. Reservoir states must have a way to enter the core, which may cause a much earlier collision.
- **Computation.** Searching a cyclic core with a long full queue reproduced the sharp 3m−1 examples. The candidate delays of at least 3m checked so far came from nonsynchronizing automata, as verified by reverse breadth-first search on pairs. Timed out cases carry no information.

## Next

Study whether the remaining positive intermediate ratios d/m force faster compression. A promising route is to use the simultaneous constraints on almost-full images and their fast edges across time scales, beyond counting each seed separately. A counterexample search should also enforce pair reachability of a collision.

## Branch / PR

`dense-avoid-compress`, [#568](https://github.com/tomato414941/truth-mines/pull/568), commit `72632faf`, Ready for independent review. The scoped build and compiled proof audit passed for 10 changed modules and 38 downstream importers.
