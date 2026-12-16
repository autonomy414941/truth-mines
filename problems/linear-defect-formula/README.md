# The linear defect formula for avoid-or-compress words

Status: open

## Target

Resolve [Wang and Dong, Conjecture 13](https://arxiv.org/abs/2610.39833v2), part of [Szykuła, Open Problem 4](https://arxiv.org/abs/2608.24245). For a strongly connected synchronizing n-state complete automaton, S a reachable image missing m≥4 states, and a nonempty proper A inside S, is the worst-case shortest time to omit an element of A from Sw or compress S exactly min(n−|A|,3m−1)? The conjecture includes binary and arbitrary finite alphabets.

## Central gap

The bound n−|A| and matching binary constructions for the conjectured formula are known. The unproved range is m≥6 and n−|A|≥3m. A counterexample needs an actual reachable S and both avoidance and compression slow.

## Ruled out

- **Argument.** An isolated slow core without strong connectivity cannot certify a violation. Reservoir states must have a way to enter the core, which may cause a much earlier collision.

## Next

Explore a core with an input from a long occupied queue. Keeping a state in the queue protected is then cheap, but repeated entry must preserve injectivity on S. Search for long collision times in this model and examine the structure of extremizers.

## Branch / PR

None.
