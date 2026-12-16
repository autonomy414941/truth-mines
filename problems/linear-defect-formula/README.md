# The linear defect formula for avoid-or-compress words

Status: open

## Target

Resolve [Wang and Dong, Conjecture 13](https://arxiv.org/abs/2610.39833v2), part of [Szykuła, Open Problem 4](https://arxiv.org/abs/2608.24245). For a strongly connected synchronizing n-state complete automaton, S a reachable image missing m≥4 states, and a nonempty proper A inside S, is the worst-case shortest time to omit an element of A from Sw or compress S exactly min(n−|A|,3m−1)? The conjecture includes binary and arbitrary finite alphabets.

## Central gap

The bound n−|A| and matching binary constructions for the conjectured formula are known. The unproved range is m≥6 and n−|A|≥3m. A counterexample needs an actual reachable S and both avoidance and compression slow.

## Ruled out

- **Argument.** An isolated slow core without strong connectivity cannot certify a violation. Reservoir states must have a way to enter the core, which may cause a much earlier collision.

## Next

Formalize a general upper bound with coefficient 1/3 in the quadratic term (previously 1/2). Counterexample searches with an occupied queue have not beaten the known binary examples. For n much larger than m, choose a short word v with stable defect d≤m. Two proposed bounds on compression time are d²/2+o(m²) and m²−d²+o(m²). The first uses Gu-style closures but sparsity, packing and growth must be controlled in terms of m independently of n. The second uses Hajnal's inequality for intersections of maximum independent sets and Szykuła's avoidance lemma at each defect above d.

## Branch / PR

Work in progress on dense-avoid-compress. No submission yet.
