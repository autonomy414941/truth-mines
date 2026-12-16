# Finitely generated synchronizing automata

Status: solved

## Target

Resolve or narrow the n−1 to 3n−5 gap for automata with finitely many factor-minimal reset words. See [Pribavkina and Rodaro, Theorem 4 and Section 9](https://doi.org/10.1016/j.ic.2010.11.020) and [Volkov, B7](https://arxiv.org/abs/2508.15655).

## Central gap

Does finiteness of the set of factor-minimal reset words force a reset of length at most n−1?

## Ruled out

**Computation and Lean.** A binary strongly connected example on four states has threshold four. With states 0,...,3 take a=0013 and b=1232 in image-list notation. Its only factor-minimal reset words are abaa and bbab. Verified by subset BFS, cycle exclusion in the two-subset automaton for minimal factors and independent direct enumeration up to length 12. This rules out n−1.

## Strongly connected family

A search of low-rank second letters led to a general construction. Put n=2d+2, d≥1. On 0,...,2d and a further state T, A decrements with saturation at zero and fixes T. B sends zero to d, 1,...,d and T to 2d, d+1 to T, and d+2,...,2d to d. Lean proves shortest reset length n, finite generation and strong connectivity for all d≥1. The four-state witness is d=1.

## Proof

After B the relevant pairs are {d,2d} and {T,2d}. A gap of d−1 A's between B's forces the second pair, smaller gaps force the first pair, and intermediate gaps d,...,2d−1 can collapse the second. Lean proves a word resets if and only if it contains one of A^d B A^(2d), B A^j B A^(2d) for j+1<d, and B A^(d−1) B A^j B for d≤j<2d.

All four modules passed compiled verification. Direct search up to n=7 found no binary threshold above n. We enumerated one representative of each single-letter conjugacy type for the first letter, then all second letters, omitting permutation letters and those with only one periodic point. Finiteness was checked by taking the set of pairs of images from a single letter and from the full state set, reading a common suffix until the smaller becomes a singleton while the larger does not, and testing for cycles on a path to such an event.

## Next

The proposed universal n−1 bound is refuted. The exact maximum remains open. Seek a general upper bound closer to n or an example exceeding n.

## Branch / PR

First turn. [Ready PR #633](https://github.com/tomato414941/truth-mines/pull/633) on `finitely-generated-reset`.
