# Finitely generated synchronizing automata

Status: open

## Target

Resolve or narrow the n−1 to 3n−5 gap for automata with finitely many factor-minimal reset words. See [Pribavkina and Rodaro, Theorem 4 and Section 9](https://doi.org/10.1016/j.ic.2010.11.020) and [Volkov, B7](https://arxiv.org/abs/2508.15655).

## Central gap

Does finiteness of the set of factor-minimal reset words force a reset of length at most n−1?

## Ruled out

**Computation.** A binary strongly connected example on four states has threshold four. With states 0,...,3 take a=0013 and b=1232 in image-list notation. Its only factor-minimal reset words appear to be abaa and bbab. Verified by subset BFS, cycle exclusion in the two-subset automaton for minimal factors and independent direct enumeration up to length 12. This rules out n−1.

## Strongly connected family

New direction after a search of low-rank second letters. Put n=2d+2, d≥1. On 0,...,2d and a further state T, A decrements with saturation at zero and fixes T. B sends zero to d, 1,...,d and T to 2d, d+1 to T, and d+2,...,2d to d. Computation through d=10 indicates shortest reset length n and finite generation. The four-state witness is d=1.

## Next

Prove the exact generating set. After B the relevant pairs are {d,2d} and {T,2d}. A gap of d−1 A's between B's forces the second pair, smaller gaps force the first pair, and intermediate gaps d,...,2d−1 can collapse the second. The expected generators are A^d B A^(2d), B A^j B A^(2d) for j+1<d, and B A^(d−1) B A^j B for d≤j<2d.

## Branch / PR

First turn. No submission yet.
