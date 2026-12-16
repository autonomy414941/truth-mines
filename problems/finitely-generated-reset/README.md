# Finitely generated synchronizing automata

Status: open

## Target

Resolve or narrow the n−1 to 3n−5 gap for automata with finitely many factor-minimal reset words. See [Pribavkina and Rodaro, Theorem 4 and Section 9](https://doi.org/10.1016/j.ic.2010.11.020) and [Volkov, B7](https://arxiv.org/abs/2508.15655).

## Central gap

Does finiteness of the set of factor-minimal reset words force a reset of length at most n−1?

## Ruled out

**Computation.** A binary strongly connected example on four states has threshold four. With states 0,...,3 take a=0013 and b=1232 in image-list notation. Its only factor-minimal reset words appear to be abaa and bbab. Verified by subset BFS, cycle exclusion in the two-subset automaton for minimal factors and independent direct enumeration up to length 12. This rules out n−1.

## Next

Prove the two-generator statement for arbitrary lengths, then give examples for all n≥4. A new point maps to the excluded state of each letter, so after a single step the full old automaton remains. Iterating this extension prepends arbitrary words of fixed length to the two generators. Search separately for scalable strongly connected examples or thresholds exceeding n.

## Branch / PR

First turn. No submission yet.
