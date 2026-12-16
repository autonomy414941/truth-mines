# Weakly monotonic automata

Status: open

## Target

Close the gap in [Volkov, B5](https://arxiv.org/abs/2508.15655) for automata whose letters are nondecreasing or nonincreasing with respect to a common linear order. The recorded general upper bound is n(n−1)/2. The lower bound 2n−3 at n≡3 mod 4 is known to give an upper bound when a decreasing bijection is present.

## Central gap

Obtain the sharp linear upper bound without assuming any bijective letter. Check current literature for later progress.

## Ruled out

No exclusions yet.

## Upper proof

Track a single endpoint together with the parity of the number of decreasing letters. In a strongly connected automaton a reset is forced by reaching the opposite extremum with the appropriate sign. Use two starting configurations and two target configurations to save three vertices. In the general case send each endpoint to the sink component before synchronizing that component.

Lean checked the 2n−3 upper bound for the full class, with all four modules passing compiled audit.

## Next

Finite search over all pairs of weakly monotonic letters at each n from 2 to 8 confirms the maximum and suggests attainment even outside the previously reported residue class. To give the exact extremum for every order prove the following unified construction. On 0,...,n−1 take a fixing 0 and 1 and decrementing larger states, and b sending 0 to n−1, 1 to 1, all others to 0. Track the pair consisting of the two extremes, with stages {0,j} and {1,j}. A potential is n−2+j in the first stage and j−1 in the second.

## Branch / PR

First turn. Local branch `weak-monotonic`.
