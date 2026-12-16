# Weakly monotonic automata

Status: solved

## Target

Close the gap in [Volkov, B5](https://arxiv.org/abs/2508.15655) for automata whose letters are nondecreasing or nonincreasing with respect to a common linear order. The recorded general upper bound is n(n−1)/2. The lower bound 2n−3 at n≡3 mod 4 is known to give an upper bound when a decreasing bijection is present.

## Central gap

Resolved. The maximum is 2n−3 for every n≥2, already with two letters. The terminology here is B5, unrelated to the use of “weakly monotonic” for a chain of stable relations.

## Ruled out

**Argument.** No improvement to 2n−4 is possible even for two letters without a bijection, for any n≥4. The explicit witness below was also checked in Lean.

## Upper proof

Track a single endpoint together with the parity of the number of decreasing letters. In a strongly connected automaton a reset is forced by reaching the opposite extremum with the appropriate sign. Use two starting configurations and two target configurations to save three vertices. In the general case send each endpoint to the sink component before synchronizing that component.

Lean checked the 2n−3 upper bound for the full class, with all four modules passing compiled audit.

## Matching examples

Exhaustive search over unordered pairs of weakly monotonic letters on a fixed chain at n=2,...,8 gives maxima 1,3,5,7,9,11,13. Lean now establishes a matching construction for every order. On 0,...,n−1 take a fixing 0 and 1 and decrementing larger states, and b sending 0 to n−1, 1 to 1, all others to 0. Track the pair consisting of the two extremes, with stages {0,j} and {1,j}. A potential is n−2+j in the first stage and j−1 in the second.

Each step drops the potential by at most one. The word a^(n−2) b a^(n−2) resets to 1. The final five modules passed compiled audit.

## Next

The extremal problem as stated is closed. The witness has a sink at 1. The maximum restricted to strongly connected examples could have a different dependence on the order.

## Branch / PR

First turn. [Ready PR #622](https://github.com/tomato414941/truth-mines/pull/622) on `weak-monotonic`.
