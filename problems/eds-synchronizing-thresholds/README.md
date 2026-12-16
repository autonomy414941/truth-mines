# Fixed-alphabet and strongly connected reset thresholds in EDS

Status: open

## Target

Determine lower and upper bounds for the maximum reset threshold of synchronizing n-state DFAs whose transition monoid M = T(A) lies in EDS (<E(M)> in DS), specifically for fixed alphabet size and for strongly connected synchronizing DFAs ([Volkov, Item B3](https://arxiv.org/abs/2508.15655); general upper bound n(n - 1)/2 by Almeida and Steinberg 2009).

## Verified structural criteria and families

- **Argument (0-injective criterion).** Any DFA with a zero state z_0 whose letters are injective outside preimages of z_0 has commuting idempotents (<E(M)> = E(M) in Sl subseteq DS), hence lies in EDS.
- **Computation and argument (Vorel tail obstruction in EDS).** Vorel's tail attachment A(k, r) on almost-permutation automata ([Ananichev, Lemma 2.1](https://arxiv.org/abs/1701.07954)) lies in EDS for k = 1 and leaves EDS for k >= 2 (checked for m in {3, 4}, k in {2, 3}), because partial drain followed by tail rescue creates rank-(N - 1) idempotents with partially overlapping kernels.
- **Computation and argument (strongly connected binary band-idempotent family).** The binary family Ladder_n on {0, ..., n - 1} with a = (0 1)(2 3)... and b: 0 -> 1, (1 2)(3 4)... is strongly connected, orientation-reversing on the folded cycle, satisfies <E(M)> = E(M) of size binom(n + 1, 2) (checked for 3 <= n <= 9), and has rt(Ladder_n) = 2n - 3.
- **Computation (small-n maxima).** Exhaustive 2-letter search on n = 3, 4 in EDS gives max reset threshold 3, 6 overall and 3, 5 for strongly connected DFAs; exhaustive 3-letter strongly connected search on n = 4 also gives 5 < 6.

## Next

Determine whether strongly connected synchronizing DFAs in EDS admit an upper bound strictly below n(n - 1)/2 via the augmentation composition series, or whether a non-Vorel construction achieves quadratic reset threshold under fixed alphabet or strong connectivity.
