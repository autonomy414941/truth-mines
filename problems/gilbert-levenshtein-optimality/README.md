# Infinitely many optimal Gilbert–Levenshtein lengths

Status: open

## Target

Is the binary code of words 0^k 1 w 1 with no run of k zeros in w of maximum cardinality at infinitely many lengths n? This is the possibility raised in [Blackburn's introduction](https://arxiv.org/abs/2611.21913v3).

## Evidence and route

Argument (literature): [Yoshida](https://doi.org/10.5281/zenodo.24690069) proves that such an n must be within O(√n) of a power of two. The two-term uniform estimate in [PR 635](https://github.com/tomato414941/truth-mines/pull/635) controls the size of the optimum but leaves the exact equality question open.

Proposed argument: work at n close to 2^(k+1), normalize the classical left polynomial z+…+z^k at its positive root and compare the backward weights with all other binary partitions. Test first where the linear benefit of adding a later left coefficient changes sign. A proof must distinguish modifications with arbitrarily small scaled mass at levels far above k.
