# Stanovnik's conjecture on short overlaps

Status: open

## Target

For every alphabet size q≥2 and 1≤k<n, prove that a code with no prefix-suffix overlap of length 1 through k has size at most q^n k^k/(k+1)^(k+1). [Stanovnik, Section 5.1 after Proposition 10](https://arxiv.org/abs/2411.02899) asks for this upper bound. [Yang and Ding, Theorem 5.2](https://doi.org/10.1587/transfun.2025EAL2050) concern a specific construction. The fully non-overlapping case is k=n−1.

## Strategy

Argument, awaiting formalization. For each length up to k, split the words with no earlier right prefix or left suffix into the left and right classes, assigning left to the words that are prefixes of the given code. Right prefixes are disjoint events, as are left suffixes. A right prefix and a left suffix cannot intersect in a positive number of positions since that common word should have been classified at its length. Inclusion-exclusion shows that the normalized count of the words avoiding all forbidden ends is the mass of products L_i R_j with k<i+j≤n, evaluated at 1/q. At the positive root of either side the total scaled mass for i+j>k equals qt−1. This gives the proposed bound by maximizing (qt−1)/(qt)^(k+1). Check a general code and all n, including n<2k, in Lean.
