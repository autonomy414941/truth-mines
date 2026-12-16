# Stanovnik's conjecture on short overlaps

Status: solved

## Target and result

Lean: [PR 649](https://github.com/tomato414941/truth-mines/pull/649) proves the conjecture in [Stanovnik, Section 5.1 between Propositions 10 and 11](https://doi.org/10.1007/s12190-025-02441-z). For every alphabet size q≥2 and 1≤k<n, a code with no prefix-suffix overlap of length 1 through k has size at most q^n k^k/(k+1)^(k+1). The theorem ShortOverlaps.stanovnik uses the literal finite code and gives the inequality after clearing denominators. All seven selected modules built and passed compiled proof and axiom checks. The static submission checks passed. OpenAlex rate-limited the searches.

Argument (literature): [Yang and Ding, Theorem 5.2](https://doi.org/10.1587/transfun.2025EAL2050) bound a specific construction with equal first parts. Stanovnik's Proposition 9 attains the claimed bound whenever k+1 divides q.

## Proof

Lean: at each length up to k, split the words with no earlier right prefix or left suffix into the left and right classes, assigning left to the words that are prefixes of the given code. Right prefixes are disjoint events, as are left suffixes. A right prefix and a left suffix cannot intersect in a positive number of positions since that common word should have been classified at its length. Inclusion-exclusion minus the zero count for length k shows that the normalized count of the words avoiding all forbidden ends is the mass of products L_i R_j with k<i+j≤n, evaluated at 1/q. At the positive root of either side the total scaled mass for i+j>k equals qt−1. Bernoulli's inequality at kqt/(k+1) yields the conjectured constant.

## Next

The fixed-alphabet sharp asymptotics of the maximum across the whole range of k and n are a separate question.

## Branch / PR

short-overlap-bound, [Ready PR 649](https://github.com/tomato414941/truth-mines/pull/649).
