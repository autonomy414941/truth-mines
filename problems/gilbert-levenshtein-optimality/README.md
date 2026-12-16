# Infinitely many optimal Gilbert–Levenshtein lengths

Status: solved

## Target and result

[Blackburn, introduction, pp. 2–3](https://arxiv.org/abs/2611.21913v3) raises the possibility that the classical binary non-overlapping code has maximum size for infinitely many lengths. [Yoshida, sparsity corollary](https://doi.org/10.5281/zenodo.24690069) requires an optimal length to be within O(√n) of a power of two.

Lean: [PR 645](https://github.com/tomato414941/truth-mines/pull/645) proves exact optimality at every n = 2^(k+1) − 1000k − 1 for k≥10^9, and infinitude of the lengths. ClassicalLengths.gilbert_optimal and infinitely_many_optimal use the actual set of words 0^k 1 w 1 with no k consecutive zeros in w, and maxNonOverlappingCard over all binary non-overlapping codes. The threshold and the offset are conservative. The build, compiled proof and axiom audit on all 38 selected modules, and static checks passed. Only standard axioms occur in the headline theorems. OpenAlex rate-limited the literature queries.

## Proof

Lean: Count, Renewal, Variation, Sign and Extension control all profiles with left counts one through k. After rescaling at the classical root, the coefficient sequence of (2x−1)/(1−x−…−x^k)² is nonpositive through the necessary distance. Triangular convolution transfers the sign to the full change in the objective.

Lean: Localization, Reduction and Average show that an improvement with a first earlier departure r, oriented so level two goes left, would have 9/10≤nd≤11/10 at its own half-cutoff root t=(1+d)/2. Its product layers have total mass d and their average backward weight must exceed M−d/1000 for M=1/2+((k−1)/2+10^−6)d.

Lean: Short and Far handle r≤16 and r+22≤k, respectively. In the remaining range, Surplus keeps the deficit M−W_j at least X_j+d/10 on a block of r distances, where X is the left residual mass. Reserve and Ramp increase the surplus to 8d when the final right residual mass is below 1/20. Window, Block and Payment pay for older terms with the drop of a moving sum of capped residual masses. Thus W_j≤M−d/50 at all j≥r+2, and Finish bounds the mass of the exceptional layers near distance zero. The layer at zero vanishes by oddness of n.

The attached log records the exploratory estimates. The constants above describe the final proof.

## Branch / PR

classical-optimal-lengths, [Ready PR 645](https://github.com/tomato414941/truth-mines/pull/645).
