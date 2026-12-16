# Adaptive zero-error capacity of the binary multiplying channel

Status: solved

## Target

Determine whether deterministic fixed-length feedback codes for Blackwell's binary multiplying channel can achieve Shannon's independent-input inner bound with zero error. [Van Overveld (1991), p. 98](https://pure.tue.nl/ws/files/3509975/345254.pdf#page=106) poses this question. [Bloemen (1996), end of §2.7](https://pure.tue.nl/ws/portalfiles/portal/1340998/463500.pdf) reports the belief that the fixed-length zero-error region is strictly smaller than the vanishing-error region. The latter already contains 0.6331358 bits per use symmetrically by #572. The symmetric Shannon inner point is about 0.61695.

## Central gap

Non-inclusion of the full Shannon inner region is proved in #579. The narrower question for the symmetric Shannon point 0.61695 remains open. The first conjecture about strict loss is settled by the symmetric converse in #575.

## Ruled out

- Argument: upper bounds on cancellative pairs apply to nonadaptive codes. Their encoders select complete words before either sees a channel output. Here future inputs may depend on all common outputs.

## Next

For a separate symmetric problem, investigate whether adaptive zero error improves on the nonadaptive rate log₂(3/2). The bound 0.623 in #575 leaves a gap. Numerical optimization over the symmetric one-step rules above appears to stop near 0.62298. Also of interest is the zero-error region near the fully asymmetric corner.

## Branch / PR

- [Merged PR #575](https://github.com/tomato414941/truth-mines/pull/575) on adaptive-zero-error-separation. Symmetric capacity separation.
- [Ready PR #579](https://github.com/tomato414941/truth-mines/pull/579) on zero-error-shannon-exclusion. Negative answer for Shannon's whole region. All eleven changed modules and six downstream importers passed build and compiled axiom audit. The static check passed.

## Checked result

Two local predictors use nonnegative amplitudes, whose squares sum to at most one. For each fixed message at one end the sum of squared path amplitudes over all opposite messages is at most one, since a perfect code always distinguishes them. Thus the sum of products of left and right amplitudes is at most the square root of the product of the alphabet sizes.

Induction gives the reverse bound on any perfect history rectangle of sizes a and b with n remaining steps, namely (ab)^(17/16) times 0.6152^n. Let x be the active fraction within a local history, and c=(1−x)^(17/16), u=x^(17/16) times the output-zero amplitude when active, v similarly for one. It suffices to ensure cc' + uc' + cu' + vv' ≥ 0.6152 for every two active fractions. A 32-vertex polygon checked with exact integers covers the full continuum. Lean proves the symmetric upper bound 0.623 and the resulting gap of at least 0.0101358 from vanishing error.

## Exclusion of an independent point

Lean proves 3R_A + 7R_B ≤ −9 log₂(29/50) ≤ 7.073 with zero error. The independent point with active fractions 31/32 and 1/2 gives more than 7.082. It is also operationally achievable with vanishing error. See the [product-input formula in Bloemen (1996), eq. (1.60)](https://pure.tue.nl/ws/portalfiles/portal/1340998/463500.pdf#page=30).

Use weights L and R with cubic budgets, and sum L²R. At fixed a do the rectangle induction on the right alphabet alone with power 10/9. Set left amplitudes α₀=.782 and α₁=.805. At right active fraction y write c=(1−y)^(10/9), r=y^(10/9). Need c+rβ₀ ≥ 29/50 and α₀²c+α₁²rβ₁ ≥ 29/50 with β₀³+β₁³ ≤ 1. An exact 13-vertex polygon proves the one-step inequalities uniformly. Comparing with the cubic Hölder bound yields the new weighted converse. The inclusion question is resolved independently of whether that converse can be tightened.
