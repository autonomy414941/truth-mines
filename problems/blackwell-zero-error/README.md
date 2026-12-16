# Adaptive zero-error capacity of the binary multiplying channel

Status: open

## Target

Determine whether deterministic fixed-length feedback codes for Blackwell's binary multiplying channel can achieve Shannon's independent-input inner bound with zero error. [Van Overveld (1991), p. 98](https://pure.tue.nl/ws/files/3509975/345254.pdf#page=106) poses this question. [Bloemen (1996), end of §2.7](https://pure.tue.nl/ws/portalfiles/portal/1340998/463500.pdf) reports the belief that the fixed-length zero-error region is strictly smaller than the vanishing-error region. The latter already contains 0.6331358 bits per use symmetrically by #572. The symmetric Shannon inner point is about 0.61695.

## Central gap

The fixed-length zero-error region is now strictly smaller than the vanishing-error region by the proof in #575. The new upper bound 0.623 still allows the symmetric Shannon point. Either direction of van Overveld’s question is open. To refute inclusion of Shannon’s entire region it would suffice to find an asymmetric independent-input point above a weighted zero-error bound.

## Ruled out

- Argument: upper bounds on cancellative pairs apply to nonadaptive codes. Their encoders select complete words before either sees a channel output. Here future inputs may depend on all common outputs.

## Next

Test unequal exponents for the two path amplitudes and the two rectangle sizes, including highly asymmetric directions. Also try grouping histories over several steps to improve on the one-step game.

## Branch / PR

[Ready PR #575](https://github.com/tomato414941/truth-mines/pull/575) on adaptive-zero-error-separation. All eight Lean modules built and passed compiled axiom audit and the static gate.

## Checked result

Two local predictors use nonnegative amplitudes, whose squares sum to at most one. For each fixed message at one end the sum of squared path amplitudes over all opposite messages is at most one, since a perfect code always distinguishes them. Thus the sum of products of left and right amplitudes is at most the square root of the product of the alphabet sizes.

Induction gives the reverse bound on any perfect history rectangle of sizes a and b with n remaining steps, namely (ab)^(17/16) times 0.6152^n. Let x be the active fraction within a local history, and c=(1−x)^(17/16), u=x^(17/16) times the output-zero amplitude when active, v similarly for one. It suffices to ensure cc' + uc' + cu' + vv' ≥ 0.6152 for every two active fractions. A 32-vertex polygon checked with exact integers covers the full continuum. Lean proves the symmetric upper bound 0.623 and the resulting gap of at least 0.0101358 from vanishing error.

## Candidate exclusion of an independent point

The asymmetric search suggests 3R_A + 7R_B ≤ −9 log₂(29/50) < 7.073 with zero error. The independent point with active fractions 31/32 and 1/2 would give more than 7.082. Use weights L and R with cubic budgets, and sum L²R. At fixed a do the rectangle induction on the right alphabet alone with power 10/9. Set left amplitudes α₀=.782 and α₁=.805. At right active fraction y write c=(1−y)^(10/9), r=y^(10/9). Need c+rβ₀ ≥ 29/50 and α₀²c+α₁²rβ₁ ≥ 29/50 with β₀³+β₁³ ≤ 1. An integer computation finds a 13-vertex polygon. Next formalize these calculations and verify both operational rate statements.
