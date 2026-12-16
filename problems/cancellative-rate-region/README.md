# Asymmetric nonadaptive zero-error region of the binary multiplying channel

Status: open

## Target

Determine the nonadaptive zero-error region for Blackwell's binary multiplying channel, equivalently the possible pairs of exponential sizes of two cancellative families. For background see [Tolhuizen (2000)](https://doi.org/10.1109/18.841182), [Gu and Shayevitz (2021), Theorems 2 and 4](https://www.mdpi.com/1099-4300/23/11/1518), [Fang and Huang (2026)](https://arxiv.org/abs/2609.01483).

## Central gap

The product bound |𝒜| |ℬ| ≤ 2.25ⁿ settles the symmetric rate. The known inner bound uses weight p and q families cut by qn and pn independent parity checks, respectively, and time sharing. This leaves an asymmetric tradeoff open. The linear order as one rate tends to one is now settled, with the coefficient still between the inner bound and 101/42.

## Ruled out

- Argument: closing the sum-rate bound alone does not determine the asymmetric region. At the endpoint with |ℬ| = 2ⁿ every coordinate must be visible to family ℬ, forcing |𝒜| = 1.

- Lean: a logarithmically divergent ratio of the first rate to the deficit of the second is impossible without feedback. The linear estimate holds even before taking the closure.

## Next

The nonadaptive corner is linear up to constants. The sharp coefficient and the full region remain open. Consider a joint induction that uses the second decoding condition throughout. The one-sided generating polynomial upper bound also appears to have a matching asymptotic construction using random linear codes and their information sets.

## Branch / PR

`cancellative-rate-region`, [PR #595](https://github.com/tomato414941/truth-mines/pull/595) merged. All six scoped modules passed local build and compiled audit, static gate passed.

## Weighted induction

Varying the odds of a single mask leaves a singular entropy derivative at the one-way endpoint. A different approach gives a finite linear slope directly. Let X and Y be the generating polynomials of the two families. Assume only that for each fixed b in the second family, a ∖ b determines a. Split at a coordinate into slices of weights u,v and w,z, deleting that coordinate. The two slices on the first side each cancel against the zero slice on the second. When the second one-slice is nonempty it cancels against the entire first family with this coordinate deleted, with no duplicates. Thus, for t≥1, M=max(u,v), S=u+v, induction gives Mᵗw ≤ K and Sᵗz ≤ K. By convex interpolation of the two ratios (u+xv)/M and (u+xv)/S at S/M=1,2 we get

    X(x)^t Y(y) ≤ max(1+y, (1+x)^t(1+y/2^t))^n

for 0≤x≤1 and y≥0, even with separate coordinate weights. Use t=7/4, x=449/1600, y=1 for factor 2. Now impose cancellation in the other direction, giving 2^|a| |ℬ| ≤ 2ⁿ for every a. As x^6 ≥ 2^(-11), this implies 42 log₂ |𝒜| ≤ 101 (n−log₂ |ℬ|). Checked in Lean as `TruthMines.Cancellative.Decodes.weighted`, `corner_bound_nat` and `no_feedback_corner`.

## Fixed weight and weighted partition functions

Another major part of the rate question is the maximal product when both parties have exactly k silences among n positions. [Janzer (2018), Figure 1 and Uniform constructions](https://arxiv.org/abs/1708.02833) compares the known lower bound from Tolhuizen with upper bounds for arbitrary pairs. For symmetric families the correct exponential rate is already known by Frankl–Füredi. The entire density curve for different families is now established.

New strategy. For each coordinate use a common weight w for presence on either side, and weights x,y for absence on the two sides. Normalize w+x+y=2, all weights nonnegative, w≤1. Claim the product of the two partition functions is at most 1. At all w=1 this follows by assigning probability x of absence in the first projected word and y in the reverse projection. For each fixed opposite set the projected words have total probability at most one by injectivity. The two probabilities multiply to the product of the individual message weights because x+y=1. Use Cauchy–Schwarz.

For a coordinate with w<1, write the product as (wA+xB)(wC+yD). By induction BD≤1 and (A+tB)(C+(1−t)D)≤1 for every t in [0,1]. These are the boundary values and imply the same for all allowed w,x,y by interpolating along a line keeping one factor constant. This gives a fully elementary proof. Taking common inclusion activity z between 0 and 2 yields the sharp upper bound (1+z/2)^(2n), and optimizing for k-uniform families matches Tolhuizen to subexponential factors.

[PR #608](https://github.com/tomato414941/truth-mines/pull/608) on uniform-cancellative-pairs, merged after approval with all 13 affected modules verified. In Lean, TruthMines.Cancellative.Density.uniform_rate proves (ln cₖ(n))/n tends to 2(h(p)−p ln 2) for k/n tending to p and eventually 2k≤n. Here cₖ(n) is the maximum product for two k-uniform families. The finite error at the actual density is at most 2 ln(4(n+1)). The proof includes a count of the matching parity-check construction.

## Asymmetry near the maximum product

Now study the support function H(s) of the nonadaptive zero-error region with weights 1+s,1−s, in nats. The product theorem fixes H(0)=ln(9/4), but leaves open whether distinct asymmetric rates could attain it. The aim is H(s)−H(0) of order s² by a stability argument for the noisy-union inequality, with a matching order from unequal parity-check layers. The coordinate remainders for absence probability x are expected to control x(1−2x)². This should exclude a linear segment at maximal sum and determine the local order of the loss for a prescribed imbalance.

Computation: a search over affine inner codes of at most five bits, followed by random parity checks charged for the shortfall in projection rank, gave no gain at the sampled weights over time division and the Tolhuizen curve. Numerical support maximization via one-step weighted projections matches the unoptimized-in-time noisy-union approach at the tested weights, with a gap of order s² above Tolhuizen.
