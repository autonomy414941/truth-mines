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

`cancellative-rate-region`, [PR #595](https://github.com/tomato414941/truth-mines/pull/595) Ready. All six scoped modules passed local build and compiled audit, static gate passed.

## Weighted induction

Varying the odds of a single mask leaves a singular entropy derivative at the one-way endpoint. A different approach gives a finite linear slope directly. Let X and Y be the generating polynomials of the two families. Assume only that for each fixed b in the second family, a ∖ b determines a. Split at a coordinate into slices of weights u,v and w,z, deleting that coordinate. The two slices on the first side each cancel against the zero slice on the second. When the second one-slice is nonempty it cancels against the entire first family with this coordinate deleted, with no duplicates. Thus, for t≥1, M=max(u,v), S=u+v, induction gives Mᵗw ≤ K and Sᵗz ≤ K. By convex interpolation of the two ratios (u+xv)/M and (u+xv)/S at S/M=1,2 we get

    X(x)^t Y(y) ≤ max(1+y, (1+x)^t(1+y/2^t))^n

for 0≤x≤1 and y≥0, even with separate coordinate weights. Use t=7/4, x=449/1600, y=1 for factor 2. Now impose cancellation in the other direction, giving 2^|a| |ℬ| ≤ 2ⁿ for every a. As x^6 ≥ 2^(-11), this implies 42 log₂ |𝒜| ≤ 101 (n−log₂ |ℬ|). Checked in Lean as `TruthMines.Cancellative.Decodes.weighted`, `corner_bound_nat` and `no_feedback_corner`.
