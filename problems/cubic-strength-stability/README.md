# Cubic strength under scalar extension in large characteristic

Status: solved

## Target

[Lampert–Ziegler, Conjecture 1.6](https://arxiv.org/pdf/2205.05329#page=3) and [Bik–Draisma–Lampert–Ziegler, Question 1.8](https://arxiv.org/pdf/2502.10007v2#page=3) ask for linear bounds on strength, and on the number of generators from the derivative space, in terms of strength over the algebraic closure or border strength.

## Result

Lean. For every prime p greater than three, stability of cubic strength over a fixed field K of characteristic p is equivalent to finite generation over K^p. A list of r generators suffices for comparison factor 3^(r+1). For every field failing the condition and every m, some cubic on N=p^(3m) variables has strength at least N/2 and strength over the closure at most N(27/32)^m. The counterexample theorem specializes to the same field of rational functions in countably many variables for every proposed constant. This disproves the conjecture within the stated characteristic range.

Lean. On the common kernel of the linear forms G(x)-G(-x) associated to generators G of degree at most two, all generated polynomials are even. A cubic vanishes there. Division by linear equations realizes the product definition of strength. Thus the same examples also require more than any fixed multiple of their strength over the closure in low-degree generators, including the derivative span. Argument. Border strength is at most strength over the closure, so both linear bounds in Question 1.8 fail.

## Proof

Lean. Choose independent p-th roots and write P(x)=D(x³) on the generated field L/K with D linear and D(1)=1. Polarization and inversion give the dimension bound via a perfect pairing. In the tensor product the differences of the two copies of each root generate the extended algebra and have zero p-th power. Products of three elements of degree above one third of the top vanish. The affine weights from 2 to 1 give the exponential tail bound. For the converse use the same polynomial lift on all three legs in the simple-extension descent of the slice problem. All statements on strength use actual multivariate polynomials.

## Prior art

Argument. [Bik–Draisma–Snowden, Example 3.4](https://arxiv.org/pdf/2401.02067#page=8) has degree equal to characteristic. [Chen–Ye, Theorem 1.5](https://arxiv.org/pdf/2605.04859#page=3) covers perfect infinite fields. The earlier characteristic-two slice example does not meet the characteristic condition or allow cubic polarization. The polynomial bounds in Bik et al. are unaffected.

## Branch / PR

[Ready PR #648](https://github.com/tomato414941/truth-mines/pull/648) on cubic-strength-stability. All 12 scoped modules passed the build, compiled verification of 51 public theorems and static submission checks. OpenAlex was rate limited during the prior-art checks.
