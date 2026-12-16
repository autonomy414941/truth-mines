# Tensor universality and optimal-degree bounds in terms of subrank

Status: open

## Target and change of direction
[Chen–Ye, Conjectures 8.1 and 8.2](https://arxiv.org/abs/2506.16132) concern bounds in terms of subrank. Literature checked by argument. [Their later paper, Theorems 1.2 and 1.3](https://arxiv.org/abs/2510.27387) already settles the geometric-rank and stability formulations. For order n+1 its Corollary 6.3(a) still gives exponent n² for partition rank over arbitrary fields. Recent comparison via geometric or analytic rank suffices over perfect fields. The imperfect case matters because uniform linear descent fails there in general (PR #662). Target a direct n-th degree partition-rank bound for all infinite fields.

## Central gap
Argument to formalize. If r vectors per input never give r^n independent outputs, the generic output columns have a polynomial dependence. Pick a column u with coefficient nonzero at some base point. Center the coefficients by subtracting their values at that point. Mixed differentiation once in each variable belonging to u gives the original tensor times a scalar on the constant-coefficient side. The product rule on the centered side gives partition terms over the base field. For a given nonempty set S of derivatives on the coefficient, the column must agree with u outside S, so at most r^|S| terms survive. This predicts PR ≤ (r+1)^n − 1 with no perfection or characteristic assumption. Independence would give every restriction of side r by choosing just the output map, hence subrank ≥ r.

## Next
Verify the polynomial dependence step, the count, and the connection with ordinary subrank in Lean.
