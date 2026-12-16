# Tensor universality and optimal-degree bounds in terms of subrank

Status: solved

## Target and change of direction
[Chen–Ye, Conjectures 8.1 and 8.2](https://arxiv.org/abs/2506.16132) concern bounds in terms of subrank. Literature checked by argument. [Their later paper, Theorems 1.2 and 1.3](https://arxiv.org/abs/2510.27387) already settles the geometric-rank and stability formulations. For order n+1 its Corollary 6.3(a) still gives exponent n² for partition rank over arbitrary fields. Recent comparison via geometric or analytic rank suffices over perfect fields. The imperfect case matters because uniform linear descent fails there in general (PR #662). Target a direct n-th degree partition-rank bound for all infinite fields.

## Central gap
Lean. If r vectors per input never give r^n independent outputs, the generic output columns have a polynomial dependence. Pick a column u with coefficient nonzero at some base point. Center the coefficients by subtracting their values at that point. Mixed differentiation once in each variable belonging to u gives the original tensor times a scalar on the constant-coefficient side. The product rule on the centered side gives partition terms over the base field. For a given nonempty set S of derivatives on the coefficient, the column must agree with u outside S, so at most r^|S| terms survive. A truncated geometric series kills the entire pivot contribution, giving PR ≤ (r+1)^n − 2^n with no perfection or characteristic assumption. Independence gives every restriction of side r by choosing just the output map, hence subrank ≥ r.

## Results
Lean checks PR + 2^n ≤ (subrank + 2)^n and a diagonal of size r^n−1 with full partition rank and no independent box of side r. The same polynomial dependence method also works when labels are shared across inputs and columns use increasing n-tuples. Lean gives PR + 2^n ≤ binom(t+n,n) if there is no independent list of t vectors with independent outputs at the increasing tuples (input dimension at least t). The code also sharpens [Chen–Ye, Theorem 1.5(b)](https://arxiv.org/abs/2510.27387) over every infinite field by proving an ordered multilinear Ramsey dichotomy, including the alternating case. For n inputs and s,t the two target dimensions, both ordinary and alternating Ramsey upper bounds have order O_n(s^(n−1) t^n) over infinite fields, matching their Proposition 1.6 in order in the alternating case. This uses actual multilinear and alternating maps for coordinate spaces. Equal input dimensions suffice by restriction. These proofs avoid linear descent. Finite fields are outside the formal upper bounds.

## Verification and PR
Lean. [PR #687](https://github.com/tomato414941/truth-mines/pull/687), all 14 modules and 40 public theorems passed compiled verification and the submission gate. The final prior-art query completed across applicable registries.
Computation. Reconstructed the mixed coefficient from all allowed terms on 320 small examples using square-zero perturbation variables in characteristics 2, 3, 5 and 11. The box and ordered counts agreed with the stated bounds.
