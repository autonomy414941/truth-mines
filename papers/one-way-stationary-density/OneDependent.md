# Density estimation for binary one-dependent laws

This note gives a restriction under which the hardness exhibited by the stationary constructions cannot hold. The law need not be stationary. It must be binary and **one-dependent** in the strong sense that, for each i, the variables up through i and the variables from i+2 onward generate independent sigma fields. In particular, one intervening unobserved position separates independent intervals.

**Theorem.** Given access to independent samples from a binary one-dependent law P_n on n bits, one can in uniform polynomial time learn an evaluator which, for a fresh X~P_n, estimates P_n(X) to multiplicative error 1 +/- epsilon with failure probability at most delta (jointly over training and X). The sample and time costs are polynomial in n, 1/epsilon and 1/delta. If P_n is uniformly PPT-samplable this gives a uniform PPT evaluator for fixed constant relative error and any fixed inverse-polynomial failure budget. The conclusion rules out the same-source hardness from the main note in this dependence class, irrespective of whether one-way functions exist. It does not cover arbitrary finitely dependent or larger-alphabet processes.

## A stable signed representation

Represent observations as signs. For each nonempty interval I of positions let rho(I) be E[product of X_i over i in I]. Walsh inversion says
```text
P_n(x) = 2^-n sum_{S subseteq [n]} E[product_{i in S} X_i] product_{i in S} x_i .
```
A set S is uniquely partitioned into its maximal consecutive runs. Its moment factors into the product of rho(I) over the runs I: apply one-dependence at each intervening unused position. This is the same run factorization underlying the determinantal formulas of [Borodin, Diaconis and Fulman](https://dornsife.usc.edu/jason-fulman/wp-content/uploads/sites/224/2023/06/addingalistfinal.pdf).

Define Q_n by the identical formula with estimated rho replaced by any rational array r, without requiring that array to come from a probability law. Q_n can have negative entries; its total mass is one by Walsh orthogonality. For a fixed query x let Z_t be its unnormalized signed weight on the first t sites. In the formula each subset contributing to Z_t either excludes t or ends in a run interval [l,t] and excludes l-1 if that site exists. This gives
```text
Z_t = Z_(t-1) + sum_{l=1}^t r([l,t]) (product_{i=l}^t x_i) Z_(l-2)
```
with Z_(-1)=Z_0=1. Compute Q_n(x)=2^-n Z_n by this quadratic recurrence. If r uses a common empirical denominator T, all arithmetic can be done with polynomial bit length (denominator dividing T^n before the outer 2^n).

Let e be the sum over all intervals I of |r(I)-rho(I)|. Then
```text
sum_x |Q_n(x)-P_n(x)| <= product_I (1 + |r(I)-rho(I)|) - 1 <= exp(e)-1 .
```
To see the bound, expand each run factor r(I)=rho(I)+(r(I)-rho(I)) in the subset sum and group terms by the set E of error runs. The empty error set is exactly P_n. Any fixed nonempty E consists of disjoint intervals separated by at least one unused site. Force each immediate neighbor of E outside E to be absent from S. The leftover sites split into contiguous free segments. Summing over extra unmarked runs independently in each free segment gives its **true** unnormalized probability, because all unmarked factors are rho and the excluded boundary sites separate runs. In particular each factor is nonnegative even though some rho(I) are negative. After restoring the uniform multiplier, each segment contributes its true marginal, each excluded boundary site contributes a uniform factor and each error interval contributes the signed uniform weight of its spin product times its coefficient difference. The L1 norm of this term is at most the product of |r(I)-rho(I)| over the error runs. Summing over compatible E and then over all nonempty sets of intervals proves the bound. This argument needs no determinant condition number and no feasibility projection.

## Statistical and algorithmic consequences

Take r to be the empirical means of all O(n^2) interval spin products, using the same set of independent samples for the entire array. Prefix spin products evaluate all interval products; Hoeffding's inequality and a union bound over intervals suffice. To get e <= epsilon delta/4 with probability at least 1-delta/2 it is enough to make each moment accurate to epsilon delta/(4n^2), so a polynomial number of samples suffices. For epsilon,delta <=1, on that event exp(e)-1 <=2e. For X~P_n, Markov's inequality applied to |Q_n(X)-P_n(X)|/P_n(X) shows that relative error larger than epsilon has probability at most delta/2. Returning Q_n(X) clipped to [0,1] does not worsen error. This proves the theorem. To estimate log density, use relative error at most 1/2 and approximate logarithms by standard rational arithmetic; return any value on a nonpositive estimate. The good event is strictly inside the main note's three-bit tolerance.

A sampling algorithm can also be learned. Use the same moment array to evaluate signed prefix probabilities at each depth; clip the two child masses at zero and normalize, using an arbitrary transition if both clip to zero. For a prefix history with true child masses (p_0,p_1) and clipped child masses (q_0,q_1), the true history probability times the TV error in the normalized transition is at most |p_0-q_0|+|p_1-q_1|, by the triangle inequality after cross-normalizing. Clipping does not increase these coordinate errors. A sequential hybrid bound thus upper-bounds the TV error of the generated n-bit law by the sum of the L1 errors over the n prefix levels. All levels are bounded by exp(e)-1 using the same training data. Reduce the per-moment tolerance by another factor of n to achieve any requested inverse-polynomial TV error. Use sufficiently many fair bits to round the transition probabilities dyadically with total additional error bounded by the requested tolerance.

## Scope and review

This is a statistical stability result for the known binary run representation, not a new formula for one-dependent processes. It relies on one real moment per contiguous run; a general alphabet or longer dependence radius introduces exponentially many kinds of connected observations. It does not rule out a rapidly mixing or one-dependent construction outside the stated binary class. A finite algebraic sanity check evaluated the run-product difference on all 510 words of lengths one through eight for two signed test arrays (including coefficients of either sign), without assuming validity of either law. That check does not replace a proof certificate. Review should check the normalization of the free segments and look for prior statements of the L1 stability bound or the corresponding learning algorithm.
