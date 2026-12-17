# Sharp local order transition for arbitrary adder arity

For every integer h>=2 and every fixed finite dimension, the fair binary vector is a strict local maximizer of the Rényi entropy of the sum of h iid copies when 0<alpha<=2. For every alpha>2 and h>=2 it fails to be a local maximizer in sufficiently large odd dimensions. This extends the local comparison and instability for two summands in [Gu, Propositions 5.7 and 5.6](https://arxiv.org/pdf/1809.07364#page=23) to arbitrary h. Gu's [Proposition 3.8](https://arxiv.org/pdf/1809.07364#page=14) already gives a global result at order two; no new global statement there or elsewhere is claimed. This proof does not give a dimension-uniform neighborhood. It does not concern order zero, at which local strictness is impossible on full support.

## Binomial escort variance

Take the one-column fair escort K, with probability proportional to binom(h,k)^alpha. Put c=h/2 and sigma^2=Var(K). Detailed balance on successive counts is
```
pi(k) (h-k)^alpha = pi(k+1) (k+1)^alpha.
```
Multiplying by the centered count and shifting the index gives
```
E[(K-c)(K^alpha-(h-K)^alpha)] = E[K^alpha].
```
For 1<alpha<=2, the slope of t^alpha across a symmetric interval about c is at most alpha c^(alpha-1) by concavity of t^(alpha-1). Thus 2 alpha c^(alpha-1) sigma^2 >= E K^alpha > c^alpha, with the last strictness by Jensen. For 0<alpha<1, convexity of t^(alpha-1) reverses the slope inequality (the derivative singularity at zero is integrable); the reverse strict Jensen inequality gives 2 alpha c^(alpha-1) sigma^2 <= E K^alpha < c^alpha. In particular alpha h A is strictly above one for 1<alpha<=2 and strictly below one for 0<alpha<1, where A=4 sigma^2/h^2.

The variance is strictly decreasing in alpha since its derivative is the covariance of (K-c)^2 with log binom(h,K); one strictly increases with |K-c| and the other strictly decreases. At alpha=1, A=1/h. At alpha=2, Vandermonde's identity identifies the escort as the hypergeometric number from the first h among h sampled from 2h, giving A=1/(2h-1).

## Hessian and entropy sign

For an input density 1+g around fair, expand the normalized output power E R^alpha under the product escort. If a_j is the conditional moment of j specified row signs given one column count, then E a_1=0, E a_1^2=A, and E a_2=B=(h A-1)/(h-1). Reflection in each output coordinate makes distinct nonconstant Walsh directions orthogonal in the Hessian, and all their first derivatives vanish. The eigenvalue for a Walsh direction on s>=1 coordinates is
```
lambda_s = alpha h [ (alpha-1) h A^s + (h-1) B^s ] .
```
Indeed the square of the first derivative of R contributes h^2 times A^s, and its second derivative has mean h(h-1)B^s. These formulas concern the input probability ratios relative to fair; the common positive normalization does not affect the signs.

For 1<alpha<=2 the variance comparison gives -A<=B<0, so
```
lambda_s >= alpha h A^(s-1) [(alpha-1)h A+(h-1)B]
           = alpha h A^(s-1)(alpha h A-1)>0.
```
Since maximizing Rényi entropy is minimizing the power at these orders, this gives strict local maximality. For 0<alpha<1 we have 0<B<A and the inequality is reversed, giving lambda_s<0, which again gives a strict local entropy maximum. At alpha=1 the entropy Hessian is the negative limit of lambda_s/(alpha-1); for s>=2, B vanishes to first order and the limit is positive. For s=1, the Jensen gap in the escort variance inequality gives
```
(h alpha A-1)/(alpha-1)
 >= (E_alpha K^alpha - c^alpha)/[(alpha-1)c^alpha]
    -> (E_1 K log K - c log c)/c > 0
```
as alpha decreases to 1. The derivative from the escort probabilities in the numerator is zero because E_alpha K=c for every alpha. Differentiating through alpha and the input is justified on the strictly positive output neighborhood. This proves strictness at Shannon order also.

For alpha>2, A<A_2 so B<-A. On odd degrees s sufficiently large the negative term lambda_s dominates and yields a direction of increasing entropy. Thus two is the sharp upper order for a local guarantee across all dimensions, for every fixed adder arity. The proof is analytic and not independently reviewed or Lean-checked.
