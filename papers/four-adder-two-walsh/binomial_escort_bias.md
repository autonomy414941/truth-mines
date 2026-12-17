# Global bias monotonicity for an iid Bernoulli adder

For every integer h>=1 and 0<alpha<=2, the Rényi entropy of Bin(h,p) is symmetric in p and strictly decreases as p moves from 1/2 to 1. Consequently for any finite-dimensional binary **product** input, the coordinatewise sum of h iid copies is maximized in Rényi entropy by fair uniform input, strictly unless all coordinates are fair. The conclusion follows from additivity because each output coordinate is an iid scalar binomial sum and the output coordinates remain independent.

This is a product-input case of [Gu, Conjecture 5.4](https://arxiv.org/pdf/1809.07364#page=21). It is not a monotonicity or concavity theorem for independently varied Bernoulli parameters within a scalar sum. The Shannon case follows already from the [Shepp–Olkin theorem of Hillion and Johnson](https://arxiv.org/abs/1810.09791); their more general problem concerns heterogeneous Bernoulli sums. The order-two fair-maximum comparison is also covered by Gu's Proposition 3.8, and its scalar monotonicity follows directly from the characteristic-function integral for the power sum. We make no priority claim for the scalar comparison.

## A paired tangent inequality

Fix p>1/2, q=1-p. Write pi(k) for the alpha escort of Bin(h,p), and let Y=K/h for K sampled from pi. For alpha positive, pi(k+1)/pi(k)=[(h-k)p/((k+1)q)]^alpha. Summing the detailed-balance identity gives
```
E_pi f(Y)=0,      f(y)=(y/p)^alpha-((1-y)/q)^alpha.
```
Set e(y)=f(y)-alpha(y-p)/(pq), the error relative to the tangent at p. When 1<alpha<=2 the function f is concave on [1/2,1], since
```
f''(y)=alpha(alpha-1)[ y^(alpha-2)/p^alpha - (1-y)^(alpha-2)/q^alpha ]
```
is nonpositive there. Thus e(y)<=0 on this upper half. If 0<alpha<1 the same calculation reverses the sign and gives e(y)>=0 on the upper half.

For all y, the sum of the two errors is
```
e(y)+e(1-y) = (p^(-alpha)-q^(-alpha))(y^alpha+(1-y)^alpha)
              + alpha(p-q)/(pq).
```
For 1<alpha<=2 it is strictly negative, and for 0<alpha<1 strictly positive. To check the first sign, the power sum in y is bounded below by 2^(1-alpha); for the second sign it is bounded above by that same expression. Put t=p-q>0 and s=alpha-1. The required coefficient inequality is equivalent to
```
average_{x uniform in [1-t,1+t]} x^s >= (1-t^2)^s
```
for s>0, and the reversed inequality for -1<s<0. For s>0, average log x >= (1/2)log(1-t^2) by the concave logarithm chord; Jensen for exp then gives the required bound strictly, since 0<1-t^2<1. For negative s, convexity bounds the average x^s by the mean of the two endpoint powers; divide that mean by (1-t^2)^s to get [(1-t)^(-s)+(1+t)^(-s)]/2, strictly below one by strict concavity since 0<-s<1.

The escort mass at k>=h/2 is at least the mass at h-k, since their ratio is (p/q)^(alpha(2k-h)). Pair the errors using the upper-half sign and the strict sign of their sum. As a result E_pi e(Y)<0 for 1<alpha<=2 and >0 for 0<alpha<1. The identity E_pi f(Y)=0 implies E_pi K>hp in the former range and <hp in the latter. The derivative of the log power sum with respect to p is alpha(E_pi K-hp)/(pq), and multiplying by 1/(1-alpha) makes it strictly negative in both cases. At alpha=1 use the known Shannon concavity and symmetry: the binomial entropy is analytic on (0,1) and not constant, so a flat interval on (1/2,1) is excluded and concavity implies strict decrease. Continuity handles p=0,1. The proof is analytic and not independently reviewed or Lean-checked.
