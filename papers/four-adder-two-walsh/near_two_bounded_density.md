# Dimension-uniform global interval below order two for bounded input density

Fix h>=2 and M>=1. Set C_h=max(h,4) and
delta=[2(1+2C_h)(3/2+h log M)]^(-1).
For every finite n, every input law p with density f=p/U<=M,
and every alpha in [2-delta,2], the Renyi-alpha entropy of the
integer sum of h i.i.d. draws from p is maximized by the uniform
law U on the cube, strictly unless p=U. No assumption on the Walsh
algebra norm, order of Fourier supports, marginal fairness, or
coordinate independence. The unrestricted-density case is open.

Let P=p^{*h}, Q=U^{*h}, R=P/Q, and
Z=sum_y Q(y)^alpha, so nu(y)=Q(y)^alpha/Z. Write
G=E_nu R^2-1 and L_1=E_nu R-1.
We first prove, for every p without the density cap, and 1<alpha<=2,
that G>=0 and L_1>=-C_h G, with G>0 if p!=U.

## The weight is an even positive mixture of exponentials

In one coordinate, Q(k)=2^{-h} binom(h,k). Put x=k-h/2,
c=h/2+1, and s=2-alpha. Up to a positive constant independent of k,
the weight Q(k)^{-s} equals

  [Gamma(c+x) Gamma(c-x)/Gamma(c)^2]^s
  = product_{j>=0} (1-x^2/(c+j)^2)^(-s).

The identity follows from the Euler product for Gamma (or the
finite Euler limit after cancellation). If s>0 each factor is the mgf
of the difference of two independent Gamma variables of shape s and
rate c+j. Their centered independent sum exists in L^2 and almost
surely by summable variances. The mgfs of the partial sums converge
for |x|<=h/2 since c>h/2; uniform integrability follows by taking
a slightly larger power in the same product formula. At s=0 use the
point mass at zero. Thus the weight has a symmetric positive mgf
representation. Taking independent copies gives a product positive
mixture of e^{t dot (y-h/2)} for the cube weight Q(y)^{alpha-2}.

## Weighted Parseval and the loss-versus-gain bound

For a tilt t, set U_t(x)=U(x) exp(t dot (x-1/2)/2) and likewise
p_t(x), where 1/2 denotes the all-half vector. Work with centered
Fourier transforms on x-1/2, so tilting and the hth convolution
commute. Define z=hat p_t/hat U_t almost everywhere over the torus.
Zeros of the denominator are torus-null, since it is a finite
product of single-coordinate nonzero analytic factors. Parseval
with the above law of t gives
G as the integral of (|z|^{2h}-1), and L_1 as the integral of
(Re z^h-1), under the same probability measure proportional to
|hat U_t|^{2h} times the tilt law and normalized torus measure.
This follows because the products in the uncentered squared norm
and cross term are respectively P(y)^2 and P(y)Q(y), with weights
Q(y)^{alpha-2}; their common reference is Q(y)^2.
Absolute convergence follows from finite arrays and Cauchy-Schwarz.

Under simultaneous reflection of t_i and the torus coordinate
xi_i the weight is unchanged, because hat U_t is a product of
even cosh factors in t_i/2+i xi_i. Averaging z over independent such
reflections gives exactly 1, by averaging p over all cube flips.
Therefore one may subtract 2h Re(z-1) from the first integrand,
and h Re(z-1) from the second. For every complex z,

  D(z)=|z|^{2h}-1-2h Re(z-1) >= h|z-1|^2,
  Re(z^h)-1-h Re(z-1) >= -C_h D(z).

First inequality follows from x^h>=1+h(x-1) at x=|z|^2.
For the second inequality write z=r exp(i theta). The radial
term r^h-1-h(r-1) is nonnegative, so the negative remainder is
at most r^h(1-cos(h theta)). If r^h<=2, use
1-cos(h theta)<=h^2(1-cos theta) and
D>=2hr(1-cos theta), giving ratio at most h
(the r=0 case is immediate). If r^h>=2, the remainder is at
most 2r^h whereas D>=(r^h-1)^2, giving ratio at most 4.
Integrability of the linear term also follows by Holder from the
integral of |z|^{2h}. Integrating gives the claimed comparison.
For p!=U, at every fixed finite tilt the transformed difference
p_t-U_t is a nonzero trigonometric polynomial, nonzero on a
positive-measure set; D is strictly positive there. Hence G>0.

## Returning from the quadratic surrogate to entropy

Now use f<=M to get 0<=R<=M^h by the conditional likelihood formula.
On that interval, scalar Taylor with the lower bound on the second
derivative gives
x^alpha >= 1+alpha(x-1)+c_alpha(x-1)^2,
with c_alpha=alpha(alpha-1)M^{-h(2-alpha)}/2.
Using E(R-1)^2=G-2L_1 gives

  E_nu R^alpha-1 >= c_alpha G + (alpha-2c_alpha) L_1
                 >= [c_alpha-C_h(alpha-2c_alpha)] G.

The coefficient alpha-2c_alpha is nonnegative. If d=2-alpha,
1-c_alpha <= (3/2+h log M)d, and alpha-2c_alpha <=2(1-c_alpha).
Thus the bracket is >=1/2 on the stated window. Strictness follows
from G>0. Since E_nu R^alpha is exactly the ratio of power sums for
P and Q, the direction is the claimed entropy direction. The cap
only enters the scalar step: x^alpha has no positive global
quadratic lower coefficient when alpha<2.

Gu, arXiv:1809.07364 Proposition 3.8, proves the unrestricted
order-two endpoint; this result is a quantitative interval. It
strictly broadens the bounded-Walsh-norm hypothesis in our prior
draft, since a uniform bound on f does not bound its Walsh algebra
norm uniformly in dimension. This proof is not independently
reviewed or formalized. The full Gu Conjecture 5.4 remains open.

Each n-dimensional input satisfies M<=2^n, so the same theorem gives
an explicit interval with width of order 1/n for unrestricted inputs
in that fixed dimension. It does not give a positive interval for
unrestricted inputs uniformly over n.

For an example of the difference between the two bounds, in even
dimension n the product over disjoint coordinate pairs of
(-1)^(x_i x_j) is a bounded bent function: all unsigned Walsh
coefficients equal 2^(-n/2). Center and multiply this function by
1/2, then add 1. The resulting density is in [0,2], while the
nonconstant Walsh algebra norm tends to infinity.
<!-- prior-art-terms: {"queries":["Gu Conjecture 5.4 Renyi entropy binary vector sums uniform bounded density order near two gamma mixture weighted Fourier","Bernoulli cube Renyi entropy convolution bounded likelihood ratio weighted Parseval near order two"],"declarations":[],"constants":[]} -->
