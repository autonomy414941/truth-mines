For every fixed 0<alpha<1, there is a finite-dimensional iid two-adder
input whose output Renyi entropy strictly decreases if one bit of the
input is replaced by a fair independent bit. This is not a counterexample
to the global uniform-maximizer conjecture.

Use one prefix block consisting of the union of A={(0,u,0)} and
B={(1,0,v)} with u,v in {0,1}^k. Put uniform weight on the union and
give r sign + on A and - on B. Sums of the two types separately are
distinguished by the sum in the tag coordinate. With unnormalized atom
weight one, either same-type sum family has total Q^alpha mass
L=(2+2^alpha)^k. Cross-type sums are individually unique up to summand
order, so their total mass is M=2^alpha*4^k. For the row average
conditional bias T=E[r(X)|S], the unnormalized escort forms have
E(T^2)=2L and E(r(X)r(Y))=2L-M.

Use two independent copies of the prefix block, and the product r of
the two signs. Escort weights and the two quadratic forms tensorize.
So the ratio of the latter form to the former is
R=(1-M/(2L))^2, which diverges with k for all alpha<1. For last-bit
conditional bias epsilon*r, set s=2epsilon E[r(X)|S] and
t=epsilon^2 E[r(X)r(Y)|S]. Its conditional pmf is
((1-s+t)/4,(1-t)/2,(1+s+t)/4). Expand the negative power sum around
epsilon=0. Up to a common positive normalization, the epsilon^2
coefficient is
alpha(1-alpha)4^(1-alpha) E(T^2)
  - (alpha/2)(4^(1-alpha)-2^(1-alpha)) E(r(X)r(Y)).
All force constants are positive. For R large this coefficient is
negative, giving strictly increased Renyi entropy for sufficiently
small nonzero epsilon versus the fair-last-bit input.

Gu's [Conjecture 5.4](https://arxiv.org/abs/1809.07364) concerns
the global uniform maximizer, not monotonicity of a single-coordinate
fairing operation. The example rules out the latter proof strategy,
even in the two-adder case. Review of the construction and the
quadratic reduction is pending.
