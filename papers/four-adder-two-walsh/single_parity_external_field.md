# One external field in a pure parity interaction

For four iid binary sign vectors and Rényi order 3/2, consider a law proportional to exp(J product of the signs in a nonempty set S + h x_j), where j belongs to S. The output entropy is at most that with h=0, for |S|>=3, and hence at most that of the uniform input. The comparison to h=0 is strict if h is nonzero. For |S|=1 the uniform maximum is scalar, while comparison to h=0 need not hold. A field outside S factors as an independent biased bit. No assertion for two fields inside S is made here.

The entropy comparison to uniform is a subclass of [Gu Conjecture 5.4](https://arxiv.org/pdf/1809.07364#page=21); the comparison at fixed J is stronger within this subclass. At h=0 the [parity-gated proof](parity_gated_bias.md) applies. At nonzero h,J the three nonconstant Walsh supports are S, {j}, and S minus {j}, with empty intersection, so the parity-gated hypothesis does not give the tilted result. This result does not assume the unrestricted signed-convolution comparison, which is false elsewhere in this draft. The case |S|=2 is a binary Markov tree for the uniform comparison; the fixed-interaction comparison below is only asserted for |S|>=3.

## Reducing the field to three signed-parity norms

Write m=|S|-1 and delta=|tanh J|. At zero field the coordinate j is fair when m>=1. Given its four input bits, the other m columns come from independent parity weights with signs matching those four bits, up to a common sign determined by J. Conditional on their count k, only the number of each sign matters. Let R_0,R_1,R_2 be the sums of the 3/2 powers of the m-column output masses, for sign populations 4:0, 3:1, 2:2, respectively. The desired comparison follows from R_0 >= R_1 >= R_2. In fact, in the output escort (output probabilities raised to power 3/2 and renormalized), the law of |2k-4| is then a nondecreasing likelihood-ratio tilt of the fair single-column escort. The escort is symmetric under k -> 4-k. Reweighting each input by exp(h x_j) multiplies the output masses by exp(h(2k-4))/cosh(h)^4. Thus the ratio of output power sums is the escort expectation of cosh(3 h (2k-4)/2) divided by cosh(h)^6. This expectation is at least the fair single-column escort expectation, whose corresponding ratio is >=1 by the scalar fair-maximum comparison in the [Ehrenfest note](strongly_rayleigh_ehrenfest.md). The scalar comparison is strict for h!=0. For m=1 the other column is a scalar Poisson-binomial; this argument is not used for that case, so the fixed-interaction claim in the opening paragraph is restricted to |S|>=3.

## Comparing the three norms

Use fair output escort weights without normalization, namely (1,8,6 sqrt(6),8,1) per coordinate. At a column count let a_i be the mean product of i distinct, specified input signs under the conditional uniform stack. Define L=product of a_1, M=product of a_2, P=product of a_4, over all m columns. Since a_3=a_1 a_4, the three output density ratios relative to the fair m-column output are
```
r0 = 1 + 6 d M + d^2 P + 4 delta L (1 + d P),
r1 = 1 - d^2 P + 2 delta L (1 - d P),
r2 = 1 - 2 d M + d^2 P,
```
where d=delta^2. These follow by expanding the product of the four row density factors; the elementary symmetric coefficients of the three sign vectors are (1,4,6,4,1), (1,2,0,-2,-1), and (1,0,-2,0,1). Fair escort weights are invariant under flipping the sign of L at fixed M,P. When M!=0, P=1; when L!=0 and M!=0, all columns are extreme and M=P=1. Directly from the five counts, the unnormalized moments are
```
sum P = (6 sqrt(6)-14)^m,
sum M = (2-2 sqrt(6))^m,
sum M^2 = (2+2 sqrt(6)/3)^m,
sum_{P=+/-1} L^2 = (6^m +/- (-2)^m)/2.
```
All sums here are weighted by the unnormalized escort. The subset of all-extreme columns has weight 2^m and L^2=1.

Let phi(x)=x^(3/2). For 0<=|a|<=b the symmetric difference (phi(b+a)+phi(b-a))/2-phi(b) lies between 3a^2/(8 sqrt(b)) and a^2/(2 sqrt(b)); the lower bound follows by convexity of phi'', and the upper bound follows from
phi(b+x)<=phi(b)+phi'(b)x+x^2/(2 sqrt(b)) for x>=-b. For the latter, with t=sqrt(1+x/b), the excess over the tangent equals b^(3/2)(t-1)^2(t+1/2), and t+1/2<=(t+1)^2/2. Boundary cases follow by continuity.

Put A=(1+d)^2/sqrt(1+d^2), B=(1-d)^2/sqrt(1-d^2), with the continuous B=0 at d=1. In R_0-R_1 the difference of the two base terms 1+d^2 P and 1-d^2 P contributes nonnegatively because sum P>0. The added 6d M in the center of r0 changes its contribution by at least 9d sqrt(1+d^2) sum M, by the tangent bound. For the symmetric increments apply the lower bound to r0, omitting the nonnegative increment on the all-extreme subset, and the upper bound to r1. Writing W_+,W_- for the two sums of L^2, this gives at least
```
d [(6A-2B) W_+ + (6B-2A) W_- - 6A 2^m].
```
Since 1<=A<=4, 0<=B<=1, this is at least d (2*6^m-40*2^m). Thus R_0>R_1 for d>0,m>=4 after subtracting the possible loss 9 sqrt(2)d (2 sqrt(6)-2)^m.

For R_1-R_2 apply the lower bound to the symmetric increments of r1, giving at least (3/4)d(6^m-2^m) from P=-1 alone. The two base contributions may cost at most 3 sqrt(2) d^2(6 sqrt(6)-14)^m. The upper tangent bound for r2 costs at most 3 sqrt(2)d (2 sqrt(6)-2)^m + 2d^2(2+2 sqrt(6)/3)^m. The resulting lower bound is strictly positive for m>=4 and d>0. For both strict checks divide by 6^m; each loss term has a ratio base strictly less than 1, so it suffices to check at m=4 even after bounding d<=1. The displayed lower bounds are for the unnormalized powers (a common positive scale cancels).

For m=2,3 run `node verify_single_parity_external_field.js`. It enumerates the 5^m output counts directly via the polynomials with coefficients e_i product_j [binom(4,k_j) a_i(k_j)]. These are exact integer multiples of the output masses. On [0,1/64] each adjacent power difference is zero with zero first derivative at 0 (symmetry), and the verifier proves strictly positive second derivative using the exact derivative of x^(3/2). On [1/64,1] it verifies strict positivity by adaptive interval splitting using integer square-root enclosure and outward fixed-point rounding. It does not assume a sorted-vector majorization relation. The analytic reductions and interval implementation have not been independently reviewed or Lean-checked.
