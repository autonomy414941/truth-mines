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

## Several fields on a sparse subset of the parity support

The comparison to zero field also holds for arbitrary fields on r>=1 coordinates of the parity support, if the remaining m coordinates satisfy
```
(3/2)^m > 8000 A^(-(r-1)),   A = 6/(18+6 sqrt(6)).
```
This permits the number of field coordinates to grow linearly with the number of untouched coordinates. It is a sufficient finite bound, not a threshold. The following proof is analytic in this regime; the single-field interval computations are not used.

Write D=18+6 sqrt(6), lambda=4/D, d=delta^2, and use the *normalized* fair escort. For a tuple u of counts on the r field coordinates, write ell_u, M_u, P_u for their products of a_1, a_2, a_4, respectively; use analogous symbols on the m untouched coordinates v. Set
```
L=ell_u ell_v, M=M_u M_v, P=P_u P_v,
G(u)=E_v [1+d^2 P+6d M+4 delta L(1+dP)]^(3/2).
```
Joint signs on the field coordinates can be flipped separately in this marginal: flip a field coordinate and one untouched coordinate in the zero-field law, and then marginalize the untouched coordinates. In particular G is a function of the absolute field counts.

We claim, with a constant C(d) independent of u (also independent of m,r), that
```
G(u)=C(d)+d c(d) A^m ell_u^2+E(u),
|E(u)| <= 3000 d lambda^m,    c(d)>=3.
```
Here C(d) is the mean of phi(1+d^2) and phi(1-d^2), phi(x)=x^(3/2); c(d)=3[(1+d)^2/sqrt(1+d^2)+(1-d)^2/sqrt(1-d^2)], interpreting the second term by continuity at d=1. For any b>=1 and x>=-b, the error in the quadratic Taylor polynomial of phi at b is at most |x|^3. For |x|<=b/2 this follows from the third derivative; otherwise the tangent bounds above give at most 3 x^2/(8 sqrt(b)) <= |x|^3. On P=1 use b=1+d^2 and x=6dM+4 delta L(1+d). The Taylor error is bounded by 864 d |M|^2 + 2048 d |L|^3, since |M|<=1 and 0<=d<=1. On P=-1, M=0 and the expression inside phi is (1-d)(1+d+4 delta L); expand after factoring out (1-d) and use the same bound. Reflection of a single untouched column cancels terms odd in L.

The base term differs from C(d) by at most 3d (|6 sqrt(6)-14|/D)^m; the linear M term is at most 13d (|2-2 sqrt(6)|/D)^m in absolute value. The pure M quadratic is at most 14d ((2+2 sqrt(6)/3)/D)^m. The L quadratic gives the displayed coefficient c(d), with error at most 15d (2/D)^m, by the two weighted sums of L^2 split according to P. Finally E_v |L|^3 <= (4/D)^m, E_v |M|^2 <= ((2+2 sqrt(6)/3)/D)^m. Each leftover base is <=lambda, and the indicated constants sum to less than 3000. This proves the uniform expansion, including d=1 by continuity.

Let mu_i be the fair absolute-count escort on the i-th field coordinate, and mu_i' its tilt by cosh(3 h_i |2k-4|/2). The likelihood ratio is nondecreasing. If TV_i is their total variation distance, then E_{mu_i'} a_1^2 - E_{mu_i} a_1^2 >= TV_i/4: transport the signed mass difference upwards across its single crossing, and note that the minimum positive gap of a_1^2 on the three absolute-count levels is 1/4. Since E_{mu_i} a_1^2=A, a telescoping product gives
```
E_{prod mu_i'} ell_u^2 - E_{prod mu_i} ell_u^2 >= A^(r-1) sum_i TV_i / 4.
```
The expectation difference for E(u) is bounded in absolute value by 6000 d lambda^m sum_i TV_i, by the product total variation bound. The numerical condition in the statement ensures that the leading gain dominates this possible loss. Therefore E_{prod mu_i'}G >= E_{prod mu_i}G. The input partition function of the tilted parity law relative to the zero-field law is product_i cosh(h_i), because at least one parity coordinate has zero field. The zero-field output escort on the field coordinates is invariant under their separate reflections, so its exponential moment equals the moment of the product of the cosh tilts. It is at least the corresponding product fair escort moment by the comparison for G. The scalar fair comparison in each coordinate now proves the output power comparison after division by product_i cosh(h_i)^6. If at least one field is nonzero the scalar inequality is strict. No conclusion is drawn for the dense-field range not covered by the displayed condition.

## Arbitrary fields for sufficiently large parity support

There exists an absolute finite N such that on a single parity support of size n>=N the fair uniform input maximizes four-adder order-3/2 Rényi entropy for
```
p(x) proportional to (1+delta product_i x_i) exp(sum_i h_i x_i)
```
with every field h_i arbitrary and |delta|<=1. Equality requires the fair uniform law. The dimension threshold below is only an existence bound. Unlike the preceding sparse-field comparison, this theorem compares to *fair uniform*, not in every case to the zero-field law at the same interaction parameter.

Reflect coordinates so h_i>=0, absorbing any resulting parity sign into delta. Put W=(1+d^2 P+6d M+4 delta L(1+dP))^(3/2), the zero-field output power density ratio at the fair escort. It satisfies 0<=W<=64 and E W>=1 by the parity-gated theorem; d=delta^2. On the absolute levels 0,2,4 of a count, use the tilted masses proportional to
```
C=6 sqrt(6),   F=16 cosh(3h),   E=2 cosh(6h).
```
Write A_i for E[a_1^2] under this absolute-level distribution, so A_i>=A. Conditional on the levels, the tilted signs are independent with mean tanh(3h_i level_i/2). An exact formula for the output power divided by the fair baseline is
```
(product_i S(h_i)) E_tilt W / (1+delta product_i tanh h_i)^6,
S(h)=[2 cosh(6h)+16 cosh(3h)+6 sqrt(6)]/[D cosh(h)^6].
```
This follows by taking the external fields outside the sum over the four input rows. The scalar comparison gives S(h)>1 for h!=0. Its Taylor coefficient at h^2 is 108/D-3>0, and its limit as h tends to infinity is 64/D>1.

### Many weak fields

Fix H=atanh(.99) and call a field weak if h_i<=H. On every absolute-level tilted law the moments
```
|E a_2|, E a_2^2, E |a_1|^3, |E a_4|, |E(a_1^2 a_4)|
```
are bounded by A_i. For the first two compare E-C/3 and E+C/9 to E+F/4, with the three weights as above; the bound for the negative side of the first uses C/3<=F/4. The third and fifth follow pointwise and by the triangle inequality. The fourth follows from C<=5F/4 and 3F/4<=C+2E; for the latter, write c=cosh(3h)>=1 and use 12c<=6 sqrt(6)+4(2c^2-1). All five ratios are strictly less than one for finite h, so there is a uniform ratio eta<1 over h in [0,H].

For fixed absolute counts, split W into its average over all signs and the residual. Since the only sign-dependent term inside phi is L, the residual is a coefficient of absolute value at most 64 times the product of all the signs; it vanishes when a level is zero. To compare the even part, introduce the absolute-level tilts one coordinate at a time. Repeat the preceding Taylor expansion for one coordinate held fixed. Its leading coefficient is d c(d) times a_1(k)^2 times the product of the other A_i. Its error is bounded by 3000 d times that same product of A_i times eta raised to the number of weak coordinates other than the held coordinate. Indeed each error term is bounded by a product of one of the five moments above: the base residue uses E a_4, the first term E a_2, the pure quadratic E a_2^2, the signed quadratic E(a_1^2 a_4), and the remaining Taylor terms E a_2^2 or E |a_1|^3. The bounds apply whether each integrated coordinate has already been tilted or is still fair. The TV comparison for the held coordinate proves that its tilt never decreases the even expectation once the number of weak coordinates is sufficiently large, uniformly in n and all fields. In particular the even expectation is at least E W>=1.

The absolute contribution of the residual is at most 64 T, with T=product_i tanh(6h_i). The denominator is at most 1+192 T by the mean-value theorem. If w is the number of weak coordinates, then
```
T <= tanh(6H)^(w-2) min(1, 18 sum_{weak i} h_i^2),
```
by removing two weak factors and using tanh(x)<=x and 2ab<=a^2+b^2. The product of scalar gains is at least 1+s where s=min(1,c_0 sum_{weak i} h_i^2) for some c_0>0: use the positive local Taylor coefficient and strictness on every compact positive subinterval up to H. For w sufficiently large, uniformly in the fields, 320 T<=s/2. Hence (1+s)(1-64T)>=1+192 T, with a strict gain if some weak field is nonzero. If all weak fields vanish the odd term vanishes and any nonzero strong field gives strict scalar gain. If all fields vanish use the strict parity-gated theorem unless delta=0.

### Few weak fields, at least one weak

Fix all counts except at one weak coordinate. If the remaining product of a_4 is negative, choose an odd absolute-count level, making P positive and M zero. If the remaining product of a_4 is positive and the remaining M is negative, choose the central level, making M nonnegative. Otherwise choose the extreme level. At a noncentral level choose the sign so the term linear in L is nonnegative. Then the output ratio before applying phi is at least 1. Since this coordinate is weak, the joint probability of the specified level and sign is at least
```
c_H=2/[D cosh(6H)(1+exp(12H))] > 0 .
```
Thus E_tilt W>=c_H. The denominator is at most 64. Since inf_{h>=H} S(h)>1 by continuity, strictness, and its limit at infinity, the scalar gain from the strong coordinates absorbs the factor 64/c_H when n is sufficiently large and the number of weak coordinates is bounded.

### All fields strong

Put b_i=tanh h_i>=.99. For delta>=0 each actual input mean is at least b_i. For delta<0 put t=|delta|, B=product_i b_i. The difference between b_i and the actual mean is
```
t (1-b_i^2) product_{j!=i} b_j / (1-t B).
```
Its sum over i is at most 2: the sum of (1-b_i) product_{j!=i} b_j is the probability of exactly one failure for independent Bernoulli trials with success probabilities b_j, bounded by 1-B. Therefore at most 22 of the actual means can be less than .9. For each remaining coordinate the Shannon entropy of the four-input count is at most four times the binary entropy at .05, by subadditivity before summation and entropy monotonicity under deterministic maps. This is <1 nat, whereas the fair single-column order-3/2 entropy is -2 log(D/64)>1 nat. The exceptional coordinate count entropies are at most log 5. Shannon subadditivity and monotonicity in Rényi order now give the strict fair comparison for sufficiently large n.

Taking the largest of the finite cutoffs in these cases proves the theorem. The proof is analytical and has not been independently reviewed or Lean-checked. No result is asserted here at unrestricted parity support size with arbitrarily many fields, or with multiple interacting parity terms.
