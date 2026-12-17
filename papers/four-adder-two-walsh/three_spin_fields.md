# Three-spin parity with all external fields

For three sign coordinates, four independent identically distributed inputs, and Rényi order 3/2, the fair uniform law maximizes the entropy of the integer coordinate sum within the family
```
p(x) proportional to (1+delta x1 x2 x3) exp(h1 x1+h2 x2+h3 x3),
|delta|<=1.
```
This handles every field, not merely the sparse case. It does not include simultaneous free two-body interactions, or solve Gu's [Conjecture 5.4](https://arxiv.org/pdf/1809.07364#page=21) even on all three-bit laws. The earlier [parity-field theorem](single_parity_external_field.md) covers arbitrary fields for sufficiently large single parity support, and uses a different proof. Reflecting coordinates allows all h_i>=0, while possibly changing delta's sign.

## Polynomial encoding and finite certificate

Put u_i=exp(h_i)=1+t_i. The comparison to the fair output is equivalent to
```
sum_K (product_i binom(4,K_i)^(3/2)) r_delta(K)^(3/2) product_i u_i^(3K_i)
 >= D^3 E_{p_delta, six iid rows} product_i u_i^(2L_i).
```
Here D=18+6 sqrt(6), r_delta is the zero-field output density ratio to the fair sum from the preceding note, p_delta has no fields and is normalized, K ranges over four-row counts, and L is the six-row count vector. This follows by extracting the field weights from the four-row sum, raising to power 3/2, and writing the sixth power of its single-row normalizer as six independent rows. The shift from sign sums to counts cancels on both sides. For comparison to fixed zero field rather than to fair, replace D^3 by the left-hand sum evaluated at all u_i=1.

The accompanying `verify_three_spin_fields.js` uses fixed-point outward BigInt bounds, exact six-row convolution in the field monomial exponents and interaction parameter, exact binomial transforms to t_i=u_i-1, and integer square-root bounds. For delta in [0,1] all t coefficients are nonnegative for the stronger zero-field comparison. Exponents with every entry <=1 and not all equal to 1 cancel: the empty coefficient matches by definition, and those involving only a proper subset follow from the separate sign symmetries of the corresponding proper marginal, on both sides. The all-ones coefficient also vanishes at delta=0 and is increasing on the first short interval by certified derivative bounds. The remaining intervals check coefficients directly. Pure parity at zero field is already covered by the parity-gated theorem.

For delta in [-9/10,0] the script compares directly to fair. The omitted proper-subset exponents are nonnegative by the same symmetry and the zero-field bound. All other coefficients are bounded from below by a midpoint evaluation and a derivative enclosure on each interval. For any negative lower coefficient at an exponent a, the checker reserves positive coefficients at two exponents b,c with b+c=2a, allocating the same integer amount to each. The monomial inequality t^b+t^c>=2t^a on the nonnegative orthant makes the reservation valid. A coefficient can pay only from its remaining positive budget, and the allocations cover all negative terms on each accepted interval.

## Terminal negative interaction interval

Any distribution supported on an affinely independent set of at most four points has the same four-row sum entropy as the multinomial of four draws from those points: the sum determines the occupancy vector because its coordinates and the fixed total count determine the affine combination. The order-3/2 power of this multinomial is minimized at four equal category weights (pad with zero weights). To see this, fix two categories' total probability and condition on all other category counts and the combined count k<=4 of the chosen pair. Their conditional split is Bin(k,p). Its power is minimized at p=1/2 for each k=0,...,4. For k>=1 this follows by writing t=sqrt(p/(1-p))>=1; the numerator P(t)=sum_j binom(k,j)^(3/2)t^(3j) gives a derivative of the sign of (1+t^2)P'(t)-3ktP(t). Its expansion at t=1 has zero constant and strictly positive remaining coefficients, checked by integer radicals in the verifier. Averaging pairs toward equal weights proves the multinomial minimum.

Let epsilon=1+delta<=1/10, a_i=exp(-2h_i), and S_j be the elementary symmetric polynomials of the three a_i. Odd parity is a four-point affinely independent set. Its outside mass is
```
zeta = epsilon(1+S2) / [epsilon(1+S2)+(2-epsilon)(S1+S3)].
```
If zeta<=1/16 it contains at least 15/16 of the input. Otherwise S1<17/16: equivalently write zeta=epsilon(1+B)/[2(1-(1-epsilon)B)] for B=product_i (1-a_i)/(1+a_i). This is increasing in epsilon and B, and concavity of log((1-a)/(1+a)) at fixed S1 bounds B by the equal-a product. At S1=17/16 and epsilon=1/10 the equal-a expression gives zeta<1/16 (this is rational, with B=(31/65)^3); it decreases further for larger S1.

The all-positive vector and the vectors with exactly one minus form another affinely independent four-point set. Its outside mass is at most
```
epsilon S1/[3(2-epsilon)] + S1^2/27 < 1/16
```
when S1<17/16: use S2<=S1^2/3, S3<=S1^3/27 and bound the normalizer below by (2-epsilon)S1. The limit S1=0 follows by continuity at every nondegenerate input. Thus some four-point simplex contains mass at least 15/16. By keeping only outcomes in which all four draws are from it, the full output power is at least (15/16)^6 times the four-category uniform multinomial power. This last quantity is strictly larger than the fair three-bit power, checked exactly by radical bounds in the verifier. The uniform multinomial power is (100+84 sqrt(6)+288 sqrt(3))/4096, and the fair three-bit power is (D/64)^3.

The finite certificate checks the stated classes only. Its mathematical reduction and arithmetic implementation have not been independently reviewed or Lean-checked.
