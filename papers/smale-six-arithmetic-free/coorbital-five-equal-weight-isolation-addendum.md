# Equal five coorbital satellites: complex isolation and local one-primary finiteness

**Draft candidate.** The physical angular configurations of five equal positive coorbital satellites are locally isolated on the complex signed-distance cover. Consequently, in a whole neighbourhood of the equal normalized five-satellite vector, the planar six-body fibre is finite for sufficiently small total light mass around a positive central primary. This is an open mass-ratio neighbourhood, not all positive weights.

Huangfu–Meng, [arXiv:2610.31036v1](https://arxiv.org/abs/2610.31036), give the real reflection theorem and three-class classification at equal five weights. We do not claim a new real classification. The input needed for the neighbourhood here is complex isolation, including at a possibly degenerate physical critical point, and the all-allocation transfer allowing radial coalescence.

## Reduction at an algebraic place

Use the [five-site pole reduction](coorbital-five-site-intermediate-pole-obstruction.md). If a complex curve through a physical solution exists, at some place it has two distinct extreme groups of sizes two and three, after inversion if necessary. Take all weights one (a common scaling only scales the torque and energy). The large pair has leading ratio -1. Write t_j for square roots of the three leading small-group positions b_j and normalize the common scaling arbitrarily. The balances and the vanishing first long-edge coefficient require
```
sum 1/t_j² = 0,
sum eta_j t_j = 0,   eta_j in {1,-1,i,-i},
```
where the second equation follows because the two cross phases have equal magnitudes at equal pair weights, and the common phase has been dropped. Set v_j=eta_j t_j. Then sum v_j=0 and sum eta_j²/v_j²=0. Also the signed direct intratriplet potential must be critical on the projective line sum w_j=0, where w_j=1/b_j=eta_j²/v_j². All three w_j are nonzero and distinct.

If the three eta_j² agree, sum v_j=0 and sum 1/v_j²=0 imply sum v_i v_j=0 by multiplying the latter identity by (v_1 v_2 v_3)^2. Thus the three v_j are a common scale times the three cube roots of unity. The three b_j are likewise an equilateral triple in circle coordinates, with all distance squares 3. The limiting energy is then bounded above by
```
5/2 + 1/2 + 3/sqrt(3) = 3+sqrt(3) < 5.
```
Here 5/2 is the constant part of the indirect term when the two shifted moment coordinates vanish to the order given by the normal solve, 1/2 bounds the signed large-pair antipodal contribution, and 3/sqrt(3) bounds the three signed internal terms. The long edges disappear. But for a physical five-body angular configuration of unit weights, each of its ten terms 1/d-1+d²/2 is at least 1/2 for positive d. Its constant critical energy is at least 5, a contradiction. This part requires no classification of the signed internal stationary signs.

Otherwise exchange labels and flip the common phase to arrange eta_1²=eta_2²=1, eta_3²=-1. Set (v_1,v_2,v_3)=(1,T,-1-T) by scaling. The moment constraint implies
```
p(T)=T^4+2T^3+T^2+2T+1=0,
w=(1,T^-2,-1-T^-2).
```
Let w_2=t. On this affine chart the signed direct term of pair ij is, up to sign and a common i, sqrt(w_i w_j)/(w_i-w_j). Its derivative in t is
```
(w_i+w_j)(w_i w_j'-w_i' w_j) /
    (2 sqrt(w_i w_j) (w_i-w_j)^2).
```
The squared derivatives, omitting the common factor 1/4, are
```
X=(1+t)^2/(t(1-t)^4),
Y=t²/((-1-t)(2+t)^4),
Z=1/(t(-1-t)(1+2t)^4).
```
If a choice of signs has zero derivative sum, it necessarily has (X+Y+Z)^2-4(XY+YZ+ZX)=0. Clear the displayed denominators, substitute t=T^-2, and reduce by the monic p. Modulo 5, the resulting numerator has remainder 3+4T, coprime to p, and all three denominators are units modulo p. The exact arithmetic is replayed in [the small verifier](verify-coorbital-five-equal-mixed-pole.py). Since p is monic, any common factor over the rationals would survive as a nonconstant common factor modulo 5. Thus no mixed-square phase can yield a stationary leading shape. This excludes the final equal-weight pole type.

## Transfer to the physical small-light region

At five distinct limiting circle positions the analytic charts of the [radial groups and coorbital sites note](one-primary-coorbital-four-site-author-addendum.md) simply have five singleton radii, with positive stiff derivative, and the four independent angular equations after fixing rotation. The limiting angular fibre at equal weights is complex-isolated by the preceding argument. The finite-ball transfer gives a finite nearby fibre even when a real physical angular solution is degenerate. When any angles coalesce, the same note uses regular radial groups and at most four positive coorbital sites. If the asserted common total smallness threshold and normalized weight neighbourhood failed, take a sequence of nonisolated physical points with total mass tending to zero and fractions tending to equal; choose a subsequential limiting angular allocation and apply the corresponding isolated-fibre chart. This contradiction gives one common neighbourhood, not merely a statement restricted to exactly equal satellite masses.

Author proof and exact small modular check only. The imported angular pole exhaustion and the physical continuation are not independently reviewed or Lean-verified. Arbitrary unequal five-positive weights at five distinct limiting angles remain open.
