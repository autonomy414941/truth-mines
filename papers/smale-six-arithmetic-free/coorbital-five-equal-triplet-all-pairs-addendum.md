# Equal-triplet extreme poles with an arbitrary opposite pair

**Draft branch exclusion.** No projective pole of a five-site coorbital curve through a physical configuration can have an equal-mass triple as one extreme group, regardless of the other pair's positive weights. This removes that partition from the remaining one-primary five-site obstacle, but other partitions of the same mass vector may have an unequal triple and are not eliminated by this note. In combination with the equal-pair result of the [four-equal-one-outlier note](coorbital-five-four-equal-one-outlier-addendum.md), both extreme groups of any surviving pole must now be unequal within their respective groups.

The [two-plus-three reduction](coorbital-five-site-intermediate-pole-obstruction.md) and the equal-triplet sections of the four-equal note did not require any equality or normalization of the opposite pair until the final discriminant test. They exclude nonregular equal-triplet stationary shapes by their critical values and long-edge phases, and at the regular triplet force coherent long-edge signs. Here we finish the regular discrimination without fixing either opposite mass to one.

Normalize the equal triplet weights to one and order the opposite pair as (p,p x²), with p>0 and 0<x<=1. The leading large-pair ratio remains -1/x², and the cubic effective-potential calculation is unchanged with the new weights included in its linear factors. Explicitly, set
```
L=A*p*x³*(1-x²)/(2*(1+x²)²),   C=p*(1-x^4),
H2=(2L-C)/3,  D0=p*(i+W*x³),   D1=p*(i-W*x^5).
```
Here A is the pair sign, B below is the direct triplet sign, and W is the relative cross-row sign, with the first phase fixed to +i by conjugation. Then the polynomial at the leading rescaled triplet coordinate k=T/s is
```
(B*17 sqrt(3)/16) k³ +(9/8)D0 k²
 +(-B*5 sqrt(3) H2/4+3L) k + (3D1-(3/2)D0 H2).
```
The coefficient derivation, order control T=O(s) and double-root condition are exactly as in the previous regular-triplet proof: p here is a fixed positive parameter, not another scale. Denote its coefficients by a,b,c,d. The critical energy and stationary equation impose zero discriminant.

At x=1, c=0 and the discriminant is -d²(4b³/d+27a²). Directly b³/d=2(9/8)^3 p²/3 is strictly positive for both W, so there is no zero. For 0<x<1 use the accompanying [resultant verifier](verify-coorbital-equal-triplet-all-pairs.py). Changing W changes b,d by negative conjugation and leaves a,c real and unchanged, so the discriminant is conjugated; it is enough to use W=1. For each (A,B), divide the discriminant by p² (nonzero) and take the numerator polynomials of its real and imaginary parts in Q(sqrt(3))[p,x]. Both have degree three in p. Their resultant in p has degree 129 in x. Remove the factors x^9 (x-1)^3 (x+1)^3 (x²+1)^8, which have no zeros in the open interval. The remaining degree-98 polynomial f satisfies
```
(1+t)^98 f(t/(1+t))
```
having every coefficient strictly negative, verified by exact rational comparisons of the form a+b sqrt(3) < 0 (squaring when the two terms have opposite signs). Consequently f has no root at 0<x<1. The resultants therefore exclude any common real solution p>0 there; no finite candidate interval or numerical sign decision is used. This closes the equal-triplet pole family for all opposite pair masses.

This is an author analysis and exact algebra replay, not independent review or Lean verification. The genuinely unequal triplet branch and the general exceptional five-weight angular family remain open.
