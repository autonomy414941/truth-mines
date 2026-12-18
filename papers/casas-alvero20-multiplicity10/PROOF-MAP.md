# Degree 20, exact multiplicity ten: verification map (working draft)

**Claim under verification.** A nontrivial monic characteristic-zero Casas–Alvero polynomial of degree 20 does not have a root of exact multiplicity ten. No claim is made about all degree-20 polynomials. The arithmetic scripts in this directory do not yet constitute a complete independent certificate. No Lean kernel result is claimed.

## Normalization and the arithmetic problem

By the normalized algebraicity result in Massri, arXiv:1806.09561v6, §§5–6, degree 20 can be treated over an algebraic extension of Q. This does not imply any restriction on its 19-adic ramification. Complete at a place above 19, translate the mean root to 0, then scale so all roots are integral and some reduction is nonzero. The mean is a root because the nineteenth Hasse derivative is linear with its unique zero at the mean. For j=18 down to 2, the Hasse equation at an integral root gives a_j in 19 O: the top binomial coefficient is divisible by 19, a19=0, and all descending intermediate coefficients have the same integral divisibility. Here a0=0 and a1 is unrestricted. The reduction is X(X-c)^19 with c a unit. Thus the multiplicity-ten root reduces to the unit root; rescale it to 1 without changing normalization. The polynomial has unique shape f=X(X-1)^10 q with q a monic nonic, q mod maximal ideal=(X-1)^9, and q(1)!=0.

Write h_i=H_(10+i)(1), E(Y)=sum_{i=0}^10 h_i Y^i. Then f(1+Y)=Y^10 E(Y) after imposing H1(1)=0, with H2..H9(1)=0 from the descent and f(1)=0 fixing a1. The lower Hasse witnesses are prescribed at 1. The upper Hasse witnesses reduce to 0 or 1. A witness in the zero residue cluster equals 0 because that cluster has multiplicity one. A unit witness equals 1 or is a root of q. In particular H10 cannot use 1, since h0=q(1)!=0. The residue-mask calculation is in check_masks.py.

For structural valuation comparisons use the exact identity at the noncentral H10 witness 1+delta:
  sum_{i=1}^10 (binom(10+i,10)-1) h_i delta^(i-1) = 0.
This comes from subtracting E(delta) from H10(1+delta), then dividing by delta. Use v(19)=1. In the upper Taylor slots h9=20 and h10=1. In ordinary H_k witness equations, their binomial multipliers are divisible by 19 for the orders used in the descent. Negative or non-integral fractional bounds must not be rounded as if the coefficient field were unramified.

## Branch coverage required

* 16 shallow masks, h0 of valuation 1. All noncentral root differences have valuation 1/9. Six masks collapse by the lowest weighted H1 forms on {0} union mu9. The other ten are in check_shallow_digits.py; it regenerates the candidates, with two remaining singleton allocations handled by exact degree-preserving gcd.
* Four deep m=1 masks. The interval 1<v(h0)<9/8 is excluded by the identity above. The equality v(h0)=9/8 has finite residue root polynomial T^9+2T-3. Two masks use exact two-variable elimination directly; two use a next-digit finite-field elimination before the exact leaves. For v(h0)>9/8 the H10 witness must be the unique deeper root and the term 10 h1 is uniquely minimal in the identity above.
* Two deep m=2 masks (99,275). The only possible H10 displacement has valuation 1/7, with v(h1)=8/7 and v(h0)=9/7. Its successor witness ratio satisfies the degree-ten eliminant recorded separately. The next digit forces either an exact two-witness leaf or a known <=3 recycled witness contradiction.
* Mask 71. The least q displacement is 1/6. Outer witness allocations are excluded by root identities and exact resultants. All-inner allocations reduce to half-valuation or to integral displacement. The former forces one of the existing two-witness leaves; the latter is checked by check_deep_lifts.py, with full-rank local equations giving descent through ramification.
* Mask 111. The least q displacement is 1/5. From deep witnesses use check_deep_lifts.py and check_ramified_lifts.py, with both simple residue point certificates and exact equality of witnesses whose local residues are simple. If H15 alone is exterior, the inner scale is 2/5 and check_deep_lifts.py checks twelve mixed-scale points. If H13/H16 are exterior, H1 forces equal first ratios. The sole double-root configuration has eleven lifts tested in check_ramified_lifts.py. In the simple case their exact equality makes the next H1 form split as 7(2(C-1)^2+(E-1)^2) with D=1. The exceptional C^9=1 configuration C=1 reduces by the next H1 form (B-1)^3 to an exact resultant leaf. For C!=1 and other ratio components use finite field eliminants, then the two surviving ordinary points are checked in padic_lift.py.

Massri's theorem for three recycled roots is used only to discharge witness allocations of cardinality at most three. It is separate from both normalized algebraicity and our exclusion of allocations needing at least four witnesses. The precise statement and theorem number should be fixed against v6 during independent audit.

## Current replay modules

- check_masks.py — full 512 mask residues and all 24 exact center-only contradictions.
- weighted_descent.py — shared integer generator, including upper Taylor terms.
- check_resultants.py — all sixteen exact two-witness resultant leaves.
- padic_lift.py — generic ring evaluation and exact affine digit obstruction.
- check_deep_lifts.py — 6+78+12 points.
- check_ramified_lifts.py — 20 half-depth and 11 double-root lifts.
- check_shallow_digits.py — ten shallow masks, including two exact singleton leaves.

**Still to integrate before inviting an independent review:** generators/checks for all finite-field residue ideals and eliminants, all valuation inequalities and exact covers in a self-contained argument, modular implementation trust checks, and a single command with deterministic expected outputs. In particular do not interpret absence of a residue point from a heuristic factor search as a certificate: all nonzero factors, specializations, and zero or repeated roots must be covered.
