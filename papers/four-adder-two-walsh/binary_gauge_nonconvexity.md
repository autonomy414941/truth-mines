# Convolution gauge nonconvexity on the binary cube just below order two

For h=3 and h=4, there is an interval (2-delta,2) such that for
every alpha in that interval, in some finite binary dimension,
the homogeneous gauge

    p -> (sum_y (p^{*h}(y))^alpha)^{1/(h alpha)}

is not convex, even on the probability simplex. This is an
obstruction to proving Gu's entropy extremum by convexity of
this gauge. It is not a counterexample to the uniform entropy
extremum. The required binary dimension is only proved to
exist here. The construction combines an analytic Gaussian
limit with a certified sign of a one-dimensional integral.

## Derivative criterion for a binary witness

Let u be a strictly positive centrally symmetric law on a binary
cube, and v a nonzero central-antisymmetric real array. Set
P=u^{*h}, C=v*u^{*(h-1)}, E=v*v*u^{*(h-2)}. For order alpha let

    A_loc(alpha) = sum P^{alpha-2} C^2 / sum P^alpha,
    B_loc(alpha) = sum P^{alpha-1} E   / sum P^alpha.

The first derivative of the power sum in direction v vanishes
by central reflection. At alpha=2, ordinary Parseval on the
frequency torus of the cube gives B_loc=-A_loc, since the
centered transform of u is real and that of v purely imaginary.
The sign of (A_loc+B_loc)'(2) is therefore the sign of

    D_binary = sum log(P) [C^2+P E].

If D_binary>0, then B_loc/A_loc<-1 in an interval just below 2.
Tensor an odd number r of copies of u and use the signed
direction v^{tensor r} with zero total mass. The same normalized
forms are A_loc^r and B_loc^r; the second derivative of the
power sum divided by that sum is
alpha[(alpha-1)h^2 A_loc^r+h(h-1)B_loc^r], negative for sufficiently
large odd r. The first derivative still vanishes, so the gauge
has negative curvature in the same direction. For sufficiently
small step sizes in both directions, the arrays remain probability
laws, since u is strictly positive.

## Lifting a finite symmetric array to binary laws

Use a finite set of real latent points x closed under negation,
and arrays p_x>0 and q_x satisfying p_{-x}=p_x, q_{-x}=-q_x,
sum p_x=1. Their additive h-fold coefficient arrays will be denoted
P_s, C_s, E_s as in the previous section. The subscripts s are literal
latent sums (possibly half-integral). Set A=1/(2h-1), and fix kappa>0.
For binary dimension m, let pi_{x,m} be the product law on m signs
with signed mean kappa x/sqrt(m) in every coordinate, for m large
enough that all these means are in (-1,1). Define u_m and v_m as the
linear combinations of pi_{x,m} with respective weights
p_x exp(-kappa^2 A x^2/2)/Z0 and q_x exp(-kappa^2 A x^2/2)/Z0,
where Z0 normalizes u_m. Symmetry gives the required symmetry
of u_m and anti-symmetry of v_m.

For a single coordinate, let Q0=Bin(h,1/2), and let
nu_alpha be the law proportional to Q0^alpha. For fair reference
signs conditioned on the count K, write M_j(K) for their
j-distinct-row product moment, and put
a_alpha=E_{nu_alpha} M_1^2, b_alpha=E_{nu_alpha} M_2.
Here a_2=A, b_2=-A, and b_alpha=(h a_alpha-1)/(h-1).
For an ordered latent tuple I=(x_1,...,x_h), define s=sum_i x_i,
u_I=sum_{i<j}x_i x_j and U_I=sum_i x_i^2.
The single-column output likelihood is exactly
1+kappa s M_1/sqrt(m)+kappa^2 u_I M_2/m+O(m^(-3/2)),
uniformly in the finite tuple and count sets.

Under nu_2^{tensor m}, with the compensating factors from the
input weights included, the likelihood of tuple I converges in
distribution, jointly over all tuples, to

    a_s(z) = exp(kappa s z - kappa^2 A s^2),   z ~ N(0,A).

Indeed, expand the log likelihood, use the CLT on M_1 and the law
of large numbers on M_2 and M_1^2, and cancel the contribution
+kappa^2 A U_I/2 with the compensating factor. The ignored uniform
O(m^(-3/2)) errors summed over columns vanish. The p,q expansions
therefore give limiting functions
P_*(z)=sum P_s a_s(z), C_*(z)=sum C_s a_s(z), and E_*(z)=sum E_s a_s(z).
Here actual likelihoods carry an extra common factor Z0^(-h).
The log term contributed by P_* converges in expectation:
each tuple log is bounded in absolute value by a fixed constant
plus a fixed multiple of |m^(-1/2) sum M_1| for all large m;
Hoeffding's exponential-moment bound gives uniform integrability
of the entire polynomial times log expression. For the logarithm
of the positive P expansion use the same bound and retain any
one of its positive tuple coefficients for a lower bound.

A second term comes from log(Q0^{tensor m}) and must not be omitted.
It is the derivative in alpha at 2 of the expected compensated
two-likelihood expression under nu_alpha^{tensor m}, because
the untilted expectation at 2 is exactly zero by symmetry and
Parseval. Each ordered tuple pair I,J has a single-column
mixed moment with expansion
1 + kappa^2 [b_alpha(u_I+u_J)+a_alpha s t]/m + O(m^(-3/2)),
where t is the sum of tuple J. The expansion is uniform together
with one alpha derivative, since the column space is finite and
its weights analytic. Raising this expression to the mth power
and including the compensation therefore converges with the
derivative to a term with kernel

 exp[kappa^2 (b_alpha(s^2+t^2)/2+a_alpha s t)]
 exp[-kappa^2 (b_alpha+A)(U_I+U_J)/2].

At alpha=2 the first factor is the translation-invariant kernel
k(s,t)=exp[-kappa^2 A (s-t)^2/2]. For any even real kernel of
the difference s-t, the form on P,C,E with matrix
C_s C_t + P_s E_t is zero: its correlation by differences is zero
by Parseval of the latent convolution, since p is symmetric and q
anti-symmetric. This applies to derivatives of the tuple-row
weights as well: their derivative multiplies each p_x and q_x
by the same even factor proportional to x^2 and preserves both
symmetries. It also kills the derivative-kernel contribution
proportional to (s-t)^2. The only surviving score term is thus

  (kappa^2/2) (a'_2+b'_2) sum_{s,t} (C_s C_t + P_s E_t)
         k(s,t)(s^2+t^2).

Combining and multiplying by a positive normalization factor, the
limit of D_binary has the sign of

  E[(C_*(z)^2+P_*(z)E_*(z)) log P_*(z)]
  + (kappa^2/2)(a'_2+b'_2) sum_{s,t}
                       (C_s C_t + P_s E_t) k(s,t)(s^2+t^2).

In the first term, completing the square gives a sum with factors
(C_s C_t + P_s E_t) k(s,t) times the expectation of log P_*
under N(A kappa(s+t), A). Computing the score from the finite
Bin(h,1/2) weights gives a'_2+b'_2=-log(3)/5 for h=3, and
[2 log(2)-6 log(3)]/35 for h=4.

## Rational certificates of positive limits

Use the 10 latent points -4.5,-3.5,...,4.5, with half-arrays given
below in increasing order up to -0.5. Reflect p positively and q
negatively. The p denominator is 10^9, the q denominator 10^8.

| h | kappa | half of p numerator | half of q numerator |
|---|---|---|---|
| 3 | 4 | 7405683,89786845,199320923,203486545,4 | 4229204,-16392821,35636268,-57241398,71880929 |
| 4 | 5 | 106414597,192435468,200178911,61627,909397 | 3242515,-15040420,35677061,-57827991,71738014 |

Run the companion Node program with argument 3 or 4. It groups
terms by the shift A kappa(s+t) and computes an interval for the
entire limit times sqrt(2 pi A), avoiding a numerical Gaussian
normalizer. Approximate display intervals are [0.0003310,0.0004501]
and [0.00003561,0.00005062]; positivity is decided with exact BigInt
interval endpoints, not floating output. The verifiers do not
select a finite m; the positive limit does so existentially.

For clarity, the quadrature bounds in the verifier are justified as follows.
The unnormalized centered Gaussian is w(x)=exp(-x^2/(2A)).
Integrate on [-4,4] using composite Simpson with step 1/H
(H=200 for h=3, 420 for h=4). Every shift lies on the same
grid. Write ell(z)=log P_*(z); it is a log sum of exponentials with
positive coefficients summing to 1 and slopes bounded by r=13.5*4
or 18*5. Its first four derivatives are bounded respectively by
r, r^2, 2r^3, 4r^4, from the first four cumulants of a variable in
[-r,r]. For example its fourth centered moment is at most
4r^2 times its variance, and the fourth cumulant subtracts
three squared variances. On the integration intervals,
|ell(x+shift)|<=900 or 1600. For the upper bound complete the
square, ell(z)<=z^2/(4A); for the lower bound keep the extreme
latent-sum term of matching sign, whose coefficient is the
cube or fourth power of the extreme p coefficient.
Using max_x |x|^j w(x)<=1 for j<=4, w's first four derivatives
are bounded by (5,30,200,1500) or (7,56,500,5000). Product
differentiation bounds the fourth derivative of w times ell
by 5*10^7 or 3.5*10^8 respectively. The corresponding errors
are at most 8 times these constants divided by 180 H^4.
For the score term the quadrature of w alone uses its fourth
derivative bound. Throughout both tails, |ell(x+shift)| is
at most 4x^2+4000 by the same completing-square and endpoint
bounds; integration against exp(-2.5 x^2) outside [-4,4]
is less than 10^(-8), and the unweighted Gaussian tail is
less than 10^(-12). Both are explicitly included.

The fixed-point arithmetic uses directed rounding at scale 2^128.
For exp(-x), reduce x by 1024, use adjacent alternating Taylor
partial sums through terms 17 and 18, and square ten times.
If x>=80 use 0 and 2^-80 as bounds. For log, reduce a positive
argument by a power of 2 to [1,2]; the series of twice atanh
has nonnegative terms and ratio at most 1/9, with the stated
geometric tail. Fixed-point operations enclose each arithmetic
step. The certificate only verifies the integrals; the limit
and transfer arguments are analytic, not Lean-verified or
independently reviewed.

Gu, arXiv:1809.07364 Proposition 3.8, proves the order-two
entropy endpoint, not a below-two convexity assertion; the
order-two gauge is itself convex by Fourier and Minkowski.
This note does not improve a numerical entropy bound or attack
the conjecture by constructing a better-than-uniform law.
<!-- prior-art-terms: {"queries":["binary cube convolution norm nonconvexity Renyi Gu adder order near two Gaussian latent lift","convexity of Renyi convolution gauge binary cube Gu Conjecture 5.4"],"declarations":[],"constants":[]} -->

## Corollary: one-coordinate flattening can decrease entropy

The same counterexample blocks also rule out an unconditional
coordinate-flattening proof. At a fixed alpha in the interval, use
an even number r of the constructed blocks and append one fair
bit. Use the product direction v on each block and an antisymmetric
direction (1,-1) on the final bit. In the notation of the
derivative criterion, the two product forms are now
A_loc^r A_bit and B_loc^r B_bit, where A_bit>0 and B_bit<0.
Indeed, for a fair bit the ratio is determined by the tilted
binomial variance; its pair moment is negative for alpha>1
because tilting concentrates strictly towards the center relative
to the ordinary binomial. The ratio
(B_loc/A_loc)^r (B_bit/A_bit) tends to negative infinity along
even r. Thus the power Hessian is strictly negative and the
first derivative vanishes by reflection of the last bit alone.
The two perturbations are exchanged by that single bit reflection.
Replacing that bit by an independent fair bit averages precisely
these two input laws. It strictly **decreases** the sum entropy
here, for both h=3 and h=4. The resulting reference law need
not be all-uniform, so this is not a conjecture counterexample.
