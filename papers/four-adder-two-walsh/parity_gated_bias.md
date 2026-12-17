# Four-adder entropy for parity-gated densities

Let U be uniform on a binary cube in sign coordinates. Let S be a
nonempty set of coordinates, ell its size, and let f on the complementary
cube satisfy |f|<=1. Set p/U=1+g with g=chi_S f. For four iid inputs at
Rényi order 3/2, the uniform input has strictly larger output entropy
unless f=0, with no other hypothesis. The following two cases have particularly short proofs:

1. ell>=2, or ell=1 and E_U f=0;
2. ell=1 and |f|<=1/2 (without a mean restriction).

The result includes the graph of every Boolean function:
all its argument bits are independent and fair, and its output bit may be biased and arbitrarily dependent on them. Choosing f of mixed complement parity shows
that the theorem is not a consequence of the central-symmetric or
central-odd hypotheses elsewhere in this draft; no Fourier-l1 bound is
imposed. This advances a slice of
[Gu, Conjecture 5.4](https://arxiv.org/pdf/1809.07364#page=21), not the
general conjecture. Gu's Proposition 3.8 works at order two, and the
[original binary-adder paper](https://gajjanag.github.io/doc/allerton15_renyi.pdf)
targets two summands.

## Probe and moment bounds

Write P=p^{*4}, Q=U^{*4}, R=P/Q, and use the independent-column
fair-output escort nu proportional to Q^(3/2). Given the sum, let t_j
be the conditional mean of g evaluated on j distinct rows and multiplied.
Then R=1+4t_1+6t_2+4t_3+t_4. Let M_j(K) be the analogous moment of j
distinct single-column signs given count K. The one-column constants are
A=E M_1^2, B=E M_2=-b<0, C=E M_4>0, and D=E M_1 M_3=-A/3.
The normalizer for the weights (1,8,6sqrt(6),8,1) is Z=18+6sqrt(6);
the numerators for A,b,C are 6, 2sqrt(6)-2, and 6sqrt(6)-14.

Set T=E t_1^2=A^ell T_f, T_f=||T_sqrt(A) f||_2^2, using the Walsh
degree multiplier T_rho. The tilted pair formula gives
E t_2=sum (-b)^|J| |g_hat(J)|^2 over nonempty supports J. Under
hypothesis 1, every odd degree present is at least three. Thus
E t_2 >= -(b/A)^3 T. Under hypothesis 2, use E t_2 >= -(b/A) T.

For I_g=E t_1 t_3, each selected coordinate factors out D, so
I_g=D^ell I_f. In the remaining coordinates the one conditional probe
and three original row moments are A (probe/row), B (row/row), D
(all four), and zero at odd orders. Represent them by independent
latent coordinates W with moments E W^2=1 and E W^4=-D/(A b), using
the same one-column complex scales -i A/sqrt(b) and i sqrt(b) as in
the complement-odd section of this draft. In this representation W
takes values +/-sqrt(q) with total probability 1/q and zero otherwise,
where q=-D/(A b) is between 1 and 5. The moment matches follow from
the products of the scales; the four-scale product times q is D.
At scale 1/sqrt(3), the evaluation operator on W is L^2 to L^4
contractive, and at 1/sqrt(5) it is L^2 to L^6 contractive: expand
the even powers of |a+rho c W| against (|a|^2+|c|^2)^k, and bound
the real cross product by |a||c|. Tensorization by mixed-norm
Minkowski and interpolation of the degree multiplier (imaginary
phases are unitary on the Walsh L^2 domain), followed by Hölder
with exponents 7/2,21/5,21/5,21/5, gives
|I_f| <= ||T_(lambda_p) f||_2 ||T_lambda f||_2^3, where
lambda_p=3^(3/7) A/sqrt(b) and lambda=3^(3/7) 5^(1/14) sqrt(b).
The exact bounds lambda_p<=1 and lambda<=A^(1/3) then give
|I_f|<=T_f ||f||_2^2 by L^2 interpolation on the Walsh coefficients.
In particular |I_g|<=3^(-ell) T ||f||_2^2.

For the quartic expectation E t_4=C^ell J_f the representation
instead uses q=C/b^2 with **four equal scales** i sqrt(b).
This gives exactly the ordinary-row moments B and C. Since
1<q<3, the same L^2 to L^4 contraction at scale 1/sqrt(3) gives
|J_f|<=||T_sqrt(3b) f||_2^4. The bound (3b)^2<A and Walsh
interpolation give |J_f|<=T_f ||f||_2^2. Consequently
E t_4 >= -(C/A)^ell T||f||_2^2. Unlike the central-odd proof,
this does not require the quartic moment to have a fixed sign.

## Fenchel lower bound

Reflecting any one of the selected coordinates changes the sign
of t_j by (-1)^j. Thus E t_1=E t_1^3=0 and E R t_1=4(T+I_g).
Fenchel at order 3/2 states R^(3/2)>=(3/2)R z-(1/2)z^3 for z>=0.
Under hypothesis 1 use z=1+t_1, which is nonnegative since |g|<=1.
Subtracting 1 after averaging, and using ||f||_2<=1, gives at least

    T [4 - 3/2 - 9(b/A)^3 - (3/2) C/A] > 0

unless T=0. Under hypothesis 2 use z=1+2t_1>=0 and ||f||_2^2<=1/4.
The power gap is at least

    T [6 - 9 b/A - (4+(3/2) C/A)/4] > 0.

For the last inequalities it suffices that b/A<.484 and C/A<.117.
Since R is the likelihood ratio to uniform input's output, the
strict increase of E R^(3/2) is the strict decrease of Rényi entropy.

Run `python3 -E -B -O papers/four-adder-two-walsh/verify_parity_gated_bias.py`
for exact arithmetic on the constants and Fenchel margins. No
dimension sampling is used. The conditional-probe and analytic
hypercontractive reduction are prose, not Lean-verified or independently
reviewed. The additional argument below removes the remaining bias restriction.

## Removing the bias restriction when ell=1

Write mu=E f and assume mu>=0 by reflecting the selected bit. The
other output coordinates have exactly their fair reference law.
Under their product escort each individual row is uniform, even
though the rows are not independent. Hence the selected output
count, averaged over those escort columns, has a law rho of mean
2+2mu. Jensen in each count cell lower bounds its conditional
power average by the power of rho. With z(k)=1+(k-2)/4,
Holder gives sum rho(k)^(3/2) >= (1+mu/2)^(3/2)/sqrt(55/8).
For mu>=.44 this already exceeds Z/64, the fair one-bit power.

For mu<=.44, put m=mu^2, f0=f-mu, and
d=||T_sqrt(A) f0||_2^2 <= A(1-m), x=m+d, y=m/x. For x=0
there is nothing to show. Let d_o be the part of d from odd
Walsh supports. It obeys d_o>=max(0,d-A^2(1-m)); the degree-one
part is at least max(0,d_o-A^3(1-m)). If rho_b=b/A,
the negative contribution from E t2 divided by -A is at most

    rho_b*m + rho_b^3*(d-d_o) - rho_b^2*max(0,d_o-A^3(1-m)).

This keeps the strictly positive degree-two contribution of g
from the degree-one part of f0. The quartic error is still
bounded below by -C x.

Let U0(Y) be the conditional single-row probe of f0 on the
other columns. Test with the positive part of
1+M_1(K)(a mu+b_* U0), where a=9/5 and b_*=4/5.
For the probe term factor M_1 M_3 on the selected column. In
the rest, the weighted probe-cubic is b_* I_f + (a-b_*) mu E t3(f).
With theta=(lambda/A^(1/3))^2 < .887, the interpolation bound
(first splitting off the constant coefficient) gives

    |I_f| <= [m + theta d^(2/3)(1-m)^(1/3)]^(3/2).
    |mu E t3(f)| <= m^2 + 3 m rho_b d + sqrt(m) d^(3/2).

For the second inequality expand f=mu+f0. The cubic on f0 alone
has three equal imaginary scales i sqrt(b) on fair signs and
its absolute value is at most d^(3/2) by the L^2 to L^3
contraction at scale 1/sqrt(2), using 2b<A. The two-point
contraction follows after pairing opposite signs (complex
inputs are bounded by the corresponding real magnitudes):
for t<=1, the square comparison is
(1+2t^2)^3 >= (1+3t^2)^2; for t>=1 it is
(1+2t^2)^3 >= (t^3+3t)^2. Both are polynomial inequalities.

Put M=b_*+(a-b_*)sqrt(m), a bound on the absolute test perturbation.
Reflection of the selected bit changes its sign. The paired
positive-part cubes equal the ordinary paired cubes plus
(|perturbation|-1)_+^3/2. The ratio of that extra term to the
squared perturbation is bounded using monotonicity of
(M-1)_+^3/M^2. Applying Fenchel, dividing the power gain by A x,
and using the displayed bounds yields the following lower bound:

    6(a m+b_* d)/x
    - 2(b_* |I_f|+(a-b_*) |mu E t3(f)|)/x
    - 9 [rho_b*m+rho_b^3(d-d_o)-rho_b^2 (d_o-A^3(1-m))_+]/x
    - 1.5 C/A
    - [1.5+(M-1)_+^3/(4M^2)] (a^2 m+b_*^2 d)/x.

In the cubic term, 2 is the factor from 4 choices of three rows,
the Fenchel exponent 3/2, and |D|/A=1/3. Clipping only increases
the linear contribution since R>=0. The score uses upper bounds
for the absolute values and the smallest permitted d_o, because
the third line is increasing in d_o.

The companion interval check uses x in [0,.343], y in [0,1],
m=xy<=.44^2 and d=x(1-y)<=A(1-m). It divides terms algebraically
by x before interval evaluation wherever possible, using safe
bounds for the box touching x=0. It checks the above lower
bound >.01 on a covering by outward-rounded integer boxes.
All constant intervals, including the large-bias bound, are
checked in the separate exact field verifier.

Run `python3 -E -B -O papers/four-adder-two-walsh/verify_unbalanced_graph.py`.
The two-domain decomposition proves the result for every
conditional last-bit law: no balanced-output, deterministic,
or symmetry assumption is needed.
