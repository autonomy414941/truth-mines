# Four-adder entropy for parity-gated densities

Let U be uniform on a binary cube in sign coordinates. Let S be a
nonempty set of coordinates, ell its size, and let f on the complementary
cube satisfy |f|<=1. Set p/U=1+g with g=chi_S f. For four iid inputs at
Rényi order 3/2, the uniform input has strictly larger output entropy
unless f=0, provided one of the following holds:

1. ell>=2, or ell=1 and E_U f=0;
2. ell=1 and |f|<=1/2 (without a mean restriction).

The first case includes the graph of every balanced Boolean function:
all its argument bits are independent and fair, and its output bit is
fair but dependent on them. Choosing f of mixed complement parity shows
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
reviewed. An unbalanced Boolean function of intermediate bias is not
covered unless its conditional bias satisfies hypothesis 2.
