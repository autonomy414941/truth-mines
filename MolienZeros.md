# The first zeros of Molien series and the convergence half-plane of the damped products

Independent audit of the two universal nonvanishing conjuncts of Statement.lean at e44a189911, and a replacement theorem. The analytic result applies also to the undamped invariant Hilbert series for *every* irreducible representation of a compact connected simple group as the highest weight tends to infinity, including along walls. It is a result about averaged series. It implies no obstruction to the actual symmetric-power lift.

## 1. Two positive integral formulas and a short disproof

Write N=k+1 and let dg be probability Haar measure on SU(2), or (2/pi) sin^2 theta d theta on classes 0<=theta<=pi. For each of the central and spectral factors with X=q^(-s) and t=1/q, character orthogonality gives

    H(X) = integral W(g) det(1-X Sym^k g)^(-1) dg,                    (1)
    W(g) = sum_{a>=0} t^a U_{2a}(g) u_a,       u_a=1 or U_{2a}(alpha).

Here U_j is the trace of Sym^j and diagonal roots are inverse pairs. For |X|<1 expansion in symmetric powers is absolutely summable since the dimension bound is (1-|X|)^(-N). Also |u_a| <= (2a+1) A^(2a), A=max(|alpha|,|alpha|^(-1)). Thus one can interchange the two sums and the integral if t A^2<1. Only even modes are retained, exactly as in the definition. The densities have integral one, are even under g -> -g, and are strictly positive for a unitary parameter. Indeed, writing x=cos theta, the central density is

    (1+t)/((1+t)^2 - 4t x^2).

The spectral one is the average at r=sqrt(t) and -r of

    (1-r^2) / ((1-2r cos(theta+phi)+r^2)(1-2r cos(theta-phi)+r^2)),
                 alpha=exp(i phi).

This follows by summing the two geometric series after multiplying the sines. The limiting coincident-angle values follow by continuity. For a real nonzero alpha the two parentheses are complex conjugates, and for a unit-modulus alpha both are positive. There is no singularity since |r|A<1. Under A<=q^b for a fixed b<1/2 all these densities lie in a bounded equicontinuous family with uniform positive lower bound, by the series estimate and the displayed formula. In particular H(x)>0 for real |x|<1 by the conjugate pairing of the eigenvalues.

**Counterexample.** Take the ground Q, empty omitted set, alpha=1 everywhere, k=4095, q=2. The parameter family satisfies both size and summability conditions. In either version W>=1/32 by the preceding formulas. If H had no zero for |X|<1/2, it would have an analytic logarithm f with f(0)=0 and Re f<=N log 2 there. Since k is odd, H is even, so f has zero linear coefficient. The Carathéodory coefficient estimate (apply the Fourier coefficient bound to the nonnegative function N log 2-Re f on circles tending to radius 1/2) gives

    log H(1/16) <= 2N log 2 sum_{j>=2} 8^(-j) = 2N log 2 / 56 < 147.

On 0<=theta<=1/(2N) all eigenangles have cosine at least 7/8, hence at X=1/16 every denominator factor has modulus <=1-3X/4 by squaring. The mass there is >=1/(6144 N^3), since sin theta >= theta/2 and pi<4. All other contributions are positive. Therefore

    log H(1/16) >= 3N/64 - log(6144 N^3) > 158,

a contradiction. Every zero in the punctured disk gives zeros of the product with Re s>1. Absolute convergence there does not exclude a zero local factor. Both claims in the cited statement must lose their blanket nonvanishing clause. They may keep HasProd there and the requirement F(2)!=0 in the continuation definition.

For clarity, with the rank-one-square summability condition of that statement the products converge absolutely and locally uniformly for Re s>1/2 (allowing zero factors). The coefficients in (1) of degree >=2 give O_k(q^(-2 Re s)) for the tail at large q. Degree one is zero for odd k, and otherwise bounded by N t^(k/2) A^k <= N t A^2 for k>=2. Sum by the stipulated convergence of sum A^2 q^(-sigma) for each sigma>1. At positive real s in that half-plane the products are strictly positive.

## 2. An asymptotic theorem for compact simple groups

Use any compact connected group G with nonabelian simple Lie algebra, a bi-invariant metric, h=dim G, and Riemannian volume V. Weights are real linear forms in the convention exp(i lambda(X)). For an irreducible representation rho_lambda of dominant highest weight lambda put

    D = dim rho_lambda,    M = ||lambda + rho||,     L=log M,
    B_M = h L + (h/2) log L,                         (2)

where rho is the half-sum of positive roots. Let M tend to infinity without any restriction on the direction. Let W be a continuous nonnegative Haar-probability density from a uniformly bounded, equicontinuous family, bounded away from zero at the center, and write

    H_lambda(X) = integral_G W(g) det(1-X rho_lambda(g))^(-1) dg.

Write omega_lambda for the central character, Omega for its image, and set

    A_w = (2 pi)^(h/2) / V   sum_{z in Z(G), omega_lambda(z)=w} W(z),   w in Omega,
    A_* = max_w A_w.

**Theorem 1.** Uniformly for the indicated data,

    D min {|X| : H_lambda(X)=0} = B_M - log A_* + o(1).                 (3)

Close to each central direction there is a sequence of simple zeros. More precisely, for bounded real parts and |Im u|<=C sqrt(L) with any fixed C,

    H_lambda(w^(-1)(B_M+u)/D) = 1 + A_w exp(u) + o(1).                (4)

Consequently for each integer j with |2j+1| pi<=C sqrt(L) a simple zero lies at

    D w X = B_M - log A_w + (2j+1) pi i + o(1),

with uniform error. These account for all zeros with D|X|<=B_M+C_0 for any fixed real C_0 (enlarge C depending on C_0). Counting multiplicity, their number in that disk is

    sqrt(2h L)/pi sum_{w in Omega} sqrt(max(0,C_0+log A_w)) + o(sqrt L).    (5)

For W=1 this gives the least modulus of a zero of the numerator of the Hilbert series of the polynomial invariants on the dual module, and the first band of zeros, independently of a presentation by generators. Indeed taking invariants of symmetric powers is Haar averaging, and denominators of a Hilbert–Serre presentation are products of 1-X^j. The metric dependence cancels in (3) to the precision stated.

### 2.1. Uniform character estimates

Let f_lambda=tr rho_lambda / D. We record the localization estimates since a pointwise character limit is insufficient, especially near the Weyl walls.

First, outside fixed small neighborhoods of the center, |f_lambda|=O(1/M). To see this work on the maximal torus near any fixed noncentral element g_0. Let Psi be the proper subsystem of roots taking value 1 at g_0. In the Weyl numerator group the alternants by left cosets of the subsystem Weyl group, in the sense of taking the sets W_Psi w. Divide each such alternant by the subsystem denominator. Up to a unit-modulus exponential and a sign the quotient is a character of the subsystem with parameter w(lambda+rho), moved into its positive chamber. This follows directly from the Weyl formula on the simply connected compact group of that subsystem, by lifting the torus element to the Lie algebra. Its modulus is bounded by its dimension, a constant times

    product_{alpha in Psi^+} |<w(lambda+rho),alpha^vee>|.

The omitted denominator factors are bounded away from zero on a neighborhood. On dividing by D the remaining upper bound for each summand is a constant divided by the product over the complementary positive roots of these same absolute pairings. Each factor is a positive integer, and at least one is >=c M. Indeed the span of the complementary roots is invariant under the subsystem reflections, and also under the remaining reflections since their roots are in the span. It is nonzero, so is the whole space by irreducibility. The same is true for the coroot span. Compactness gives the assertion. The full Weyl dimension formula similarly gives D>>M.

Near the identity write g=exp(Y/M) in orthonormal coordinates. By the compact Kirillov formula, with the square root J of the Jacobian of exp normalized to 1 at zero,

    J(Y/M) f_lambda(exp(Y/M)) = integral_G exp(i <Ad(g) eta,Y>) dg,
                         eta=(lambda+rho)/M,

using the metric to identify duals. For the normalization see for instance [J. Lie Theory, 10.5802/jolt.710, p.3](https://jolt.centre-mersenne.org/item/10.5802/jolt.710.pdf). The integral has probability measure since its value at zero is one. Uniformly for unit eta, the right side has modulus <1 for Y!=0, and is O((1+||Y||)^(-c)) for some c>0. Here is a proof covering singular limiting eta. The phase <Ad(g) eta,U> for unit U is real analytic and nonconstant (its mean is zero and the orbit spans). Equality in the triangle inequality is therefore impossible for nonzero frequency. At each (g,eta,U) some positive-order directional derivative in an analytic chart is nonzero by analyticity and polarization. On a finite cover of the compact parameter space and G one has such lower bounds of bounded order. Use a smooth partition in these charts and integrate along the selected directions on coordinate boxes. Van der Corput gives a uniform inverse power, using integration by parts for order one. This proves the decay. Near zero the first moment vanishes and the invariant covariance is I/h by irreducibility and trace. Hence

    f_lambda(exp(Y/M)) = 1 - ||Y||^2/(2h)
                         + O(||Y||^3 + ||Y||^2/M^2).                  (6)

These arguments give uniform bounds near all central elements by multiplication by their phases.


### 2.2. The central integrals

Write Y_0=D X. For |Y_0|<=B_M+C_0, and also for |Y_0|=O(L) later, the integrand without W is

    exp(Y_0 f_lambda(g)) (1+O(L^2/D)).

Indeed terms of order >=2 in its logarithm are bounded by D sum_{j>=2}|X|^j/j. Outside the balls g=z exp(Y/M), ||Y||<L^b around the center, take b sufficiently large in §2.1 to get |Y_0 f_lambda|=o(1). Thus this region contributes 1+o(1). Inside each such ball the measure in the coordinates Y is M^(-h) times a smooth density tending uniformly to 1/V. In the region epsilon<=||Y||<=L^b the normalized character is bounded by 1-c_epsilon by compactness and the uniform decay. Its integrated contribution is o(1) since

    M^(-h) L^(bh) exp((1-c_epsilon)(B_M+C_0)) = o(1).

This uses fixed small epsilon and includes all points not in the central saddle regions.

Within ||Y||<epsilon put a=Y_0 omega_lambda(z). If Re a <= h L/2 the estimate from (6) gives an o(1) integral for small epsilon. Otherwise (6) bounds the exponential modulus by exp(Re a-c L||Y||^2), with c>0 independent of direction after reducing epsilon. Consequently the contribution is O(exp(Re a-B_M)). It is o(1) unless Re a >= B_M-O(1), in the sense that it tends to zero on any sequence on which the difference tends to minus infinity. For the remaining cases we have a/L -> h and |Im a|=O(sqrt L). With Y=V_0/sqrt L, dominated convergence against a fixed Gaussian now gives

    exp(a-B_M) ( (2 pi)^(h/2) W(z)/V + o(1) ).

The estimates are uniform by the same bounds and equicontinuity. Since the central phases belong to a fixed finite set, only one phase can contribute at this scale. This proves (4), including uniformity in the specified rectangle. For that rectangle one first uses a possibly larger fixed C_0, since |B_M+u|<=B_M+O(1).

For any phase the corresponding simple zeros follow by Rouché on circles of fixed arbitrarily small radius about the stated centers. The lower bound for (3) follows from the integral estimates: any zeros in the stated disk must have one contributing phase, and the real part of u there must be -log A_w+o(1). Conversely take the zero with imaginary part near pi for a maximizing phase. For completeness of the list, the estimates imply a uniform bound below on Re a-B_M for a contributing phase at a zero (choose a sufficiently negative cutoff in the exponential bound). Its imaginary part must be O(sqrt L). In that rectangle |1+A_w exp(u)| is bounded below uniformly outside the small circles by periodicity and the two-sided bounds on A_w. The radial coordinate of the listed zero is

    B_M - log A_w + ((2j+1) pi)^2/(2 h L) + o(1)

uniformly for these j. Counting odd multiples of pi and squeezing with radial errors of either sign proves (5), even when one summand is at its threshold. This proves Theorem 1.

## 3. The SU(2) limits and the location of the rightmost Euler zeros

For the round three-sphere metric we have V=2 pi^2, h=3, D=M=N. At -I the phase is (-1)^k, and the two weights W(0), W(pi) in angle notation agree. Put

    B_N = 3 log N + (3/2) log log N,
    A_k(W) = (1 + 1_{2|k}) sqrt(2/pi) W(0).

For (1) we therefore have

    N min |X_zero| = B_N - log A_k(W) + o(1).                         (7)

In particular this answers the same question for the Hilbert series of SL(2)-invariants of binary k-forms, by putting t=0. In that case H(X) is the mode R_{k,0} and W=1. All the errors are uniform over places for the families of §1 with a fixed exponent b<1/2. Let q_0 denote the smallest norm outside the finite omitted set and let A_max be the maximum of A_k(W_v) over that norm. For either damped product the rightmost real part of a zero in its initial convergence region, for k sufficiently large, is

    (log N - log(B_N - log A_max + o(1))) / log q_0.                   (8)

Indeed each punctured-disk local zero converts to a vertical progression of s-values with the given real part and spacing 2 pi / log q. Norms at least q_0+1 have a strictly smaller upper bound for large k by (7) and the uniform bounds on A_k. Only finitely many places give the winning norm. In the absolute convergence region the Euler product cannot vanish in the absence of zero local factors. The right side tends to infinity. This is true also for an actual fixed unitary GL(2) cusp with the usual normalized unramified Satake parameters, using any uniform bound below 1/2, for instance Blomer–Brumley. No choice of a nonautomorphic family is needed to exhibit failure in large degrees.

### 3.1. All bounded windows at the logarithmic scale for SU(2)

There is a second, different feature for even k which is invisible in the least-modulus asymptotic. Write L=log N and put

    a = 1 for k odd,
    a = -sin u/u for k even, with pi<u<3pi/2, tan u=u.

**Theorem 2.** Along either parity, counting zeros with multiplicity in the scaled variable z=N X/L, the locally finite measures

    (1/L) sum_{H(X)=0} delta_{N X/L}

on bounded windows converge vaguely to

    (1/(2 pi)) (length on Re z = 3) + (a/(2 pi)) (length on Re z = -3/a).

Here use zeros in |X|<1 and restrict the formula to each fixed compact window once N is large. This assertion also allows W to vary as in §1, including W=1.

**Proof.** We prove the local L^1 limit

    log|H(zL/N)| / L  -->  max(0, Re z - 3, -a Re z - 3).             (9)

In the SU(2) case the normalized character is real,

    f_N(theta) = sin(N theta)/(N sin theta).

On theta=x/N for bounded x it is sinc(x)+O(N^(-2)) with the same estimates for any fixed number of derivatives, and at pi-x/N it is (-1)^k times this function. Away from endpoint layers of thickness L^2/N its modulus is O(1/L^2), so that part of the integral tends to 1. For bounded z the remaining layers have mass O(L^6/N^3). At the positive maximum the scaled extremal points are x=0 on one or both sides, with quadratic term -x^2/6. For odd k the minimum is the negative copy on the opposite side. For even k the global minimum of sinc on x>=0 occurs at the unique u stated above, with sinc''(u)=a. Indeed the stationary equation is tan x=x, and all later negative lobes have absolute value <=1/(3 pi)<2/(3 pi), the absolute value at 3 pi/2. In the layers L^2>=x>=C, |f_N|<=2/C. These estimates isolate the extremizers with a fixed strict gap off any fixed neighborhoods in the scaled coordinate.

For -3/a<Re z<3 the layer integrals are o(1). For Re z>3 the contribution of the dominant endpoints is

    N^(z-3) L^(-3/2) ( (1+1_{2|k}) W(0) (2/pi)
                         integral_0^infinity y^2 exp(-z y^2/6) dy + o(1) ).

This follows by x=y/sqrt L. The error from the higher terms in the determinant logarithm is uniformly relative O(L^2/N) before integration, and the Gaussian bound for absolute values makes it negligible relative to the displayed scale. The analytic leading factor is nonvanishing, uniformly away from zero on compact subsets of this half-plane. For odd k on the left use the same formula with -z. For even k and Re z < -3/a the two neighborhoods of u dominate. With x=u+y/sqrt L the contribution is

    N^(-a z-3) L^(-1/2) ( (4/pi) W(0) u^2
                           integral_R exp(a z y^2/2) dy + o(1) ).

Here W(0) is correct even though the scaled extremum is interior, since the angles are u/N+o(1/N) on one side and the reflection on the other. The same gap estimates make all excluded regions negligible. This proves (9) locally uniformly off the two lines. The subharmonic functions on the left are locally uniformly bounded above by the determinant estimate and have value zero at zero. Subharmonic compactness therefore gives L^1_loc convergence: every subsequential limit agrees almost everywhere with the right side, and compact divergence to minus infinity is impossible. Apply the distributional Laplacian divided by 2 pi and use positivity of the measures. QED


## 4. The quintic test and what an evading cusp would have to do

For the spectral version let k=5, Z=X^2, write D=(1-Z^2)(1-Z^3)(1-Z^4) within this section and let R_a(X) be the integral in (1) with density U_{2a}. We prove two statements.

* There are tempered parameter families over every number field outside any finite set with all four prime-norm means of U_2,U_4,U_6,U_8 equal to zero and with **no** local zeros in |X|<1 for all sufficiently large norms. Their global meromorphic functions on Re s>0 have no right-half-plane zero cluster on the imaginary axis.
* Suppose instead that the parameters are the normalized parameters of an actual unitary GL(2) cusp with cuspidal symmetric powers through 4. In the absence of an imaginary-axis natural boundary from inward quintic zeros, almost all local parameters (with only finitely many exceptions) are tempered. Moreover for some delta>0,

      sum_{v good} q_v^(-1+delta) |U_8(alpha_v)| < infinity.              (10)

  They must concentrate, with a power saving in distance, on the same four projective classes as in the construction. The exponent in (10) need not be effective. This gives an alternative to the much weaker condition that the means vanish.

### 4.1. A finite certificate and uniform perturbation

Put P_a=D R_a. To verify the formulas below use W_5={-5,-3,-1,1,3,5} and

    G_w(y)=(1-y^2) / product_{j in W_5, j!=w} (1-y^(w-j)).
    R_a = sum_{w=1,3,5} [y^(2a) G_w(y)]_{y^(2w)=Z}.                    (11)

The brackets mean take the constant coefficient of the reduced representative. Indeed by character orthogonality take the Laurent coefficient of x^(2a) in (1-x^(-2)) product_{j in W_5}(1-X x^j)^(-1). Moving the circle to infinity gives the sum of averages over y^w=X at the outer poles x=1/y, with no residue at infinity. The coefficient is unchanged by negating X (replace x by -x), giving the averages on y^(2w)=Z as claimed. Thus for shift E in a,

    (E-Z)(E^3-Z)(E^5-Z) P_a = 0.

The nine initial values, listed as coefficient vectors starting in degree zero, follow by (11) by inverting the denominators modulo y^(2w)-Z. Omitted high coefficients are zero.

    0    1  0  0 -1  0  0  1
    1    0  1  0  1  0  1
    2    0  0  2  1  2
    3    0  1  1  3  1  1
    4    0  0  2  2  4  2  1 -1 -1
    5    0  1  1  3  3  4  1  0 -1 -1
    6    0  0  2  3  5  3  3  0 -1 -1 -1
    7    0  0  1  4  4  6  3  2 -1 -2 -1 -1
    8    0  0  1  2  6  6  6  2  0 -2 -2 -1 -1

In particular P_0=Phi_18. All P_a are polynomials by the recurrence, with bounds C^(a+1) in any fixed disk (C depends on the disk). Also P_a(0)=0 for a>0. The sum

    Q(Z)=D H(X)=sum_{a>=0} t^a U_{2a}(alpha) P_a(Z)

is analytic on any fixed disk once h=t A^2 is sufficiently small, and equals P_0+O(h) there with the corresponding estimates after truncation. It is rational in Z by the recurrence and the geometric formula for U_{2a}, with a derivative in the repeated-root case. On |Z|<=1 there is convergence for all h<1, since the companion matrices there have spectral radii <=1 and powers bounded by O((1+a)^8) uniformly (use a unitary triangularization and separate at most eight strict jumps).

The entries P_0 through P_3 are reciprocal of weight six. At every root r of P_0,

    Re(P_4(r)/(r P_0'(r))) = (P_4(r)-r^6 P_4(1/r))/(2 r P_0'(r)) = 1/6,

the last identity by reduction modulo P_0. Each circle of small fixed radius about a root of P_0 contains one simple root of Q for small h, and these account for all possible roots on |Z|<=1 by compactness or Rouché. Truncate before a=4. Its root there has modulus one by reciprocal conjugacy and uniqueness. Expanding the full root Z_r about that root (which is r+O(h)) gives uniformly

    log |Z_r| = - t^4 U_8(alpha)/6 + O(h^5).                          (12)

Consequently an unbounded sequence of real parameters in absolute size A moving to infinity gives inward zeros when h tends to zero, since U_8 is then asymptotic to A^8. Even for A close to one, real nonzero alpha gives U_8>=A^8. Thus every sufficiently large nontempered place has inward zeros under any of the fixed exponent bounds above.

### 4.2. Evasion with all four means

Use theta_j=j pi/9 for j=1,2,3,4 and weights b_j=(4/9) sin^2 theta_j. They sum to one and the weighted values of U_{2a} average to zero for 1<=a<=4 by the discrete sine orthogonality on j=1,...,8 and reflection. At every node U_8 vanishes simply. For each sufficiently small t choose the nearby angle solving

    U_8(exp(i theta_j(t))) = -sqrt(t).

All six roots in (12) are strictly outside the unit circle, with log modulus t^(9/2)/6+O(t^5). This choice makes the leading term dominate without a next-order sign calculation.

Order the places by norm, breaking ties in any fixed manner. Assign index j according to which of the four successive intervals of lengths b_j contains the fractional part of n sqrt(2) for the n-th place. Use alpha_v=exp(i theta_j(1/q_v)) for large norms and arbitrary unit-circle values at the remaining finitely many places. Equidistribution of irrational rotations gives the prescribed frequencies and the perturbations tend to zero. The prime ideal theorem then gives all four means with normalization log x/x.

For both assertions of §4 the t=0 product has the continuation

    zeta_F^S(4s) zeta_F^S(8s) zeta_F^S(12s) zeta_F^S(18s) / zeta_F^S(36s)

by P_0=(1+Z^9)/(1+Z^3). For Re s>=epsilon>0 the local correction Q/P_0 is 1+O_epsilon(q^(-2 epsilon) h) for the tail by P_a(0)=0, Cauchy's estimate and the polynomial bounds. These errors are summable by the hypothesis in §1, automatic for a cusp by Rankin–Selberg since A^2 is bounded by a constant times 1+|tr pi_v|^2. There are no poles of the corrections in Re s>0. For the evading family the tail is also zero-free, and each exceptional factor is rational in q^(-2s), proving nonaccumulation. This does not assert meromorphic continuation across the axis. Conversely infinitely many places giving inward zeros give a natural boundary at every point of the axis, since the roots approach modulus one, the vertical spacings pi/log q tend to zero and the fixed zeta ratio has locally only finitely many poles.


### 4.3. Power saving for the evasion of an actual cusp

Suppose inward zeros occur at only finitely many places. By (12), after discarding finitely many places the parameters are tempered and the positive part of c_v=U_8(alpha_v) is O(1/q_v). The partial Rankin quotient

    L^S(s,Sym^4 pi x (Sym^4 pi)^vee) / L^S(s,Sym^3 pi x (Sym^3 pi)^vee)

is holomorphic and nonzero near 1 by the simple poles with nonzero residues (local factors removed are regular and nonzero there). Its logarithm on the right of 1 differs from sum c_v q_v^(-s) by a function regular on Re s>1/2, by the Clebsch–Gordan identity also on powers and temperedness outside the enlarged S. Thus the Dirichlet series with coefficients |c_v|=2(c_v)_+ - c_v continues holomorphically to a neighborhood of 1, since the first term gives an absolutely convergent series on Re s>0. Landau's theorem for nonnegative coefficients gives (10). Explicitly, center a Taylor expansion at 1+epsilon with radius greater than 2 epsilon for epsilon sufficiently small. At 1-epsilon the terms in the expanded sum over prime ideals and Taylor orders are nonnegative, so interchanging the two sums gives the assertion.

In the projective coordinate x_v=alpha_v^2+alpha_v^(-2), U_8 is the monic quartic x^4+x^3-3x^2-2x+1 with four distinct roots x_j=2 cos(2 theta_j). Thus the sum of distances to the nearest node up to norm Y is O(Y^(1-delta)), after reducing delta if necessary. The frequencies of the nearest nodes tend to b_j. Indeed the prime ideal theorem for the Rankin–Selberg diagonals for degrees 1 through 4, applied by consecutive differences, gives prime-norm means zero for U_2,U_4,U_6. The boundedness here makes prime powers negligible. One may use the classical Wiener–Ikehara argument for each diagonal since the coefficients are nonnegative outside S, there is only the simple pole at 1 on the line and no zeros there by Rankin–Selberg nonvanishing. A nonzero continuous norm self twist is excluded by the central character. Replacing x_v by its nearest node makes an error of vanishing mean in each fixed polynomial. The four functions 1,U_2,U_4,U_6 are monic of degrees 0 through 3 in x, so interpolation forces the stated frequencies. In particular the projective order-three node has frequency 1/3 and the other three nodes are projective order nine.

The converse obstruction in §4.2 concerns artificial families. Neither it nor (10) produces an evading cusp, and no contradiction for a general nonalgebraic cusp is asserted here.

### References for inputs

The uniform local estimate can be taken from Blomer–Brumley, *On the Ramanujan conjecture over number fields*, Ann. of Math. 174 (2011). We use the ordinary Rankin–Selberg pole theorem of Jacquet–Piatetski-Shapiro–Shalika and nonvanishing on the line of convergence (see also Brumley, *Effective multiplicity one on GL(n) and narrow zero-free regions for Rankin–Selberg L-functions*, Amer. J. Math. 128 (2006)). The polynomial certificate of §4 and the elementary numerical inequalities in §1 are reproduced in MolienCheck.py.
