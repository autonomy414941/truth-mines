# Two logarithmic slopes for the same flat gauge block

Consider the four-dimensional SU(2) Wilson action with a hard gauge block obtained by averaging parallel transports as quaternions and normalizing their length. The choice of paths can change the logarithmic growth of the one-loop coefficient even with **identical tree-level physical blocking**. Here are two examples, with a proof and an explicit expression for the difference.

## Statement

Use unit quaternions with action beta times the sum of 1 minus the real part of the elementary plaquette holonomy. Write Delta_n for the one-loop action's zero-momentum stiffness shift under a block of side n, per coarse volume. The precise definition by a constant test flux and its quadratic fluctuation determinant is given in Section 1. It includes coarea for the pushforward to coarse Haar measure. This is a coefficient at the saddle connected to the identity, with the weak-coupling expansion performed at each fixed n.

* For a one-step block of side n from the lower corner with uniform offsets and uniformly random monotone access paths,

      Delta_n = [-11/(3 pi²) + gamma] log n + O(1),      gamma > 0 .

  Section 5 gives gamma by converging integrals.

* For a composite block of m repetitions of any fixed full-offset map specified below, of factor l>=2 and n=l^m,

      Delta_n = -11/(3 pi²) log n + C_block + O_l(n^(-2/3)) .

  This includes the same path law repeated at factor two. Constants can depend on the chosen fixed map.

A common scalar-row change to the derivative by a coarse gradient has zero effect on the coarea-adjusted determinant. At a commuting background with small flux, however, differentiation after polar projection produces a transverse term. For monotone paths its coefficient has nonvanishing negative Sobolev energy **per logarithmic length interval**. Iterating fixed-factor maps removes this effect by a summable bound on the nonflat derivatives. These conclusions refer to the specified constrained determinants and do not imply any change of the continuum beta function, a convergence domain for the full renormalization group at finite coupling or a physical mass gap.

For context, Bałaban, [Commun. Math. Phys. 109, 249–301 (1987)](https://doi.org/10.1007/BF01215223), constructs localized effective actions and coupling renormalization in the small-field region. Gauge-covariant block averaging occurs, for example, in DeGrand, Hasenfratz, Hasenfratz and Niedermayer, [hep-lat/9506030](https://arxiv.org/abs/hep-lat/9506030). For classical and one-loop effects of fixed-point actions in the O(N) model see Hasenfratz and Niedermayer, [hep-lat/9706002](https://arxiv.org/abs/hep-lat/9706002). The question here is how much freedom remains at one loop after fixing the complete linear physical quotient. The argument uses the background-field calculation also used for straight-link decimation. The needed identities and estimates are included here.

## Definition of the maps

For each oriented coarse link from cell z to z+e_i choose y uniformly among the n^4 offsets in the discrete cell [0,n-1]^4. Follow an access path from nz+c to nz+y, the straight n-step segment in direction i, then the translated inverse of the same access path, ending at n(z+e_i)+c. Use one law of access paths for all directions. Average the product quaternion over endpoints and paths. Divide by its Euclidean norm near the identity, where the norm is positive. This commutes with the endpoint left and right group actions. All derivative calculations take place in this open neighborhood. The first example uses c=0 with all shortest paths to y equally likely. In the second, at each step use this construction with n replaced by the fixed l, any fixed in-cell anchor and the same fixed conditional law of bounded-length in-cell access paths.

The flat derivative on physical fields is the map induced by

    (J_n v)_i(z)=n^(-4) sum_y sum_{j=0}^{n-1} v_i(nz+y+j e_i).

Indeed the access and return variations at identity combine into a single coarse gradient of the mean access row. Also J_n d is the coarse gradient of the cell mean, and J_l J_n=J_(ln) by digit decomposition and concatenation. All these maps thus agree on the flat quotient at a given n.

# 1. Constrained determinant and magnetic symbols

Use test flux b, writing positive fine links in the diagonal subgroup with phases b (x_0 delta_{i1}-x_1 delta_{i0})/(2n²). Opposite staples cancel in each plane, so the Wilson gradient vanishes. Let H be the Hessian of the action divided by beta, d the full infinitesimal gauge map, E point embedding of coarse site fields at the anchors, and d_f the restriction of d to potentials vanishing at these anchors. Let C be the differential of the actual block in left velocities, g the coarse infinitesimal gauge map at its output, and set

    Q_C=C C†,     K=ker C,     T T†=I-C† Q_C^(-1) C,
    B=T†(H+d_f d_f†)T,          G_f=d_f† d_f.

Here T is isometric inclusion of the kernel with induced metric. Gauge covariance and stationarity give C d=g E† and H d=0. All determinants are per coarse site in the infinite-volume sense below. Define Delta_n to be the second derivative at b=0 of

    (1/2) logdet_R B - logdet_R G_f + (1/2) logdet_R Q_C .

This formula results by splitting the fiber tangent orthogonally into fine-only gradients and the physical fluctuations. The orbit measure contributes sqrt(det_R G_f), the Gaussian contributes the inverse square root of the horizontal determinant, and coarea contributes 1/sqrt(det_R Q_C) to the density. The gradient block of B has determinant det_R G_f. Neutral velocities are real, while on the charged plane use the complex upper off-diagonal coordinate, so the real trace there is twice the complex trace.

All matrix functions near zero flux are defined through their derivatives of order at most two. For fixed n the flat symbols of Q_C, G_f, B are uniformly positive. The central Fourier multiplier of J_n has full rank by the sine ratios in Section 3 (each central normalized geometric average has modulus at least 2/pi). The gradient identity gives the missing longitudinal image of C at nonzero coarse momentum, and the zero-momentum central multiplier is unchanged. At zero momentum zero curl gives a gradient plus a constant, whose constant part the constraint kills. At other momenta all curl-free fields are gradients. Vanishing coarse gradient forces the primitive to vanish on the anchors up to a constant. This proves the physical positivity. The ghost is positive by the point constraint, and compactness gives all minima for fixed n. To avoid choosing a global frame, the fiber trace can always be computed on the ambient links with the compressed matrix extended by the identity on the orthogonal complement. Equivalently one may manipulate isometric inclusions as operators between ranges of orthogonal projections.

Use jets through b². The charged translation by r fine steps has the phase exp(i b (x_0 r_1-x_1 r_0)/n²). Composing two such translations adds the phase exp(i b (r_0 s_1-r_1 s_0)/n²). On symbols exp(i k dot r/n) this gives the associative product

    f * g = f g - i b (f_0 g_1 - f_1 g_0)
        - (b²/2)(f_00 g_11 - 2 f_01 g_01 + f_11 g_00)    mod b³ ,

with subscripts denoting momentum derivatives. Use dagger for adjoints hereafter. Smooth symbols are sufficient by the finite differential formula. Grouping into n^4-site cells uses the same magnetic translations by multiples of n, with each offset parallel transported directly to the cell anchor. The extra phases depend only on offsets and displacement, by the composition rule. Products and integrated traces agree between the two descriptions. In particular a full fine trace per coarse cell becomes a **sum** over fine momentum aliases, while a convolution sampled at both endpoints on coarse sites has symbol the **average** over aliases. These assertions hold first on translations by inspection of displacements, hence on smooth symbols.

Fix spectator coarse momenta (k_2,k_3) distinct from (0,0) modulo 2 pi. Integration in k_0,k_1 with normalized Haar measure and ordinary matrix trace is tracial (integration by parts). Hermitian base symbols positive definite at b=0 admit inverses and analytic functions through b², for example by expanding the resolvent at fixed momentum and integrating on a contour. Write LD for the integrated trace of the star logarithm. The usual positive Schur determinant identities hold with LD in place of log determinant. Indeed along a positive path the derivative is the integrated trace of X^(-1) * X', by cyclicity or the resolvent. A triangular congruence with identity diagonal leaves LD unchanged by scaling the off-diagonal from zero. A congruence by a positive matrix adds twice its LD by the same path argument. These statements use only the leading positivity. Unitary changes of frame preserve LD by cyclicity. The star inverses in this section exist since the chosen spectator momenta remove every full scalar zero mode.

Write E for the embedding of coarse vertex fields in the full vertex space and g for the coarse gradient. Put

    A=H+d d†,   G=d† d,   P=C A^(-1) C†,   R=E† G^(-1) E,   D=g† P^(-1) g.

Products of symbols in identities are star products. The exact charged formula up to b-independent constants is

    LD B - 2 LD G_f + LD Q_C = LD A - 2 LD G + LD P + LD D .             (1)

Indeed work with the inclusion T on K. All Schur manipulations apply to corners defined by projections. To realize them in a fixed matrix size, extend a positive matrix on the range by the identity on the complementary range, and a rectangular off-diagonal block by zero outside its input and output projections. The logarithm on a complementary identity has trace zero. Traciality carries the resulting functional calculus across partial isometries, first for polynomials by cyclicity and then for logarithms. The orthogonal complement is parametrized by C† Q_C^(-1/2), hence LD(T† A T)=LD A + LD P - LD Q_C by the Schur complement. Also LD G_f=LD G + LD R. The rank update B=T† A T - T† d E E† d† T contributes the LD of

    I - E† d† T (T† A T)^(-1) T† d E
      = R g† P^(-1) g R .

Use T(T† A T)^(-1)T†=A^(-1)-A^(-1) C† P^(-1) C A^(-1), A^(-1)d=d G^(-1) by H d=0, and C d=g E† by covariance. This gives (1). All frames and adjoints are on the actual constrained metric. No assumption of momentum-independent horizontal projection is made.

## Explicit small matrices

Let Q=[-pi,pi]^4, K=k+2 pi h with h running through n representatives per coordinate centered around zero. For the fine aliases use derivatives in K (equivalently k). Set

    L_n(K)=4 n² sum_i sin²(K_i/(2n)),    t=b/n²,    X=exp(i K_0/n),    Y=exp(-i K_1/n).

The full n² G has symbol L_n. Write A_n for the symbol of n² A. Start from L_n I_4. Add the following entries, with no other changes.

    00    n² [2(cos t-1) - (exp(it)-1) conj(Y) - (exp(-it)-1) Y]
    11    n² [2(cos t-1) - (exp(-it)-1) X - (exp(it)-1) conj(X)]
    01    n² [(exp(-it)-1) (X+Y+X Y) + (1-exp(it))]
    10    conjugate of 01.

For clarity, for the four cyclic signed plaquette velocities transported to a common frame, say v_1,...,v_4, and holonomy w_0+w, direct quaternion multiplication gives the second derivative w_0 |sum v_i|² + 2 w dot sum_{i<j} v_i cross v_j. Thus on the charged plane the j,l off-diagonal for j<l is the product of orientation signs times exp(-it) in the transported frame at flux angle t, with its conjugate for the reverse order. Each diagonal is cos(t). The four transports of the 01 plaquette before its orientation signs are I,T_0,exp(2it)T_1,exp(2it)I. Combine the quaternion Hessian entries with (I-T_i)(I-T_j)†. In ordinary exponential notation X Y represents the single translation by e_0-e_1. The two orders of multiplication of these magnetic shifts give opposite phases. As a check A_n d=d L_n for the corresponding d, exactly as required by gauge stationarity.

Write tau(U) for the pointwise b² coefficient of tr log_* U. If U=diag(u_i)+b V+b² W then

    tau(U) = sum_i [ W_ii/u_i + J(u_i) ] - (1/2) sum_{i,j} V_ij V_ji/(u_i u_j),
    J(u) = det(Hess u)/(2u²) - grad(u)^T adj(Hess u) grad(u)/(3u³) ,

using just the 0,1 derivatives. To check, expand the resolvent of U+s with r_i=1/(u_i+s). The first-order inverse is -r V r. In the diagonal second-order coefficient the brackets with V_ii cancel since {V_ii,r_i}+{u_i,-r_i² V_ii}=0. The second-derivative term is -r_i³ det Hess u_i + r_i^4 grad(u_i)^T adj(Hess u_i) grad(u_i). Integrate the negative of the coefficient from s=0 to infinity. This also proves the stated local formula without choosing eigenvectors at degeneracies.

In the charged expression write

    F_n(K)=2 tau(A_n)-4 tau(L_n),    Z_n(k)=2 tau(P)+2 tau(D).

The formula is the integral of sum_h F_n(k+2 pi h)+Z_n(k) on Q with normalized Haar measure. Combine the terms before integrating. The spectator-plane argument identifies this answer once integrability is proved, since the fiber logarithm on the left is regular at fixed n. We use the following estimates.

Write r=|k|. For a symbol U=sum b^m U_m modulo b³ use at k the norm

    |U|_r = max_{m+|alpha|<=2} r^(2m+|alpha|) |partial^alpha U_m(k)|,

where alpha ranges over the 0,1 directions. Matrix norms in fixed dimension are interchangeable. The star product is bounded by a numerical constant times the two norms. This follows immediately as each additional b consumes one derivative of each factor. In the normalized variables k -> k + r z, b -> r² b, all operations on these jets are finite polynomial or rational expressions. In particular on bounded sets with uniformly positive leading matrix the star inverse is uniformly Lipschitz. For diagonal leading matrices the functional r^4 tau is likewise uniformly Lipschitz by the explicit formula above. Scaling U by a positive constant does not change tau. All local normalizations here are by numbers fixed at the evaluation point, not functions differentiated with the symbol.

For the central alias, r^(-2) A_n and r^(-2) A_1 have bounded jets and leading eigenvalues bounded below. They both differ by O(r) in this normalization from the scaled continuum jet of |k|² I + b S with S_01=-4i, S_10=4i and other entries zero. This follows by Taylor bounds on the displayed symbols in the explicit formula above.

For clarity here are details for every noncentral alias. Write K=k+2 pi h, R=|h|>=1 with centered representatives. Then L_n(K) is comparable to R² uniformly (the endpoint bound |K_i/n|<=3 pi/2 suffices). Its derivatives of order j<=2 are O(R^(2-j)). The b coefficient of A_n and its first derivatives are O(1), O(1/n), while its b² coefficient is O(1/n²). Hence the inverse at order b^m and derivative order j, m+j<=2, is O(R^(-2-2m-j)).

For the bulk, put u=|k|² and v=k_0²+k_1². The leading homogeneous part of F_1 is

    H=2[2 J(u)-16/u²],    J(u)=2/u²-8 v/(3u³),

since the spin matrix has tr S²=32. The remainder is O(|k|^(-3)) by scaled smoothness. Angular averaging gives v=u/2 and the radial Haar density is r³ dr/(8 pi²). By exact dilation F_n(K)=n^(-4) F_1(K/n). Hence

    integral_Q [sum_h F_n(k+2 pi h)-F_1(k)] dk/(2 pi)^4 = -11/(3 pi²) log n .

Indeed the difference is integrable by cancellation on the central alias. Remove a ball of radius epsilon in coarse units, unfold aliases and dilate. The missing noncentral balls cost o(1) for fixed n. The surviving annulus epsilon/n<|k|<epsilon gives the stated logarithm. For the comparison below let g0_i=1-exp(i k_i). By the Ward identity A_1*g0=g0*L_1 and g0†*g0=L_1, the model P=A_1^(-1) gives D=L_1*L_1, and Z=-F_1 pointwise by one-element holomorphic functional calculus. This follows from the resolvent identity in the algebra of truncated derivatives at the given k, with nilpotent positive-order ideal.

# 2. Longitudinal cancellation and the charged phase

Write P_C=C A^(-1) C†, D_C=g† P_C^(-1) g. Suppose that as **magnetic jets**

    C_s=J+s g R

with one and the same g, arbitrary R, and positive leading P and D throughout 0<=s<=1 off the spectator origin. Then

    LD P_C + LD D_C = LD P_J + LD D_J .                                  (1)

This is exact even with cross terms and noncentral aliases. The derivative is the cyclic trace of W P', with

    W=P^(-1)-P^(-1) g D^(-1) g† P^(-1),     W g=0,    g† W=0 .

Each term of P' vanishes by cyclicity. Thus no model rank-one replacement is needed. This manipulation is only after the genuine Schur identity has been applied. The replacement J need not obey a gauge Ward identity. For interpolation between the point and common averaged endpoint rows, leading positivity follows since the coarse transverse image is unchanged and the image of fine gradients is the coarse longitudinal line (the interpolated functional on vertices is a nonzero probability row). Zero momentum uses the full-rank central alias.

## What fails under polar differentiation

Take the full-offset map with identical translated return paths. Choose y uniformly in the n^4 cube at the lower-corner anchor and use the same law of the path to y for every i. Work in the commuting 01 background of Section 1, with fine flux b/n². The variable b is the test flux. Use complex charged left velocities (upper off-diagonal entry in the two-by-two representation). The phase of a complete path product relative to the straight anchor wire is

    b t_i(y),    t_i(y)=(y_0 delta_{i1}-y_1 delta_{i0})/n .

This follows by summing oriented areas. The two copies of the access path cancel. By reflection of the uniform offset the polar direction has phase b mean(t_i) relative to the anchor wire near zero, and the raw modulus is M_i=E cos(b theta_i), theta_i=t_i-mean(t_i). Let T_i be the charged forward shift transported by this **polar coarse bond**, so g_i=1-T_i, including the constant phase shift. Let R_y(b) be the row of charged left variations of the access path, and U_{y,i}(b) those of the straight middle segment transported back by the access path. The notation E includes the path average.

The exact row is

    C_i(b) = E[ s_i U_{y,i} + s_i R_y - T_i conjugate(s_i) R_y ],
    s_i = exp(-i b theta_i)/M_i.                                         (2)

Indeed for a single product of phase phi the charged variation of its left velocity w multiplies the (1,2) entry by exp(-i phi). postmultiplication by the inverse polar bond restores exp(i phi_polar). The derivative of the scalar normalization has no charged part. In the return contribution, adjoint transport by the full product supplies exp(2i b theta_i) times that by the polar bond. This gives the conjugate factor. In an operator expression T_i includes translation of the whole following row. In symbols products are magnetic. Formula (2) holds before truncation.

Subtract g E R_y using (1). Besides the averaged middle wire one gets a first-order contribution

    -i b (1+T_i(0)) Y_i ,                 Y_i=E[theta_i(y) R_y(0)].          (3)

It has rows only in directions 0,1 and generally has a transverse component. At zero flux the row after subtraction is J. A flat-symbol estimate for J, or the longitudinal blowup of R, cannot see (3).

# 3. The transverse logarithm for the one-step polar map

For the common full-offset polar map of the introduction with uniformly random monotone access paths conditional on the offset, the estimate is

    Delta_n^charged = -11/(3 pi²) log n + Theta(log n)                         (1)

where the second term has a strictly positive lower logarithmic coefficient. Thus longitudinal cancellation alone does not restore the canonical slope for this nonlinear map. This does not concern an abstract magnetic average J without a polar access path, nor any particular gauge-fixing prescription in the literature.

## Extraction of the exceptional term

Apply (1) of Section 2 first to subtract g E R_y(b) exactly. Use K=k+2 pi h, centered h, r=|k|, and the symbols A_n,L_n of Section 1. In alias formulas a row is its magnetic Fourier sum divided by n. Indeed n^(-4) from sampling cancels n² from inverse scaling and n² from undoing these two row normalizations. For a row f supported on fine links at displacements x from the anchor the flat multiplier is

    fhat(K) = n^(-1) sum_x f(x) exp(i K dot x/n),

with an input direction index understood. At magnetic orders use the coefficients after factoring the straight displacement translation. The composition rule in Section 1 applies at each alias. All displacements are O(n). Derivatives in K multiply by bounded x_j/n. Define

    Jhat_i(K) = sigma_n(K_i) product_j sigma_n(K_j),
    sigma_n(s) = n^(-1) sum_{l=0}^{n-1} exp(i s l/n),
    P0_ii(k) = sum_h |Jhat_i(K)|²/L_n(K),      P0_ij=0 for i!=j,
    g0_i=1-exp(i k_i),       W0=P0^(-1)-P0^(-1) g0 (g0† P0^(-1) g0)^(-1) g0† P0^(-1),
    B_ij(k) = (1+exp(i k_i))(1+exp(-i k_j))
              sum_{h!=0} Yhat_i(K) Yhat_j(K)† / L_n(K),              (2)

where Y_i is exactly (3) of Section 2, including the centering by the offset mean. Then

    Delta_n^charged = -11/(3 pi²) log n + 2 integral tr(W0 B) dk/(2 pi)^4 + O(1).  (3)

Here are details verifying uniformity of the O(1).

* Call a row smooth for this estimate if supported within C n and bounded pointwise by C n^(-3), allowing boundedly many input directions. Its normalized alias l² norm is O(1) by Parseval (bounded overlap of translates of the support). This includes the middle wire at every required flux and K derivative. At each link there are <=n possible offsets along its axis and weight n^(-4) each. Flux derivatives of the phases cost bounded factors by the O(n) path length and O(n²) area.

* Before magnetic transport the absolute mean access flow at x has magnitude <=C(1+|x|)^(-3). For layer s=|x|_1, drop the cube restriction at each length N<=4(n-1). Under a uniform composition of N and uniform random ordering the first s counts are a uniform composition of s (e.g. Draw step probabilities uniformly on the simplex and sample independently given them). Thus the visit bound is n^(-4) times the sum of binom(N+3,3)/binom(s+3,3) over N>=s. The same envelope holds for the signed or phase-differentiated flow, with bounded constants. For such a row f the normalized alias bound on |h|<=H is

      sum |fhat|² <= C H²,     1<=H<=C n.

  Split x at n/H. The inner part has l¹ norm O(n/H), the outer squared l² norm O(H²/n²). Use the pointwise Fourier bound for the first and Parseval for the second. Translates by a coarse step and momentum derivatives preserve the estimate. In particular the sums of |fhat|² weighted by |h|^(-4) or |h|^(-2) off zero are O(1) or O(log(2n)), respectively.

* In the alias product P the order-zero row after subtraction is J, smooth. Every positive-order row is a sum of smooth and access terms. The fixed-n magnetic translation rule gives no hidden large coefficients: the access row and its translates have bounded areas in coarse units. Noncentral inverse jets are O(|h|^(-2)) or better by Section 1. Any product with a smooth outside row has bounded noncentral sum by Cauchy–Schwarz with the |h|^(-4) estimate. Two access terms can first meet at order b², with NO differentiated product, no spin term, and ordinary scalar inverse. Their product there is precisely B. Thus after subtracting b² B, all noncentral jets are O(1), uniformly in n.

* The central multiplier is I+O(r) in the scaled jet norm of Section 1. Indeed the positive flux coefficients and required derivatives are bounded there even for access rows by the l¹ estimate. Also g=g0+O(r²) in the scaled norm from the constant coarse phase shift. Write Ptilde=P-b² B. Then r² Ptilde differs from r² A_1^(-1) by O(r) in that norm, and g/r from g0/r by O(r). Both r²P0 and its inverse are bounded uniformly by the central sine ratios, the upper bounds above and L_n(k) comparable to r². The normalized D has the same positivity after division by r^4. Consequently the correction density from Ptilde and its D differs from -F_1 by O(r^(-3)), using the exact comparison P_*=A_1^(-1), D_*=L_1*L_1. This is integrable with uniform bound. Adding b² B back changes the quadratic density exactly by 2 tr(W0 B), since it enters only by ordinary first variation of the leading logarithms. The bulk difference integrates to -11/(3 pi²) log n as in Section 1. This proves (3).

## Strict lower logarithm

B is positive and supported on output rows 0,1. The upper bound O(log(2n)) follows above. Take k with |k_2| in [pi/2,pi]. There W0 is uniformly positive on vectors supported on these two rows, since v† W0 v=min_t (v-g0 t)† P0^(-1)(v-g0 t) and |g0_2|>=sqrt(2). Also take |k_0|<=pi/2. It suffices to prove the bound for Y_0 alone.

Put X_s equal to the vector of counts after s steps of a monotone path to y. For a nonnegative smooth test phi supported strictly inside the positive orthant, in 1<|x|_1<3/2 and x_1>max_{j!=1} x_j, nonzero on an open set, put the SAME test a^(-1) phi(x/a) in all four edge directions. Pair this with Y_0. As a->infinity, a/n->0 the result tends to

    integral_{[0,1]^4} (1/2-v_1) integral_1^{3/2} phi(t v/|v|_1) dt dv < 0 .

Indeed conditional on y the mean X_s/s is y/|y|_1, with mean-square error <=C/s by sampling without replacement. The excluded |y|_1<2a endpoints have vanishing fraction. Use ordinary Riemann convergence and boundedness. The strict sign follows by integrating first on rays with coordinate 1 largest: the radial coordinate v_1 has density 4 v_1³ and mean 4/5. Thus the absolute pairing is bounded below, of fixed sign, uniformly for a>=A and a<=epsilon n for some fixed A,epsilon>0 (otherwise take a diagonal sequence).

Use dyadic a in this interval. The tests have disjoint separated supports strictly inside the cell, gradient energies bounded by a constant per scale, also for k-twisted boundary conditions. Their sum pairs at least c log n in magnitude and has scalar-Laplacian energy <=C log n. By inverse-energy duality this proves that the full sum over aliases of |Yhat_0|²/L_n is >=c' log n, uniformly for the k above. This equality of normalizations follows directly from unitary finite Fourier transformation of the twisted cell. The central alias is O(1) on this momentum set. Hence (3) proves (1). The nonzero contribution originates from the **angular information about the endpoint retained at every radius** by monotone ordered paths, not from the common point divergence by itself.

## A repair at the same flat physical quotient

For each y first go by a random monotone path to a uniform auxiliary offset z independent of y. Then go from z to y by coordinate order, allowing either sign. Use the translated reverse of the entire access path in the return. The first segment makes zero contribution to the residual access terms of (2) in Section 2 at **all** flux orders, since E_y s_i=E_y conjugate(s_i)=1. The second segment is smooth in the precise norm above: a specified edge fixes the three other coordinates, each an independent uniform y or z component. This proves

    Delta_n^charged = -11/(3 pi²) log n + O(1)

for that genuine nonlinear point-anchored construction, with the same J quotient. In particular a lower bound using only the dipole of an endpoint row cannot distinguish these two behaviors. Neither estimate controls the nonperturbative RG at the finite beta in the mass-gap problem.

# 4. Fixed-factor iteration

Instead of one long access path, iterate a **fixed** full-offset polar block of factor l>=2. This includes all choices of anchor and any common bounded access law at the fixed factor l. Use the same in-cell anchor c and access-path law at every step, common to all four directions, with bounded path lengths at this fixed factor, uniform endpoints and identical translated reverses. Set n=l^m. Consider the hard pushforward of Wilson Haar density by the **composite** nonlinear map, with all coarea and gauge factors as in Section 2. For its actual one-loop zero-momentum coefficient (weak coupling at fixed n first),

    Delta_n = -11/(3 pi²) log n + C_block + O_l(n^(-2/3)).                       (1)

This includes neutral as well as charged directions. Constants may depend on the fixed map. This is a controlled asymptotic for one specific term only. It does not bound the full generated action at finite coupling, or a nonperturbative gap. In particular no independent multiplication of one-step stiffness coefficients is used.

## Removing the gradient after each step

At the constant commuting background with fine flux b/n² let d_j be the gauge gradient at step j, 0<=j<=m. Step j has output flux b_j=b(l^j/n)². In the symmetric gauge at level j the link phase in direction i at x is b_j (x+s_j) wedge e_i /2, with wedge in the 01 plane. For the first two coordinates

    s_0=0,    s_j=(s_{j-1}+(l-1)1-c)/l .

Indeed by reflection the polar phase is the straight anchor phase plus the mean ribbon area, as in Section 2. The s_j have a limit with error O_l(l^(-j)). Write C_j for the actual derivative and R_j for the common mean access row. Then

    C_j d_{j-1}=d_j E_j†,    U_j=C_j-d_j R_j,    U_j d_{j-1}=d_j(E_j†-R_j d_{j-1}).

Consequently C_m ... C_1 and U_m ... U_1 differ by **one final gradient**, by induction without commuting any magnetic factors. At zero flux U_j=J_l. The flat products of J are exactly J_n by concatenation and digit decomposition. Hence the full derivative has rank by the transverse quotient and the point Ward identity. The same argument as in Section 2 gives positivity along the interpolation, with point and cell-mean rows on gradients. Apply the Schur formula to the actual derivative, then replace its constraint row by U_m ... U_1 using the exact LD cancellation of Section 2. This holds for both colors. There is no assumption of an averaged SU(2) gauge homomorphism.

## A common magnetic frame for the anchors

Use physical positions in original lattice units throughout. A level-j vertex z is at

    l^j z + a_j,      a_j = c (l^j - 1)/(l-1).

Thus the physical displacement to an input site l z + y on the previous level is l^(j-1)(y-c). In the common symmetric frame the straight charged translation from physical x by r has phase exp(i b x wedge r/n²). For a level-j link, removing this translation from its charged transport leaves exactly exp(i b_j sigma_j wedge e_i) with

    sigma_j = s_j - a_j/l^j .

This follows by substituting x=l^j z+a_j and r=l^j e_i. Both s_j and a_j/l^j converge geometrically. In particular sigma_j is bounded and sigma_{j+1}-sigma_j=O_l(l^(-j)). For a whole derivative row, parallel transport from the anchor to each differentiated link start has this same straight phase times an area term and the bounded residual shifts. For an inverse link include the inverse link in the transporting prefix. In left velocities the remaining polar weights use path phases relative to the mean, in which the common base-point phase cancels. The subtraction d_j R_j obeys the same rule by composing its two displacements. Hence each residual coefficient is independent of the output position, and depends smoothly on the local flux and the two residual shifts. At zero flux the common-frame displacements translate the flat Fourier row by the phase of -a_m/n. This leaves the flat covariance and central sine moduli unchanged. In positive magnetic orders it is essential to compose in this same frame before taking the limit.

## Uniform real-space control of the reduced composite

Represent U_j at a level-j output anchor by finitely many coefficients at level-(j-1) displacements after extracting the symmetric magnetic translation for each displacement. At zero flux these coefficients are the nonnegative, diagonal-in-direction J_l, of row mass l. The coefficient of b^a for a=1,2 is bounded individually by C_l (l^j/n)^(2a), since the local stencil is fixed, smooth, the residual shifts bounded, and the local flux is b_j. The coefficients after division by these factors depend smoothly on sigma_{j-1} and sigma_j. The supports are fixed. For the neutral derivative there are no translation phases. The same bounds hold. In the charged product, composing displacements x_j (now in final coarse units, of size <=C_l l^j/n) incurs the magnetic phase with exponent i b times the signed sum of ordered wedges of pairs. This follows by composition of the straight displacement translations and is bounded in absolute area by C_l. Thus flux derivatives of the phase are harmless.

The full reduced rows at orders 0,1,2 have support within C_l n and **pointwise coefficients <=C_l n^(-3)**. Here is a multiplicity check. A stretch of flat steps gives a nonnegative J_N at its combined factor N, supported within 2N per axis and bounded by N^(-3). In an expansion with p<=2 nonflat insertions, replace the insertion kernels by bounded fixed nonnegative majorants times their displayed flux factors and ignore all phases after bounding their derivatives. For two successive stretches of factors A (outer) and B (inner), a prescribed final fine link permits only boundedly many intermediate origins on the B grid by the inner support. Thus the pointwise bound on their product is O(A^(-3) B^(-3)), also across a fixed insertion by increasing the constant depending on l. Iterating across at most two insertions is uniform. Finally sum the insertion factors using sum_j (l^j/n)²=O_l(1).

This puts all rows, including positive magnetic orders, in the smooth estimate of Section 3. In particular the charged remainder after the canonical bulk term is O(1), and the endpoint logarithm of the one-step monotone construction is absent.

## Existence of the finite part and a rate

For K in R^4 take the Fourier rows divided by n as in Section 3, including the derivatives in the two momenta up to the required orders. The rows at n and l times n differ by

    C_l (1+|K|)/n                                                        (2)

as an upper bound at each jet entry. To see this, divide each step by l, keeping its coefficients as a complex measure on the displacement in final coarse units, with finite input and output directions. Couple the steps counted from the OUTERMOST one, so step j at n corresponds to j+1 at l times n. Their displacement supports coincide. The zero-order measures are identical and have absolute row mass 1. The absolute row masses of positive coefficients are O_l((l^j/n)²), and their differences are O_l((l^j/n)² l^(-(j-1))) from the two residual shifts. The sum of differences is O_l(1/n). Expand products through order two as above or telescope in the truncated coefficient norm. The extra innermost step has leading total identity in direction indices and displacement O_l(1/n). Its positive rows cost O_l(n^(-2)). The extra wedge areas cost O_l(1/n) and the Fourier phases change by O_l(|K|/n), including the bounded displacement-polynomial factors from derivatives. This proves (2). At zero flux the difference in undifferentiated rows improves to C_l |K|/n since the phase is the only change.

Consequently the rows have limiting jets at every K, with the same error (2) by the geometric series. Their l² sums over aliases are bounded uniformly by the pointwise n^(-3) estimate and Parseval, and for limits by Fatou. Write P for the reduced constraint covariance. Off the central alias all inverse jets are O(|h|^(-2)) as in Section 1. Replacing A_n^(-1) by the continuum inverse (the inverse magnetic jet of |K|² I + b S of Section 1) has error <=C/(n |h|) there. In fact in variables scaled by |K| the normalized symbols differ by O(|K|/n) by Taylor and have uniformly invertible leading parts, then divide by |K|² and restore the derivative scales. For noncentral h these last scales cost only a bounded factor. The tails |h|>H contribute <=C H^(-2) by l². On 0<|h|<=H each row-replacement error is bounded after summation by

    (C/n) [sum_{0<|h|<=H} (1+|h|)²/|h|^4]^(1/2) <= C H/n

by Cauchy–Schwarz against the other l² row. The noncentral inverse-replacement error sums to at most (C/n) sum_{0<|h|<=H} |row_1(h)| |row_2(h)| / |h| <= C/n by the same l² bounds, also for the differentiated rows. Use H of order n^(1/3), giving total noncentral jet error O(n^(-2/3)).

At the central alias multiply P by r², r=|k|, and use the scaled jet norm of Section 1. The improved zero-order estimate in (2) and the derivative weights give error O(r/n) there, as does the normalized inverse by Taylor. Including the other aliases therefore costs O(r n^(-2/3)) for r² P. In g/r the shift sigma_m similarly costs O(r/n). Leading scaled positive bounds are uniform by J_n and the central sine ratios. Thus the charged correction density after adding F_1, already bounded by C r^(-3) by Section 3, converges with error <=C n^(-2/3) r^(-3) using the same normalized Lipschitz estimates. Integration and the exact bulk annulus of Section 1 give the charged part of (1).

## Neutral part

On neutral velocities the derivative is an ordinary real phase derivative. In (2) of Section 2 the two weights become the same cos(b_j theta_i)/M_i, with no adjoint phase, so everything is even in b. The neutral fine gauge-fixed Hessian in the n² normalization is

    L_n I + (cos(b/n²)-1) w w† ,

where w is the adjoint 01 curl row scaled by n and |w|² is the part of L_n in axes 0,1. Its log coefficient integrated over all n^4 aliases is -1/4 by symmetry (mean fraction 1/2). There is no extra factor two for this real color. The ghost is flux independent. The inverse correction at order b² is bounded by C n^(-4)/L_n and the scalar leading inverse is 1/L_n. Thus the same proof of (2) and alias convergence applies with ordinary products. For r²P the order-b² coefficient, here in unscaled flux units, is bounded uniformly with error O(n^(-2/3)), directly by the central row and noncentral estimates. There are no orbital brackets. Ordinary trace variation against W0, of size O(r²), gives a bounded neutral correction density converging with error O(n^(-2/3)). This proves (1), with C_block specified by the limiting reduced correction integrals and -1/4.

One implication is that for this particular normalized determinant the increments at successive fixed-factor steps approach -11 log(l)/(3 pi²) with **summable** errors. No such conclusion about the exact finite-beta increments follows without new estimates on the remaining terms and the Gibbs measure.

# 5. Exact coefficient for the one-step monotone law

The full logarithmic coefficient can be written using a continuum kernel. The conventions are those of Section 3, including the lower-corner anchor and uniformly random ordering conditional on the uniform endpoint in the four-dimensional cube.

For x in the nonnegative orthant put s=|x|_1, u=x/s, m=max u_i and, for a coordinate a, define the vector field

    V_a(x) = s^(-3) u [u_a/(5 m^5) - 1/(8 m^4)] .

Set V_a=0 outside that orthant. Its value at zero in lattice sums is zero. The annular integral below is locally absolutely convergent. Near one zero argument the other is separated from it and |x|^(-3) is locally integrable in four dimensions. Elsewhere the diagonal singularity |x-y|^(-2) is locally integrable. Define

    H_ac = (4 pi² log 2)^(-1) integral_{1<=max(|x|_1,|y|_1)<2}
                    (V_a(x) dot V_c(y)) / |x-y|² dx dy .

In W0 of Section 3 replace sigma_n by the integral of exp(i t s) over 0<=t<=1, L_n(K) by |K|², and take all integer aliases, obtaining W_infty. Then for the total coefficient

    Delta_n = [-11/(3 pi²) + gamma] log n + O(1),
    gamma = 4 H_11 integral_Q |1+exp(i k_0)|² (W_infty)_{00}(k) dk/(2 pi)^4 > 0 .   (1)

In particular two maps agreeing exactly on the flat physical quotient, the one-step monotone and iterated fixed-factor maps, have different logarithmic slopes. At fixed n these are derivatives at zero flux. This is not an interchange of a large-block and a finite-coupling limit.

## Endpoint-conditioned flow

Let f_a(x) be the vector of outgoing edge probabilities weighted by y_a/n-(n-1)/(2n). Thus Y_0=-f_1, Y_1=f_0 in Section 3. For 1<=s<=n/8 the following bound holds uniformly

    |f_a(x)-V_a(x)| <= C s^(-3) (s^(-1/2)+s/n).                           (2)

Here is a direct proof. First group endpoints by length N>s and remove the cube restriction by inserting its indicator. Under the uniform composition law on length N followed by random ordering, condition on the counts x at step s. This event has probability 1/binom(s+3,3). The remaining counts z have the multinomial mixture of N-s trials with Dirichlet parameters x_j+1, by the uniform-simplex representation. The conditional next-edge vector given z is z/(N-s). At fixed N the term in f is thus the expectation of

    [z/(N-s)] [y_a/n-(n-1)/(2n)] 1_{max y_i < n},    y=x+z,

multiplied by n^(-4) binom(N+3,3)/binom(s+3,3). Uniformly the mean squared deviations of z/(N-s) and y/N from u are <=C(1/s+1/(N-s)) and <=C/s respectively (the second uses the factor (N-s)/N). These follow either by two simplex moments or by conditioning on the step probabilities. The binomial ratio is (N/s)^3(1+O(1/s)). In the bounded factors replace the edge vector by u and y/n by (N/n)u. After averaging N up to 4n the error after multiplication by s³ is O(s^(-1/2)). For the discontinuous factor, the probability of changing its value at t=N/n is bounded by min(1,C/(s |1-t m|²)) by the same variance bound, interpreting the bound at equality as 1. Its grid average is <=C(s^(-1/2)+1/n) by splitting at distance s^(-1/2) and using m>=1/4. The omitted short lengths and the Riemann sum error cost <=C(s/n+1/n). The remaining vector is u times the integral of t³(t u_a-1/2) from 0 to 1/m, proving (2).

## Uniform logarithmic energy

Write G for the usual scalar lattice Green function on the infinite four-dimensional unit lattice. For every coarse k, including zero,

    sum_{h !=0} fhat_a(K) fhat_c(K)† / L_n(K) = H_ac log n + O(1).           (3)

Changing the bounded value f_a(0) to zero costs O(1), since a point mass paired through the kernel with a row bounded by C(1+|x|)^(-3) is bounded by the summable tail C(1+|x|)^(-5) and the O(n^(-2)) grid error times the l¹ mass, as shown below. First discard |x|_1>n/8 in either row at cost O(1). The removed row is pointwise C n^(-3), so use the smooth-row cross estimate of Section 3. On the remaining support the discrete kernel of the displayed alias sum differs from G(x-y) by O(n^(-2)) uniformly. The normalizations are exactly n^(-4) times the sum of exp(i K dot (x-y)/n)/L_1(K/n) off the central alias. For completeness, localize the smooth-away-from-zero reciprocal to dyadic annuli |p| comparable to R down to R of order 1/n. The Fourier coefficients of each piece are <=C_M R²(1+R|z|)^(-M) by rescaling and integration by parts. The twisted grid sum differs from its corresponding integral at z=x-y by the translates z+n j, j!=0, with phases of modulus one. Since |z|_infty<=n/8 their contribution is <=C_M R²(nR)^(-M), summable to O(n^(-2)) for M>4. Use the same argument for the smooth outer part. The central omission on annuli occurs only for R=O(1/n) and costs O(n^(-2)). On the inner cutoff all remaining grid momenta have |p|>=pi/n and their number is bounded, so both grid and integral have the same bound. Since both rows have l¹ norm O(n), the kernel replacement costs O(1).

One has G(z)=1/(4 pi² |z|²)+O(|z|^(-4)) away from zero and |G(z)|<=C/(1+|z|)². For instance subtract exp(-|p|²)/|p|² on R^4 with the corresponding smooth tail correction. Its inverse transform is (1-exp(-|z|²/4))/(4 pi² |z|²) by Gaussian integration. The remaining singularity is order zero with derivatives of order j bounded by C_j |p|^(-j), so the same dyadic argument gives the stated error. Write w_j(x)=(1+|x|)^(-j). The bounds w_3*w_2<=C w_1 and w_3*w_3<=C w_2 follow by splitting at half the separation around each endpoint, then into exterior dyadic shells. Thus (2) permits replacing both rows by V at cost <=C sum_{s=1}^n (s^(-1/2)+s/n)/s + C=O(1).

Now compare the resulting lattice form to the continuum double integral with kernel 1/(4 pi² |x-y|²). Use unit cells based at nonnegative lattice points, and cut out max(|x|_1,|y|_1)<1 in the integral. On each nonzero cell the field error is <=C w_4, using the Lipschitz maximum, so pairing against w_1 costs O(1). The cell-averaged kernel error is <=C w_3(x-y), by the gradient away from the diagonal and local integrability on neighboring cells. Pair against w_3*w_3<=C w_2 to get another O(1). Terms involving the origin cell cost O(1) with the lower cutoff by local integrability off the simultaneous origin and the same decay at infinity. Moving the outer cutoff from the union of cells to max radius n/8 costs O(1) as well. Simultaneous dyadic dilation of x,y leaves the continuum integral invariant on each annulus by homogeneity. The partial end annulus is bounded. This proves (3), including the indicated normalization. In particular H_11>0 by the strict lower logarithm in Section 3.

## Trace and neutral terms

The estimate of Section 4 for flat rows gives W0-W_infty=O(r² n^(-2/3)) uniformly. For arbitrary n the needed row error is simply the Riemann sum bound C|K|/n for the product of the five scalar averages, and the same l² splitting applies. Insert (3) into (3) of Section 3. Off-diagonal logarithmic terms integrate to zero by oddness in a single coordinate since the limiting diagonal covariance is separately even and conjugate(g_i)(1+exp(i k_i))=2i sin k_i. Both diagonal terms coincide. This proves the charged part of (1). The neutral row after subtracting the common gradient is even in b. At second order its access row may have the s^(-3) singularity but pairs only with the smooth zero-order J row, bounded by Section 3. The central inverse and neutral bulk are as in Section 4, so the neutral contribution is O(1). This concludes the proof.

# 6. Centered dyadic blocks with finite noise

Here is a variant for which the geometric input and the Gaussian area factors can be checked explicitly. At each step take factor two with anchor zero and independent endpoint components of probabilities (1/4,1/2,1/4) on (-1,0,1). Access by uniformly ordered shortest signed steps. After the central two steps in the link direction return by translated inversion of the access path, or by translated inversion of an independently sampled order conditional on the same endpoint. Fix one of these rules throughout. Let Psi be the unnormalized mean quaternion and set M=|Psi|. Use independent output links conditionally on the inputs, with density

    exp(g beta Re Tr(V* Psi)/2) / [ 2 I_1(g beta M)/(g beta M) ]

relative to Haar probability. Take g>0 fixed. For the determinant specified below the centered iteration, including the finite Gaussian noise of every step, satisfies

    Delta_n = -11/(3 pi²) log n + C_g + O_g(n^(-2/3)),     n=2^m.              (1)

This also holds for the deterministic polar maps by omitting all noise columns. It asserts no monotonicity of the constant in g and no estimate on the sign of a single step.

## Linearization and area factors

On the commuting background the mean has the straight phase: simultaneous inversion of the access offsets in the transverse plane, or reflection of the transverse coordinate for an in-plane link, pairs the relative areas with their negatives. More explicitly, for in-plane direction i, reverse the sign of the coordinate transverse to i in the flux plane, and for directions outside the plane reverse either flux coordinate. The area relative to the straight central double link reverses, with the law preserved. Thus every step has zero shift in the common frame. The magnitudes stay positive near zero and are smooth functions of the step output flux b_j=b(2^j/n)². Let C_j differentiate the normalized mean. Covariance still gives C_j d_{j-1}=d_j E_j†. The flat access mean equals the translated return mean for either rule. After subtracting d_j R_j the flat row is two consecutive steps averaged against the centered endpoint distribution.

Write Y_j for the output left velocity, X=Y_0. The independent Gaussian variables are

    eta_j = Y_j-C_j Y_{j-1},       K_j=g diag(M_j) tensor I_3.

Indeed in unit quaternion coordinates 1-Re Tr(exp(v))/2=|v|²/2+O(|v|^4), and the large-z expansion log(2 I_1(z)/z)=z-(3/2)log z+constant+O(1/z) yields the exponent beta <eta_j,K_j eta_j>/2 and the density factor sqrt(det K_j) at the background, apart from flux-independent constants. The residual logarithmic terms vary only at order one in beta so their derivatives do not enter the leading Hessian. The triangular change to eta_j at fixed X has determinant one, including the last output before imposing its constraint.

For precision, use Section 1's constrained determinant on the extended input (X,eta_1,...,eta_m), with

    H_ext=diag(H,K_1,...,K_m),   d_ext=(d,0,...,0)^t,
    C_ext=(C_m ... C_1, C_m ... C_2, ..., C_m, I).

Its real effective action has the additional term -(1/2) sum_j logdet_R K_j. This defines the flux coefficient, with the same infinite-volume jet prescription and order of limits as Section 1. The final-constraint row is surjective. Its Ward identity follows by iteration. In the flat physical kernel the positive noise blocks force every eta_j to vanish in a zero mode, so the deterministic positivity argument applies. Equation (1) of Section 1 therefore holds for these extended matrices. The extra determinant term cancels all direct K_j logarithms from A_ext. In the constraint covariance there remains the additive noise

    N_m = sum_{j=1}^m (U_m ... U_{j+1}) K_j^(-1) (U_m ... U_{j+1})† ,

where the last product is the identity. The deterministic covariance uses U_m ... U_1. Indeed each product of the original derivatives differs from the indicated product by a final gradient, by Section 4. For the horizontal determinant the identity is also immediate by adjoining a coarse gauge column in the Schur calculation. The augmented block matrix has first row (P,g), second row (g†,0). Adding a gradient times any row to the constraint changes P by g B+B† g† for some B, absorbable by triangular row and column operations. One can equivalently interpolate and use the vanishing of the horizontal inverse against g. The noise on the final step has no such change and is positive throughout.

## Uniform bounds

For a stretch of flat steps of combined length L=2^a, the displacement before the long straight segment has the law of a difference of two independent uniform offsets in the L-cell. Indeed the centered digits are differences of independent uniform binary digits. Its probability at any point is at most L^(-4). Thus the flat row has mass L, pointwise bound L^(-3), and support of diameter O(L). Its central Fourier multiplier, after dividing by L, is a product of squared geometric-average moduli times one more geometric average in the output direction. This gives the uniform lower bound (2/pi)^9. All uniform row estimates and the outer-step coupling argument of Section 4 now apply verbatim, since every stencil has bounded support and smooth dependence on its local flux. For independent returns no identity between the two access paths on a nonzero background is required.

For the j-th noise term set L=2^(m-j). Through second magnetic order, with the requisite momentum derivatives in coarse units, the unnormalized real-space rows U_m ... U_{j+1} have coefficients O(L^(-3)), support within O(L), and only O(1) overlapping output translates. Thus the product with the adjoint, including K_j^(-1), has every jet bounded by C_g L^(-2), by summing O(L^4) coefficients of size O_g(L^(-6)). The same estimate holds for the ordered magnetic area phases since all displacements are bounded in output units. Each such summand depends only on m-j in these units. Hence N_m has a limit in the required jet norm with error O_g(n^(-2)), without differentiating an infinite product. Adding this bounded positive leading covariance to P costs O_g(r²) in r² P at the central alias and does not spoil the uniform inverse estimates. It therefore changes the integrable correction and its finite part while preserving the rate in Section 4. The same estimates with ordinary products and even flux coefficients apply to the neutral color. This proves (1).
