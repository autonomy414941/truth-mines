# The one-loop gauge stiffness of straight-link decimation

This paper calculates the anomalous logarithmic term caused by retaining only the straight products of the fine links. In D=4 for unit-quaternion SU(2) Wilson action, divide a coarse transverse wave's second variation by its squared coarse curl amplitude at zero momentum. Let Delta_n denote the infinite-volume contribution of the Gaussian integration (including orbit volume) about the constrained saddle for the product of n consecutive links on each coarse bond. Then as n tends to infinity,

    Delta_n = -65/(12 pi²) log n + C_thin + o(1).

Part II gives the constant and proof of the asymptotics. This is a statement about a coefficient in the weak-coupling expansion, taking volume to infinity and external momentum to zero **at fixed n** before n tends to infinity. It neither changes the continuum beta function of local Yang-Mills theory nor justifies using straight decimation at any fixed beta with n arbitrarily large. The anomalous part comes from the order sqrt(n) crossover wavelength in coarse units already detected at tree level.

## Motivation and scope

Keeping only the product along a straight wire is a simple exact decimation. For factor two this is the blocking step of Fernández, Muñoz Sudupe, Ruiz-Lorenzo and Tarancón [hep-lat/9406011, §II B](https://arxiv.org/pdf/hep-lat/9406011#page=6), here with no preliminary smoothing. It is also the zero staple weight endpoint of both (2.2) and (2.3) in the SU(2) matching study of Tomboulis and Velytsky [hep-lat/0609047](https://arxiv.org/pdf/hep-lat/0609047#page=3). The product constraint at n=2^j is the exact composition of j such hard projections. No projection onto a selected action family is included in our calculation.

Kushnir and Rosenstein [cond-mat/9506060](https://arxiv.org/abs/cond-mat/9506060) develop perturbative decimation with Schur complements and include a two-dimensional spin-model calculation. Here we need the gauge-orbit determinant for a link-product constraint, and study a singular limit of the scale factor. DeGrand, Hasenfratz, Hasenfratz and Niedermayer [hep-lat/9506030, §7](https://arxiv.org/pdf/hep-lat/9506030#page=17) discuss universal one-loop running in an argument about a fixed-point action with gauge-covariant blocking. The starting point and the localization issue here differ. We start with the unmodified Wilson plaquette action and allow the effective range in coarse units to diverge. The small-field RG with localization and coupling renormalization is studied by Bałaban in *Comm. Math. Phys.* **109** (1987), 249–301. The question addressed here is quantitative. How large a difference in apparent zero-momentum running can be caused by omitting the averaging, even at the exact Gaussian determinant level? At the central alias the constraint covariance diverges as the inverse squared coarse momentum. The high aliases yield a second term of order n, from retaining the fine ultraviolet fluctuations along the wire. The derivation below exhibits the effect of this second term and the gauge quotient on the logarithmic coefficient.

We normalize the Wilson action as beta times the sum of 1 minus the real part of the unit plaquette quaternion. The infinite-volume coefficient is defined using periodic tori with volume going to infinity along multiples of the wavelength, then letting the external momentum go to zero. Only the saddle connected to the identity and its quadratic fluctuations are involved.

# Part I. Exact four-component formula

## 1. Definition and passage to a constant field

The external mixed derivative is evaluated at identity. We index a fine edge by its initial vertex x in fine units and positive direction i. For a fixed unit imaginary quaternion J use the background link exp(J theta_(x,i)), where

    theta_(x,i) = delta_(i,1) [s exp(i q x_0/n) + t exp(-i q x_0/n)] / n.

Here s,t label the complexification of two real tangent variations, with i in the exponent denoting the imaginary unit. The prescribed coarse links are the products on these wires. Their mixed curl pairing in fine color norm per coarse cell is 2-2cos q. We take the coefficient of q² of the s,t derivative of the one-loop effective action per coarse cell (equivalently divide by 2-2cos q and take the limit). The integer block size n is at least 2. The products start at every vertex of nZ⁴, once per positive direction, and all links use normalized Haar measure. Apply the two derivatives to the trace density of

    (1/2) log_R B - log_R G_f ,
    B = H_F + d_f d_f*   on K=ker C,      G_f=d_f* d_f.

Here H_F is the intrinsic Hessian of the deficit restricted to the product-link fiber, C the derivative of the coarse links in left velocities, d_f the gauge gradients at fine-only sites, and K carries the induced orthonormal metric. The fiber volume enters up to a constant by coarea (C C*=n I). At a constrained critical point this is the physical horizontal Hessian with the orbit-volume factor since H_F d_f=0. In the displayed extension away from critical points the Hessian includes the second fundamental form paired with the gradient. One may transport by prefixes and use a constant orthonormal zero-sum basis. The fiber is a product of free links and independent product constraints, so all entries are local. At fixed n the flat real-momentum operators have strictly positive minima by compactness. Indeed a flat curl-zero one-form is a gradient except for constants at zero momentum. The constraints eliminate the harmonic part, and the primitive has zero coarse values up to a constant, leaving only the fine gauges. G_f has no kernel.

Here are details of the critical branch and the order of limits. Near the all-identity configuration, define the extension at U using the fiber through U, whether or not U is a stationary point. The ambient product metric is invariant under arbitrary site gauges, including transformations nontrivial at coarse vertices. The coarse product map intertwines them with the restricted gauge transformation, hence sends tangent fibers into the corresponding tangent fibers. The natural maps between fibers are isometries preserving the restricted action. Its metric Hessian, including the second fundamental form term, is therefore intertwined. The fine-only generators form an invariant Lie subalgebra under every such conjugation and their field-space inclusion is equivariant. Consequently the two trace-logs are invariant under the full site group. The coarse gauge transformations are not being divided out in the Gaussian integral.

At a constrained critical point the fine-only action is free since fixing its values on the coarse vertices fixes the gauge on a spanning tree by parallel transport. Divide out this orbit locally using the slice orthogonal to its flat tangent. In the product-constraint coordinates the restricted derivative of the stationary equations on the slice at identity is H_F restricted to this horizontal space. It has a bounded inverse for each fixed n, uniformly in volume by the positive symbol minimum proved above. The finite-dimensional implicit function theorem at each periodic size supplies the critical branch up to fine-only gauge, with no volume-uniform size of its nonlinear neighborhood required. For each of the two first variations the prescribed representative has flat Maxwell residual (2-2cos(q/n)) times that representative. Solving the linear constrained stationarity equation thus adds a horizontal correction in K of norm O_n(q²) per normalized wave. More explicitly, in the K frame the correction is minus the horizontal inverse applied to the projection of the residual, which is orthogonal to fine gauge gradients as the full flat curl annihilates gradients. A possible additional fine-only gradient has no effect. This argument concerns only first variations of the critical branch.

The derivative of the extended trace-log at identity vanishes on every edge by invariance under common conjugation. Thus only first variations of the critical branch enter the mixed derivative. Its Hessian annihilates every infinitesimal gauge gradient, by differentiating full gauge invariance and using that zero first derivative. In the thermodynamic limit at fixed n the Hessian on wave amplitudes is a continuous matrix symbol in cell coordinates, including at zero (the contraction expansion below proves even twice differentiability). For a rational periodic wave take the limit along multiples of its wavelength first. The identity on gradient modes holds on the dense set of periodic momenta, hence everywhere. In particular approach zero along the 1-axis and divide a plane-wave gauge gradient by its nonzero edge-difference factor. The resulting vector tends to the spatially constant direction-1 link field. The Hessian at zero therefore annihilates this vector. Approaching along the 0-axis now gives o(1) for the Hessian applied to either original wave. Its pairing with the O_n(q²) correction is o_n(q²), and the correction-correction term is O_n(q^4). This proves the replacement by the prescribed waves, with no use of a periodic gauge for a constant connection.

For the calculation replace the waves by constant commuting fine 01 flux b/n², using phases b (x_0 delta_{i1}-x_1 delta_{i0})/(2n²) on positive edges. Then Delta_n is twice the b² coefficient of the trace density. A precise justification can be given on polynomials of the local matrices. Their local diagonal traces are gauge invariant Laurent polynomials in the commuting link phases (use real and imaginary parts on the charged plane). This follows from the product constraint and its explicit zero-sum transport, or by differentiating the local constraint parametrization solving for the last link, whose frame Gram matrix is constant. The intrinsic correction is evaluated by differentiating twice along the fiber and uses only this constant inverse metric and finite parallel transports. For the local traces one can sum over each cell frame separately. A coarse gauge acts on all the transported velocities of each wire by the same orthogonal transformation at its initial site, with the free links and fine site generators likewise transformed at their initial sites. The frame changes are therefore block diagonal within cells. These local traces are gauge invariant even for nonconstant gauges on the coarse sites. On the infinite lattice each character of nonzero coefficient has finite support and integer edge coefficients m_e with zero divergence at every vertex. Thus sum m_{x,1}=0 and sum x_1 m_{x,0}= -sum x_0 m_{x,1} by testing the divergence against x_1 and x_0 x_1. Its mixed wave derivative at q² is -(sum x_0 m_{x,1}/n²)², exactly its second constant-field derivative.

To pass to logarithms expand about a large positive scalar so the residual matrix at b=0 is a strict contraction uniformly in momentum. Two wave derivatives and up to two momentum derivatives insert only boundedly many differentiated factors and otherwise leave contracting powers, also when the momentum on some stretches is shifted. For the constant-field calculus below the expansion through b² likewise differentiates a bounded number of factors (at most four momentum derivatives). Polynomial factors in the series index times geometric decay give summability at fixed n. At a fixed polynomial degree the thermodynamic limit is the finite-stencil trace on the infinite lattice, obtained once there is no wrap-around at this degree. The bounds are uniform in the periodic size since all undifferentiated stretches are bounded by the same real-momentum contraction constant. For wave insertions with fixed external momentum the remaining internal sums also converge by continuous Riemann integration. Dominated convergence and the two differentiated series prove the asserted symbol regularity and the constant-field correspondence, without a periodic nonzero-flux infinitesimal variation. At the constant field the full Wilson gradient is identically zero because the opposite staples cancel in every plane. Therefore H_F is the compression of the ambient H there, and H d=0 for the full gauge gradient d.

The neutral color has no gauge-field phases in d. Its contribution is -(1-n^(-4))/4 by the following projection trace. The neutral response to the constant flux comes only from the factor cos(b/n²) on 01 curls. The constrained curl times its gauge-fixed inverse Hessian times its adjoint is the orthogonal projection on the constrained curl image. Its trace per cell is 3(n^4-1), by subtracting the n^4-1 gauge gradients from the 4(n^4-1) constrained edge variables at each momentum. By axis symmetry one sixth of this integrated trace contributes. Permuting axes preserves the straight coarse constraints. Reversing an edge just applies the induced isometry on its velocity. Including the factor 1/2 in the real trace-log and differentiating twice gives the displayed value. On the charged plane the real factor 1/2 cancels against realification, giving log B - 2 log G_f over complex coordinates.

## 2. Magnetic algebra and a Schur identity

Use jets through b². The charged translation by r fine steps has the phase exp(i b (x_0 r_1-x_1 r_0)/n²). Composing two such translations adds the phase exp(i b (r_0 s_1-r_1 s_0)/n²). On symbols exp(i k dot r/n) this gives the associative product

    f * g = f g - i b (f_0 g_1 - f_1 g_0)
        - (b²/2)(f_00 g_11 - 2 f_01 g_01 + f_11 g_00)    mod b³ ,

with subscripts denoting momentum derivatives. Use dagger for adjoints hereafter. Smooth symbols are sufficient by the finite differential formula. Grouping into n^4-site cells uses the same magnetic translations by multiples of n, with each offset parallel transported directly to the cell anchor. The extra phases depend only on offsets and displacement, by the composition rule. Products and integrated traces agree between the two descriptions. In particular a full fine trace per coarse cell becomes a **sum** over fine momentum aliases, while a convolution sampled at both endpoints on coarse sites has symbol the **average** over aliases. These assertions hold first on translations by inspection of displacements, hence on smooth symbols.

Fix spectator coarse momenta (k_2,k_3) distinct from (0,0) modulo 2 pi. Integration in k_0,k_1 with normalized Haar measure and ordinary matrix trace is tracial (integration by parts). Real base symbols positive definite at b=0 admit inverses and analytic functions through b², e.g. by expanding the resolvent at fixed momentum and integrating on a contour. Write LD for the integrated trace of the star logarithm. The usual positive Schur determinant identities hold with LD in place of log determinant. Indeed along a positive path the derivative is the integrated trace of X^(-1) * X', by cyclicity or the resolvent. A triangular congruence with identity diagonal leaves LD unchanged by scaling the off-diagonal from zero. A congruence by a positive matrix adds twice its LD by the same path argument. These statements use only the leading positivity. Unitary changes of frame preserve LD by cyclicity. The star inverses in this section exist since the chosen spectator momenta remove every full scalar zero mode.

Write E for the embedding of coarse vertex fields in the full vertex space and g for the coarse gradient. Put

    A=H+d d†,   G=d† d,   P=C A^(-1) C†,   R=E† G^(-1) E,   D=g† P^(-1) g.

Products of symbols in identities are star products. The exact charged formula up to b-independent constants is

    LD B - 2 LD G_f = LD A - 2 LD G + LD P + LD D .             (1)

Indeed let T be the isometric frame on K. The orthogonal complement is parametrized by C†/sqrt(n), hence LD(T† A T)=LD A + LD P up to constants. Also LD G_f=LD G + LD R. The rank update B=T† A T - T† d E E† d† T contributes the LD of

    I - E† d† T (T† A T)^(-1) T† d E
      = R g† P^(-1) g R .

Use T(T† A T)^(-1)T†=A^(-1)-A^(-1) C† P^(-1) C A^(-1), A^(-1)d=d G^(-1) by H d=0, and C d=g E† by telescoping. This gives (1). All frames and adjoints are on the actual constrained metric. No assumption of momentum-independent horizontal projection is made.

## 3. Explicit small matrices

Let Q=[-pi,pi]^4, K=k+2 pi h with h running through n representatives per coordinate centered around zero. For the fine aliases use derivatives in K (equivalently k). Set

    L_n(K)=4 n² sum_i sin²(K_i/(2n)),    t=b/n²,    X=exp(i K_0/n),    Y=exp(-i K_1/n).

The full n² G has symbol L_n. Write A_n for the symbol of n² A. Start from L_n I_4. Add the following entries, with no other changes.

    00    n² [2(cos t-1) - (exp(it)-1) conj(Y) - (exp(-it)-1) Y]
    11    n² [2(cos t-1) - (exp(-it)-1) X - (exp(it)-1) conj(X)]
    01    n² [(exp(-it)-1) (X+Y+X Y) + (1-exp(it))]
    10    conjugate of 01.

For clarity, for the four cyclic signed plaquette velocities transported to a common frame, say v_1,...,v_4, and holonomy w_0+w, direct quaternion multiplication gives the second derivative w_0 |sum v_i|² + 2 w dot sum_{i<j} v_i cross v_j. Thus on the charged plane the j,l off-diagonal for j<l is the product of orientation signs times exp(-it) in the transported frame at flux angle t, with its conjugate for the reverse order. Each diagonal is cos(t). The four transports of the 01 plaquette before its orientation signs are I,T_0,exp(2it)T_1,exp(2it)I. Combine the quaternion Hessian entries with (I-T_i)(I-T_j)†. In ordinary exponential notation X Y represents the single translation by e_0-e_1. The two orders of multiplication of these magnetic shifts give opposite phases. As a check A_n d=d L_n for the corresponding d, exactly as required by gauge stationarity.

Let a be diagonal with a_i(K)=n^(-1) sum_{r=0}^{n-1} exp(i r K_i/n), and g_i=1-exp(i k_i). In (1) use

    P_n=sum_h a(K) * A_n(K)^(-1) * a(K)†,     D_n=g† * P_n^(-1) * g .

The n^(-4) from restriction cancels n² from the two unnormalized link sums and n² from the inverse scaling. The leading matrices of A_n,P_n,D_n are diagonal. Write tau(U) for the pointwise b² coefficient of tr log_* U. If U=diag(u_i)+b V+b² W then

    tau(U) = sum_i [ W_ii/u_i + J(u_i) ] - (1/2) sum_{i,j} V_ij V_ji/(u_i u_j),
    J(u) = det(Hess u)/(2u²) - grad(u)^T adj(Hess u) grad(u)/(3u³) ,

using just the 0,1 derivatives. To check, expand the resolvent of U+s with r_i=1/(u_i+s). The first-order inverse is -r V r. In the diagonal second-order coefficient the brackets with V_ii cancel since {V_ii,r_i}+{u_i,-r_i² V_ii}=0. The second-derivative term is -r_i³ det Hess u_i + r_i^4 grad(u_i)^T adj(Hess u_i) grad(u_i). Integrate the negative of the coefficient from s=0 to infinity. This also proves the stated local formula without choosing eigenvectors at degeneracies.

Consequently define

    F_n(K)=2 tau(A_n)-4 tau(L_n),     Z_n(k)=2 tau(P_n)+2 tau(D_n).

The charged answer is the integral over Q of sum_h F_n(k+2 pi h)+Z_n(k) with measure dk/(2 pi)^4. Equation (1) proves this after integration over each 01 plane off the transverse origin. As a check, extend these definitions to n=1. Then P_1=A_1^(-1), D_1=L_1 * L_1 by the unblocked Ward identity. The two single-element logarithm laws in Part II give F_1+Z_1=0 pointwise off the origin, and the neutral contribution vanishes. For n>=2 one must combine the terms before the final integration. They have separate logarithmic singularities. Part II proves integrability of the sum and the asymptotic formula.

# Part II. Uniform comparison and finite part

The expressions F_n, Z_n, A_n, L_n, P_n, D_n, tau and the star product are as defined there. Normalized measure is dk/(2 pi)^4. All estimates are analytic, no numerical fits.

## 1. The comparison mass and the main identity

Put r=|k|, Q=[-pi,pi]^4, A=A_1, L=L_1 and

    s_n = sum_{j in (Z/n)^3, j!=0} [4 n² sum_i sin²(pi j_i/n)]^(-1),
    M_mu = 2 tau(A+mu I) - 2 tau(L+mu) .

Thus s_n / n -> G_3(0), the three-dimensional lattice Green constant. This is Riemann convergence with a removable-in-integral inverse square singularity by shell counting. We shall prove

    Delta_n = -(1-n^(-4))/4 - 11/(3 pi²) log n
                  + integral_Q M_{1/s_n} + O(n^(-1/2)).                  (2)

The mass squared 1/s_n in this **one-loop comparison** is in coarse units and is not a physical photon or glueball mass. It treats the alias crossover on its correct scale.

## 2. Estimates for jets on all relevant scales

For a symbol U=sum b^m U_m modulo b³ use at k the norm

    |U|_r = max_{m+|alpha|<=2} r^(2m+|alpha|) |partial^alpha U_m(k)|,

where alpha ranges over the 0,1 directions. Matrix norms in fixed dimension are interchangeable. The star product is bounded by a numerical constant times the two norms. This follows immediately as each additional b consumes one derivative of each factor. In the normalized variables k -> k + r z, b -> r² b, all operations on these jets are finite polynomial or rational expressions. In particular on bounded sets with uniformly positive leading matrix the star inverse is uniformly Lipschitz. For diagonal leading matrices the functional r^4 tau is likewise uniformly Lipschitz by Part I. Scaling U by a positive constant does not change tau. All local normalizations here are by numbers fixed at the evaluation point, not functions differentiated with the symbol.

The uniform estimate needed is

    |P_n - (s_n I + A^(-1))|_r <= C [r^(-1)+log(2n)],        0<r<=2 pi.    (3)

Here and below superscript (-1) on symbols denotes star inverse. For the central alias, r^(-2) A_n and r^(-2) A have bounded jets and leading eigenvalues bounded below. They both differ by O(r) in this normalization from the scaled continuum jet of |k|² I + b S with S_01=-4i, S_10=4i and other entries zero. This follows by Taylor bounds on the displayed symbols in Part I. The central multiplier a is I+O(r) in scaled norm. This proves the first term of (3).

For clarity here are details for every noncentral alias. Write K=k+2 pi h, R=|h|>=1 with centered representatives. Then L_n(K) is comparable to R² uniformly (the endpoint bound |K_i/n|<=3 pi/2 suffices). Its derivatives of order j<=2 are O(R^(2-j)). The b coefficient of A_n and its first derivatives are O(1), O(1/n), while its b² coefficient is O(1/n²). Hence the inverse at order b^m and derivative order j, m+j<=2, is O(R^(-2-2m-j)). For each of a_i and its first two derivatives the bound is C/(1+|h_i|). Use summation by parts of the finite exponential sum, also with weights (l/n)^j of bounded variation.

In a positive magnetic order of a * A_n^(-1) * a†, either the inverse itself has positive magnetic order, or a derivative hits the ordinary inverse, or the term vanishes. Indeed when all star derivatives pair only the two outside factors, the ordinary inverse is diagonal and the two factors depend on the same single direction, so the skew contraction vanishes. This remains true after taking ordinary derivatives. Thus these orders, including the needed derivatives, are bounded by

    C R^(-3) / [(1+|h_i|)(1+|h_j|)] .

The sum is O(log(2n)) by bounding the product of reciprocal factors by the mean of their squares and summing first along one axis, then over three-dimensional shells.

At order zero only the diagonal occurs. Fix i, write l=h_i, p=h_perp, rho=|p|. The noncentral p=0 part is O(1) including derivatives. For p!=0 replace L_n(K) by L_perp=4 n² sum_{j!=i} sin²(pi h_j/n). Since |L_n-L_perp|<=C(rho+1+l²), the error in the reciprocal, summed with weight (1+l²)^(-1), is bounded by

    C sum_l (rho+1+l²) / [(1+l²) rho² (rho²+l²)] <= C' rho^(-3).

Derivatives on the weights satisfy the same estimate. Derivatives on the original reciprocal already cost at least one extra power of R. The remaining sum over l of |a_i|² is identically 1 by finite Fourier orthogonality, hence produces exactly s_n, including the zero derivatives of that constant. This proves (3).

## 3. Cancellation at the origin

Set P_*=s_n I + A^(-1), D_*=g† * P_*^(-1) * g. At nonzero k the following identities of jets hold pointwise.

    A * g = g * L,      g† * g=L,      D_* = L^2 * (1+s_n L)^(-1),

where the square is the star square. The first two are the unblocked Ward and gradient identities, and the third follows by multiplying out. By ordinary one-element functional calculus inside this associative algebra,

    2 tau(P_*) + 2 tau(D_*) = M_{1/s_n} - F_1 .                        (4)

In detail the corresponding logarithms are the differences of logs of A+I/s_n and A, and twice the log of L minus the log of L+1/s_n, up to constants. There is no local cyclic-permutation assumption on matrix symbols here. The resolvent calculus for one element is multiplicative by the resolvent identity. Equivalently, at a fixed k all truncated jets form a finite-dimensional associative algebra with nilpotent positive-order ideal, and the scalar holomorphic identities lift exactly.

Normalize P_n and P_* by T=s_n+r^(-2). Their jets are bounded with uniformly positive leading part. For P_* this is immediate. For P_n the central alias alone gives c/r² since |a_i(k)|>=2/pi, and the other aliases yield a uniform positive multiple of n already at order zero. Indeed in diagonal i keep just the n³-1 nonzero transverse classes and sum over all longitudinal indices. The weights |a_i|² sum to 1 in each such class, and L_n<=16 n². Thus the high part is at least (n³-1)/(16 n²) for every n>=2. Normalize D_n and D_* by r²/T, since |g|_r<=C r and |g(k)|>=c r. These normalized jets are again bounded with positive leading part. By (3) and the Lipschitz bounds,

    |Z_n - (M_{1/s_n}-F_1)|
        <= C r^(-4) [r^(-1)+log(2n)] / [n+r^(-2)] .

Its integral is O(n^(-1/2)+n^(-1) log²(2n))=O(n^(-1/2)), by integrating (1+r log(2n))/(1+n r²) in r. This proves integrability of the coarse difference even arbitrarily close to zero. Note how the order-zero reference operator keeps the nontrivial coarse gradient determinant.

## 4. Exact bulk difference and evaluation of the slope

Write u=|k|², v=k_0²+k_1². The continuum scalar jet gives

    J(u)=2/u²-8 v/(3u³) .

The continuum vector has the additional constant spin matrix S with tr S²=32, so the leading homogeneous densities for F_1 and M_0 respectively are

    H=2[2 J(u)-16/u²],     H'=2[3 J(u)-16/u²].

The remainders are O(r^(-3)) by the normalized jet bounds. Angular averaging sends v to u/2 and the radial measure to r³ dr/(8 pi²). Thus the logarithmic shell coefficients are -11/(3 pi²) and -7/(2 pi²), respectively.

By exact dilation of the symbols F_n(K)=n^(-4) F_1(K/n). The difference sum_h F_n(K)-F_1(k) is integrable by cancellation of H on the central alias. To integrate, omit a ball of radius epsilon in the coarse cell, unfold the aliases, then change variables to K/n. At fixed n the omitted noncentral balls cost o(1) as epsilon decreases to zero. The difference is just the singular annulus epsilon/n < |k| < epsilon in the limit, with integral -11/(3 pi²) log n. Together with (4) and the integrable error this proves (2) and also justifies using the spectator-plane identity under the four-dimensional integral. More precisely, the original constrained trace density is smooth at fixed n. Its 01-plane integral agrees almost everywhere in the transverse momenta with the plane integral of the combined L¹ density. Applying Fubini to each of those two densities gives the equality of the four-dimensional integrals. No use of Fubini on the separate singular terms is required.

Finally set

    C_lat = integral_Q [ M_0 - 1_{|k|<1} H' ] .

For 0<mu<=1 one may replace M_mu on the unit ball by the continuum expression

    H'_mu = -20/(u+mu)² -16 v/(u+mu)³

with an error bounded by C r^(-3), uniformly in mu. Normalize the vector and scalar jets by r²+mu as before. The error converges pointwise to M_0-H'. Outside the ball everything is regular. In the ball the angular mean of H'_mu is -28/(u+mu)² + 8 mu/(u+mu)³. Direct radial integration gives

    integral_Q M_mu = C_lat - 7/(4 pi²) log(1/mu) + 2/pi² + o(1).

For example with t=r/sqrt(mu), the finite part of the radial integral before the angular measure factor is
lim_{R->infinity} [integral_0^R (-28 t³/(1+t²)² + 8 t³/(1+t²)³) dt + 28 log R] = 16.

Using s_n/n -> G_3(0) now yields

    Delta_n = -65/(12 pi²) log n + C_thin + o(1),
    C_thin  = C_lat + 2/pi² - 1/4 - 7/(4 pi²) log G_3(0).

The coefficient is -11/(3 pi²) from the full bulk plus -7/(4 pi²) from the thin constraint, which has a longitudinal determinant left by the gauge quotient. In particular a scalar coupling obtained from straight products by direct n-to-1 decimation cannot be iterated using the usual local one-loop law with a uniformly bounded additive discrepancy as n grows. Composition on the entire blocked action is a separate operation. The extra term is not evidence for accelerated physical running. All steps here concern the first Gaussian coefficient.
