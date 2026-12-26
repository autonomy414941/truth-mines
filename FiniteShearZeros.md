# Finite shear zeros for every optical system along every causal geodesic

**Paper theorem for audit.** Curvature at a point is a local observation. Shear transported from a vertex or a surface depends on the whole intervening geodesic. We give a finite-count theorem for this second problem. The key calculation is a first-order oscillatory endpoint contribution to the variation of the optical shape. It acts on the trace-free part, as required by vacuum. In particular the estimate applies to the actual shear in the focusing term in Raychaudhuri.

## 1. Statements

Use the smooth weighted vacuum data on $\mathbb R^3$ and, alternatively, any nonempty fiber of the two marked expansions, as in FiniteTidalZeros.md §1. Use the full four-dimensional maximal globally hyperbolic development. Along any nonconstant null or timelike geodesic, with affine parameter $u$ and velocity $X$, use the parallel screen of dimension $n=2$ or the parallel rest space of dimension $n=3$, respectively. Write the Jacobi equation in a parallel orthonormal frame as
$$
                       J''+\mathcal R J=0,
$$
where $\mathcal R$ is its symmetric trace-free tidal form. An optical system here means **any** Lagrangian $n$-plane in the $2n$-dimensional space of transverse Jacobi fields. Equivalently its basis matrix $J$ has independent columns as solutions and $J^tJ'-(J')^tJ=0$. At regular parameters, those with $\det J\ne0$, define
$$
             C=J'J^{-1},\qquad b=\mathrm{tr}\,C,\qquad
             \sigma=C-(b/n)I .
$$
These are independent of the chosen solution basis. In particular systems from a spacelike surface or from a vertex are included. The multiplicity of a zero of $\sigma$ means the order of its first nonzero ordinary derivative in the parallel frame.

**Theorem.** On a residual subset of the vacuum data, and on a relatively residual subset of each of the stated fibers, all the following bounds hold simultaneously.

1. Along every null geodesic and for every optical system, the regular zeros of $\sigma$ satisfy
$$
                     \sum_i(2m_i-1)\le 8.                           \tag{1}
$$
For a system from a vertex on that geodesic the right side can be replaced by $6$.
2. Along every timelike geodesic the bound is
$$
                     \sum_i(5m_i-1)\le12 .                          \tag{2}
$$
For a system from a vertex the right side is $7$, so only a single simple zero is possible.

Here a vertex system consists of all fields vanishing at a given parameter. We count over all regular parameters together, allowing any number of intervening conjugate or focal times. A limiting singular endpoint is not included. Neither estimate is asserted optimal. These results apply to the physical expansion and shear of normal congruences along each generator, regardless of intersections with other generators. They impose no regularity of a caustic.

For example, in the null case on a regular branch with $b<0$,
$$
            \frac{d}{du}\left(\frac{2}{-b}\right)
                           =-1-\frac{2|\sigma|^2}{b^2}.
$$
The right side is strictly below $-1$ except at the finite set in (1). A branch cannot last for affine length $2/(-b(u_0))$ starting at $u_0$ with $b(u_0)<0$, including the possibility of a first focal point just at equality. Indeed any fixed positive regular initial subinterval already gives a strict deficit by integration. The finite count is stronger than what is needed for this strict comparison.

## 2. The effect we need from a variation

For a regular parameter the Riccati equation gives
$$
 \sigma'=-\mathcal R-\tfrac{2}{n}b\sigma-(\sigma^2)_{\rm tf}.
                                                                    \tag{3}
$$
Consequently a zero of order at least $m$ is equivalent to the vanishing of $\sigma$ and, if $m\ge2$, of $\mathcal R,\ldots,\mathcal R^{(m-2)}$. At a simple zero test there are no curvature equations. Consider a finite ordered list of regular observation parameters, with the initial optical plane represented by a symmetric shape at the first one. Alternatively take the vertex parameter as a label. For a selected observation $u_*$ let $o=\gamma(u_*)$.

The desired rank at each successive observation follows from the following variations, allowing geometric label variations together with genuine data derivatives.

* Vary a chosen tidal jet at $o$, with lower ones and the shear there tending to zero in variation, and all required observations at earlier parameters tending to zero in variation.
* Vary $\sigma$ at $o$ spanning all its components, with all required observations at earlier parameters tending to zero in variation. There is no requirement on tidal jets at $o$ for this second test.

The assertions concern limits in a fixed background comparison. A linear functional annihilating the actual differentials can therefore be tested on these limits, starting at the latest observed parameter and the highest tidal order there. For the unrestricted system at the first observation we can simply vary the initial symmetric shape to treat its shear. In the vertex case there is a convention on the order of this argument. First eliminate the coefficients after the vertex, starting with the latest. Each observation earlier than the selected point then uses a Jacobi segment staying strictly below that point, even if its segment runs forward to the vertex. When only coefficients before the vertex remain, **reverse the time direction**, eliminating the earliest of those first. Thus in every use of the variations the vertex is strictly before the selected point in the current orientation, and all remaining observations at other points use only earlier segments. Reversing the direction changes signs of some components, preserving the zero conditions and ranks. The initial data and expansion fiber do not change. This avoids any assumption about a single null line missing two prescribed segments on opposite sides.

## 3. Directions missing the geodesic

Fix a compact segment containing all observations and, in the vertex case, the vertex. For the construction at $o$ first consider the part of the segment preceding $o$. There is a nonempty open set of past light directions at $o$ whose rays miss this part apart from the common point. In fact take an achronal ray to a level strictly below the segment as in FiniteTidalZeros.md §2. If the reference geodesic is null choose the direction different from its own past direction. A meeting before $o$ would give two different causal paths from an interior point of the achronal ray to $o$, contrary to the corner argument there. Openness holds away from a fixed short neighborhood of $o$ by compactness on Cauchy time intervals. Near $o$ use a causally convex normal neighborhood and separation of directions. The argument applies in either time orientation.


Choose two distinct directions in the open set and a Cauchy surface $B$ through $o$ bisecting them as in FiniteTidalZeros.md §2. Then both lifts of the spatial wave frequency at $o$ miss the entire earlier segment. Take a small neighborhood for the local calculation at $o$. On any compact earlier part away from $o$, the resulting linearized wave has arbitrarily small norms through any prescribed finite number of derivatives by the argument of §3.3 of that note, with the altered amplitudes below. Here one needs the **uniform** statement on such a compact part. We record the verification.

In a neighborhood of any earlier point, the kernel of the linearized Cauchy solution operator from $B$ has wavefront contained in the null relation of [Sanders, arXiv:0911.1304, Theorem A.5](https://arxiv.org/abs/0911.1304), with the spatial restriction on the second covector, as in the cited argument. There is no diagonal because the earlier points are strictly before the spacelike Cauchy surface. Neither covector of a pair in that relation is zero. At the base point $o$ the second covector cannot have the prescribed direction or its opposite by the choice of rays. Localize the kernel in the product of small neighborhoods. Its Fourier transform in **both** variables is rapidly decreasing, to arbitrary order in the sum of frequency sizes, in the cone where the second frequency is in either sufficiently small cone of interest. Indeed the closed set of these directions on the joint unit sphere, including the limiting directions where the second covector is zero, is disjoint from the wavefront over the point pair. Compactness and finite cutoffs in the definition of wavefront give the assertion. Also rapid decrease holds when the first frequency is sufficiently large relative to the second, by the same exclusion of a zero second covector. Elsewhere the transform has polynomial growth. These three bounds imply uniform rapid decay after pairing with the oscillatory amplitudes near $o$, including any prescribed derivatives in the first variable. In the polynomial region the first frequency is bounded by a constant times the second, so integration in it costs at most another power. Outside the two narrow second-frequency cones the translated cutoff amplitudes decay faster than needed as in FiniteTidalZeros.md (6), with $2/5$ replacing $3/4$. A finite cover gives the compact assertion. Smooth projection errors tending to zero to sufficiently high orders are handled by ordinary linear energy.

## 4. Size of the constrained perturbations and the marked surface

Use the initial wave (3) and projection (4) in FiniteTidalZeros.md, now with
$$
             r\ge1,\qquad a=2/5,\qquad
                     \chi_\omega(x)=\chi(\omega^a x).              \tag{4}
$$
In either time orientation the first direction can be taken as one of the two characteristic lines for the spatial covector. Use the future orientation of the vacuum data to fix the sign of the second form in the seed. If necessary negate the spatial vector selecting the phase, so the first line is represented by $\ell=n_0\cdot dx-dt$ in the actual future Gaussian coordinate at $o$. Here $n_0$ is a spatial unit vector. As before the polarization $H$ is spatial transverse trace-free and the factors are $i^{-r}\omega^{-r}$ in the metric and $i\omega |d\phi|/2$ times this in the second form. The amplitude recursion for the linear constraints now costs $\omega^{a}$ per derivative and gains $\omega^{-(1-a)}$ at each order. We take enough terms to make the projection error negligible through all prescribed finite norms. The pointwise jet statement at $o$ through order $r$ is unchanged. For $r=1$ it is just the prescribed first metric jet.

There is an additional issue for the relative result. We no longer have smallness in $H^3\times H^2$ at $r=1$. But on compact sets the seed satisfies
$$
        \|w_\omega\|_{H^{31/20}\times H^{11/20}}
                 \le C\omega^{31/20-r-3a/2}=o(1).                  \tag{5}
$$
Indeed each ordinary derivative costs at most $\omega$ and the square root of the support volume is $O(\omega^{-3a/2})$. Interpolate the integer orders. The exponent is at most $-1/20$. This extends to the exact tangent by the projection estimate.

In the compact wave comparison the restriction of the metric variation to the original marked Cauchy surface has the first Sobolev order of (5), and its first derivatives the second, with norms tending to zero on compact sets. For detail, the linearized equation has smooth fixed coefficients. The compact Cauchy estimate from $B$ to the other smooth spacelike graph on each side holds in $H^1\times L^2$ by ordinary wave energy and the spacelike flux comparison. Apply the same estimate to differentiated equations to get $H^2\times H^1$. At crossings of the two graphs one can bound the portions on both sides separately by integrating the energy on the two regions between the graphs. Equivalently use restriction to the whole target graph from a single earlier Cauchy level below the compact observations, with the required compact base shadows and enlarged cylinder as in GenericVacuum.md §3.2. Interpolation with compact cutoffs gives (5)'s orders. The induced spatial metric derivative, induced second form variation and metric variation use at most first ambient derivatives. The trace from $H^{11/20}$ on the slice to the fixed two-surface $S$ is bounded into $L^2(S)$ since $11/20>1/2$. It follows that the input derivatives of the expansion pair are $o(1)$ in $L^2(S)^2$. This suffices for the finite-dimensional seed correction in FiniteTidalZeros.md §4 since all adjoint test fields are smooth. The remaining correction is a graph change in the same spacetime and can be handled by the label variations of §5 there. Thus the exact fiber imposes only an additional $o(1)$ in the physical variations through any prescribed finite orders.

## 5. The local endpoint calculation

Use a small fixed spacetime patch at $o$ in the wave comparison of §3.2 of FiniteTidalZeros.md, with initial lapse one and zero shift on $B$ near the point. In this patch solve the two scalar eikonal equations with initial phase $\phi=n_0\cdot x$ on $B$, with distinct roots $\partial_t\phi_\pm=\mp |d\phi|$ there. The phases are smooth on a smaller patch by ordinary local characteristic flow, since the initial surface is noncharacteristic for these two first-order branches. Both phases have nonzero derivative on the geodesic at $o$ by the open-direction choice. Reduce the patch to retain a uniform nonstationary margin. Choose a terminal subinterval $[u_*-\varepsilon,u_*]$ of the geodesic inside it, above all earlier observations and the base parameter of the Jacobi system when these are needed. For an unrestricted system at its base observation the first variation of the shear can instead be taken directly there.

Here are precise amplitude bounds sufficient for the argument. The linearized metric is, through a remainder arbitrarily small in any prescribed fixed $C^k$ norm on the shorter patch, the real part of
$$
     \omega^{-r}\sum_{\pm} e^{i\omega\phi_\pm}
                             \sum_{j=0}^{J}\omega^{-j} h_{\pm j}.
                                                                    \tag{6}
$$
At $o$ the leading amplitudes are $h_{+0}=i^{-r}H$ in the spatial block, zero otherwise, and $h_{-0}=0$. On the patch
$$
                   |\partial^m h_{\pm j}|\le C_{jm}\omega^{a(2j+m)} .
                                                                    \tag{7}
$$
They vanish along the reference geodesic near the lower end of the subinterval for large $\omega$.

To see this, apply the reduced linearized wave operator to each exponential term. The quadratic term in $\omega$ vanishes, the linear term is a transport operator along the corresponding phase gradient with smooth zeroth-order matrix, and the remaining operator is second order with smooth coefficients. Match Cauchy data in successive powers of $\omega^{-1}$. At each order the two initial amplitudes are determined by their sum and their sum weighted by $i\partial_t\phi_\pm$, subtracting the time derivatives of the preceding amplitudes in the second datum. The determinant is nonzero. In the leading coefficient the transverse trace-free conditions and sign of the second form enforce exactly one phase on $B$. The four gauge components have zero leading data by the frozen reduced gauge identities. The transport at order $j$ has the fixed second-order operator on the preceding amplitude as source, up to a constant phase factor. The order $j$ initial constraint-corrected amplitudes cost at most $\omega^{a(j+m)}$ for $m$ derivatives after removing their frequency powers, as in §4. Terms from the gauge conditions use also one derivative at order $j-1$, covered by the same bound. Induction using the smooth transport maps gives (7), including time derivatives by the transport equation. All supports follow the two flows of the initial shrinking support. The central phase rays do not meet the reference curve at the lower end, so there is the stated vanishing in a fixed neighborhood there.

Use the same large truncation index $J$ for the constraint recursion and transport. The wave residual from the last amplitudes in $C^m$ is bounded by
$$
             C_{Jm}\omega^{-r-J+m+a(2J+2)} .
$$
The last unmatched time derivatives on the base have the same or better bound. The exact constraint projection error can be made negligible in the required orders at the same time by increasing $J$. Since $2a<1$, fixed high-order linear wave estimates on a smaller compact patch give the asserted remainder. In applying those estimates one may first extend the amplitudes in the local characteristic charts to a slightly larger spatial disk containing the domain of dependence of the chosen short interval. No assertion about absence of caustics beyond this local construction is used.


For a smooth fixed matrix weight $K(u)$, integrate any of these amplitudes against its exponential along the reference curve. Repeated integration by parts with $(i\omega\phi_\pm')^{-1}d/du$ gives the upper endpoint value divided by $i\omega\phi_\pm'$ at first order. Each further endpoint term gains $\omega^{-(1-a)}$, by (7). The remainder after $N$ integrations is bounded by the amplitude size bound times $C_N\omega^{-(1-a)N}$, with the same additional derivative costs if some derivatives are already on the amplitude. For a partial interval the same bounds apply with both endpoints included. In particular the indefinite integrals of the metric variation and of its first derivatives against smooth weights are $o(1)$ uniformly. The highest exponent for the first derivatives is $1-r$ before integration, and the extra terms from differentiating an amplitude cost at most $\omega^{a-1}$ relative to differentiating the phase.

Consequently the variations of the geodesic, velocity and parallel screen frame are $o(1)$ uniformly through $u_*$. Start at an earlier parameter with fixed point and algebraically adjusted velocity and frame. Before the terminal subinterval use the compact assertion of §3. On that subinterval use variation of constants for the linearized geodesic and parallel transport equations, with fixed smooth coefficients and forcing linear in the metric variation and its first derivatives. The preceding uniform primitive estimate applies to their fundamental matrices. The norm of the metric variation itself is $o(1)$ there. Thus in differentiating the tidal form along the parametrized geodesic, the terms involving variations of position, velocity, frame or metric value cost $o(1)$ in integrals, since the remaining factors are fixed smooth background tensors.

It remains to integrate the direct curvature variation against a fixed smooth tensor weight. In (6) the two derivatives on the exponential give the symbol of the linearized curvature on $d\phi_\pm$ times $(i\omega)^2$. All terms with one or both derivatives on the amplitudes, or on the phase gradient, contribute $o(1)$ after integration by the preceding bounds. The terms $j\ge1$ with both derivatives on the exponentials give at most $O(\omega^{1-r-(1-2a)j})$ after integration. For the leading term only the first phase has an upper-end contribution, and the first boundary term gives, writing the weight as a linear map $K$,
$$
 \int^{u_*} K(u)\,\dot{\mathcal R}(u)\,du
     =
     \begin{cases}
         K(u_*)\,\mathcal B_{\ell,H}+o(1), & r=1,\\
         o(1), & r\ge2 ,
     \end{cases}                                                     \tag{8}
$$
where the dot means variation and the integral starts at the base or any fixed earlier parameter in the segment. Up to the sign convention for $W$,
$$
 \mathcal B_{\ell,H}(U,V)=
       \frac{H(\ell(X)U-\ell(U)X,\ell(X)V-\ell(V)X)}
                        {2\ell(X)} .                               \tag{9}
$$
Indeed $(i\omega)^2 i^{-1}\omega^{-1}$ times $(i\omega\ell(X))^{-1}$ is $1/\ell(X)$. Taking the real part retains this term. Formula (9) is trace-free, and as in FiniteTidalZeros.md (7) it spans all trace-free symmetric tensors on the screen or rest space, allowing variation of the first direction over the available open set. For non-null $X$ use analyticity of the transverse trace-free projections as in that proof. The occurrences of $X$ here refer to the actual chosen affine orientation along the test interval.

## 6. Optical shape and counting

Use the fundamental solution of the background equation in the variables $(J,J')$. It is smooth through caustics. With fixed numerical initial Jacobi data in the varying parallel frame, the linearized equation has forcing $(0,-\dot{\mathcal R}J)$. At a regular final parameter,
$$
               \dot C=(\dot J'-C\dot J)J^{-1}.
$$
The variation of constants formula expresses this as the integral in (8) with a smooth weight having $K(u_*)A=-A$, since the propagator is the identity at equal arguments. Earlier observations likewise use only their own segments. This works with the standard numerical data $(0,I)$ at any prescribed vertex and with $(I,C_0)$ at an unrestricted first regular observation. There is no inverse matrix at an intervening singular parameter in this calculation. Thus (8) with $r=1$ gives the required ranks for the shear. For the curvature tests in (3) use $r=j+2$ and the degree-$r$ jet as in FiniteTidalZeros.md (7). Formula (8) makes the simultaneous variation of $\sigma$ tend to zero. The movement of the test point and parallel frame is negligible by §5. This proves the rank assertions of §2, including after time reversal in the vertex case.

For clarity use the following physical labels in the transversality calculation. Take a geodesic with $N$ ordered affine parameters as in FiniteTidalZeros.md §6 and add either a symmetric matrix at the first parameter, or a vertex parameter different from all the observations. The initial null energy or unit timelike normalization is fixed on the marked Cauchy surface. If using another orientation or affine starting label in a variation, rescale the optical matrices and parameter increments accordingly. Vanishing of the equations is unchanged, and at a joint zero the target transformations are invertible. Smoothness holds on the open domain where the observations and vertex exist and the Jacobi matrices at the observations are regular. On the unrestricted branch we can always represent an optical plane giving those regular observations by its shape at the first one. In the null case use a local orthonormal frame of the quotient and its parallel continuation. Rotations change the representatives by conjugation. All labels thus have countable chart covers. The same finite-family combination and compact-box argument as in FiniteTidalZeros.md §§5–6 apply to these smooth ordinary differential equation observations, using enough fixed orders for each tuple. The relevant dimensions are
$$
 \begin{array}{c|cc|c}
        &\text{arbitrary plane}&\text{vertex}&\text{equations}\\ \hline
       \text{null}&5+3+N&5+1+N&2\sum m_i\\
       \text{timelike}&6+6+N&6+1+N&5\sum m_i .
 \end{array}
$$
Excess equations therefore exclude a joint zero residually, for all finite tuples simultaneously. This proves (1)–(2), including the vertex bounds.

**Checks and limits.** The argument permits an arbitrary number of intervening focal points. It does not estimate the number of singular parameters of $J$. The endpoints of the compact observation interval can approach a singularity only after applying the countable avoidance argument. No estimates uniform in that limiting segment are used. A finite number of zeros of the shear places no quantitative positive lower bound on its integral on a shrinking tail, and does not by itself form a closed trapped surface.
