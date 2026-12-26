# A finite bound on nongeneric points along every causal geodesic in vacuum

**Paper theorem for audit.** We prove a simultaneous finite bound, including along geodesics going to singular endpoints. The same result holds with both null expansions on a prescribed surface held fixed as functions. This strengthens the isolated-zero conclusion of GenericVacuum.md. The argument uses constrained high-frequency variations with two specially chosen characteristic directions, a wavefront estimate and ordinary finite-dimensional transversality. The Cauchy surface used to construct a variation is allowed to depend on the direction.

## 1. Theorems

Work with the smooth weighted asymptotically flat vacuum data space $\mathcal D_\lambda$ on $\mathbb R^3$, $1/2<\lambda\le1$, of GenericVacuum.md §1. Thus $g-I,k$ decay with all derivatives at weights $\lambda,1+\lambda$, respectively, with one extra power per derivative and the corresponding supremum seminorm topology. Use $k=-\mathcal L_T g/2$ and the entire smooth maximal globally hyperbolic development. If $S$ is a fixed smooth closed connected embedded two-surface in the initial space, set
$$
          \Theta=(-\mathrm{tr}_S k+H,-\mathrm{tr}_S k-H),\qquad
          \mathcal F_b=\{d\in\mathcal D_\lambda:\Theta(d)=b\},
$$
with $H$ the outward mean curvature. Both functions are taken in the original marking.

For a causal geodesic of affine velocity $X\ne0$ use $V_X=X^\perp$ in the timelike case and the screen quotient $X^\perp/\mathbb R X$ in the null case. Put
$$
        A_j=(\nabla^j_{X,\ldots,X}W)(\,\cdot\,,X,\,\cdot\,,X)|_{V_X},
                     \qquad W=\mathrm{Rm}(\mathbf g).
$$
These are the derivatives of $A_0$ in a parallel frame, symmetric and trace-free. A nongeneric point on the geodesic means $A_0=0$ there. Its multiplicity $m$ is the least $j\ge1$ with $A_j\ne0$, or infinity if none. These notions are independent of the affine parametrization. This is the pointwise test in [Larsson, arXiv:1701.07199, Definitions 1.2–1.4 and Main Theorem](https://arxiv.org/abs/1701.07199), by the alternating-tensor identity of GenericVacuum.md §1. See also the explicitly vacuum questions in [Chruściel–Galloway, arXiv:1308.6057v2, p. 3](https://arxiv.org/abs/1308.6057v2).

**Theorem 1.** On a residual subset of $\mathcal D_\lambda$, and also on a relatively residual subset of **each** nonempty $\mathcal F_b$, the following statements hold simultaneously in the full development.

* On every nonconstant null geodesic the nongeneric points satisfy
$$
                           \sum_i(2m_i-1)\le5 .                      \tag{1}
$$
In particular there are at most five, any third-order zero is the only zero, and two double zeros are impossible.
* On every timelike geodesic there is at most one nongeneric point, and it is simple.
* For every spacelike direction one of $A_0,A_1$ is nonzero.

Thus the geodesic generic condition holds in all three causal types, also in the prescribed fibers. A count in (1) can be taken over **any** finite subset with the actual multiplicities. We make no claim that five is attained. Local isolation alone would leave open accumulation at an end outside the manifold.

**Theorem 2.** For the same residual assertions no two distinct events have matching curvature and first covariant derivative under any linear similarity of the tangent metrics, using the natural scale factors. In particular there is no nonidentity local homothety, even between small open sets. This concerns exact symmetry at regular events, and does not rule out a symmetric singularity model in a limit.

The relative assertions are for each fixed fiber with its own residual subset. They do not follow by restricting an ambient residual set. We first prove a variation lemma applicable to both versions.

## 2. Avoiding finitely many earlier points

Let $o$ be a point in the development. Let $P$ be a finite set of other points, none in $J^+(o)$. There is a nonempty relatively open set of past light directions at $o$ whose null geodesics through the past miss every point of $P$.

To see this, take a smooth Cauchy temporal function, and a level $\Sigma_-$ strictly below $o$ and all of $P$. The shadow $J^-(o)\cap\Sigma_-$ is compact, contains a nonempty open subset and is proper since the Cauchy surface is noncompact. Its relative boundary is infinite. Indeed removing finitely many points from the connected three-manifold leaves it connected, and both the interior and exterior are nonempty. Each boundary point is connected to $o$ by an achronal null geodesic. For a fixed $q\in P$, at most one of these endpoints can have a connecting ray through $q$. Such a ray is achronal with $q$ strictly interior, so every causal path from $q$ to $o$ must have the same null direction at $q$, by the timelike shortcut at a corner. This determines the whole ray and its unique initial intersection. Thus there are infinitely many choices missing $P$. The directions hitting any fixed $q$ form a closed set, by continuous hitting of a Cauchy level through $q$ on past null geodesics. Each inextendible null geodesic reaches that level and is transverse to it. This proves the claim.

Choose two distinct directions in this open set. There exists a smooth spacelike Cauchy surface $B$ through $o$, equal to the original initial surface $\Sigma$ off a compact set, whose future unit normal at $o$ makes these rays opposite in its sky. Indeed the sum of two nonproportional past null vectors is past timelike. Use the negative normalized sum for the normal and a small acausal disk with this tangent plane, followed by GenericVacuum.md §3.1. In an adapted orthonormal frame write the null covector for one chosen line up to sign and scale as
$$
              \ell=n\cdot dx-dt,\qquad |n|=1 .
$$
The two null lifts of the same spatial covector $n\cdot dx$ are precisely the two chosen lines. In particular **both** lifts miss the other events, also if the spatial covector is negated. This is why choosing $B$ after the two directions is useful.

## 3. Concentrated constrained variations

We prove the following fact in the ambient vacuum space. At $o$, for any chosen first direction in this open set, any transverse trace-free polarization $H$ and any integer $r\ge2$, take the homogeneous jet
$$
                h_{ij}=H_{ij}\frac{(n\cdot x-t)^r}{r!},
                 \qquad h_{0a}=0,\quad Hn=0,\quad\mathrm{tr}\,H=0 .   \tag{2}
$$
There are variations, derivatives of genuine smooth vacuum families in the stated data topology, with these three properties in smooth local spacetime comparisons.

1. Their metric jets through order $r$ at $o$ tend to (2), with all lower jets tending to zero.
2. At all points of $P$ their jets through any prescribed finite order tend to zero.
3. The metric variations tend to zero in $C^1$ on any prescribed compact comparison region, including compact geodesic segments and neighborhoods of the marked surface $S$.

One can work in a smooth wave-map comparison with base $B$, using metric normal initial gauge near $o$. In particular the motion of a geodesic with consistently varied initial label and its velocity tend to zero at first order on a compact parameter segment. The jets here are first variations, not the derivatives of the perturbed metric with respect to its wave frequency.

### 3.1. The seed and exact constraint projection

Use spatial coordinates on $B$ near $o$ with metric Euclidean there and $x(o)=0$. Put $\phi=n\cdot x$, $s=|d\phi|_{g_B}$, and extend $H$ smoothly as a trace-free tensor transverse to $d\phi$ for the actual spatial metric. Take a cutoff $\chi$ supported in the coordinate unit ball, equal to one near zero. For frequency $\omega\to\infty$ use $\chi_\omega(x)=\chi(\omega^{3/4}x)$. Take real parts of the complex leading seed
$$
       \omega^{-r} i^{-r} \chi_\omega
             \left(H,\ \tfrac{i\omega s}{2}H\right)e^{i\omega\phi}.
                                                                    \tag{3}
$$
It kills the mixed principal symbol of the two linearized constraints at every point. The sign of the second form gives $-\partial_t h/2$ in this convention.

For clarity the linear corrections of VacuumPulses.md §5.1 work with this shrinking support. Let $P_B$ denote the constraint derivative on $B$. On $(\omega^{-r}a,\omega^{1-r}b)e^{i\omega\phi}$ the amplitude of $P_B$ is
$$
    \omega^{2-r}\left(\mathscr P_{d\phi}+\omega^{-1}L_1+
                                      \omega^{-2}L_2\right)(a,b)
$$
where $L_j$ are fixed smooth operators of orders at most $j$ and the onto symbol is
$$
 \mathscr P_\xi(a,b)=\left(|\xi|^2\mathrm{tr}\,a-a(\xi^\sharp,\xi^\sharp),
                      i(b(\xi^\sharp,\cdot)-\xi\,\mathrm{tr}\,b)\right).
$$
Choose its smooth right inverse on the support. Starting with the leading pair of amplitudes, define $u_j$ by applying this right inverse to $-L_1 u_{j-1}-L_2 u_{j-2}$, $u_{-1}=0$. For fixed $j$,
$$
        |\partial^k u_j|\le C_{jk}\omega^{3(j+k)/4}.
$$
Use the sum of $\omega^{-j}u_j$ through $j=J$. Each further order gains $\omega^{-1/4}$ and the residual is bounded in any fixed $C^m$ norm by $C_{Jm}\omega^{2-r+m-(J+1)/4}$. All supports remain inside the same ball. Choose $J$ to make the residual small to any required finite list of powers and orders, then fix $J$.

For the resulting real seed $w_\omega$, use the exact constraint solution of GenericVacuum.md §2 with derivative
$$
          v_\omega=w_\omega-\mathcal R_B P_B w_\omega .              \tag{4}
$$
Here $\mathcal R_B$ is its fixed weighted right inverse on the moved slice. By the residual bound the correction tends to zero to all required finite orders, choosing the list with a margin for Hölder norms. The data variation (4) is tangent to actual smooth families with end variations of weights $1,2$. The leading seed gives the prescribed spatial jets of orders $r,r-1$ at $o$ and zero lower jets in the limit. All correctors have vanishing jets through these respective orders in the limit, since the amplitude at order $j\ge1$ including its frequency factor is $O(\omega^{-j/4})$ and a derivative costs at most $\omega$.

The key smallness on every fixed compact part of $B$ is
$$
       \|w_\omega\|_{H^3\times H^2}
                         \le C_J\omega^{3-r-9/8}=o(1) .             \tag{5}
$$
The last power uses the square root of the three-volume of the support. It is strictly favorable even for $r=2$. The same convergence holds for (4) by the smooth smallness of the projection error locally.


### 3.2. Comparing the linearized solutions on compact regions

Use the compact comparison lemma of GenericVacuum.md §3.2 for the finite families on $B$. Identify the base exactly. In the wave-map reduction about the given solution the metric variation $u$ is a solution of a smooth linear system with principal symbol $\mathbf g^{ab}\xi_a\xi_b I$ (after constant normalization). In particular it is normally hyperbolic. Take lapse and shift on $B$ equal to their fixed reference values, using Gaussian coordinates there near $o$. The initial metric variation in this gauge is algebraic in the spatial metric variation, and its normal derivative is a linear differential operator of order at most one in that variation and zero in the second form variation. The latter follows from the definition of second form and the four reduced gauge conditions, which solve for the remaining normal derivatives. Smooth fixed coordinate changes introduce only the same lower orders.

In this computation the linearized solutions can be evaluated using the global linear Cauchy operator on the original spacetime with base $B$. Indeed each compact comparison is made in a region extending back to the base in the corresponding time direction, with the same local reduced equation there, so uniqueness identifies the derivative. The ordinary linear wave energy estimate on compact slabs with a slightly enlarged compact initial shadow gives smallness in $C_t H^3$ and $C^1_t H^2$ locally from (5) and (4). This follows also by applying the fixed compact auxiliary cylinder construction of the comparison lemma to the linear equation with cutoffs on initial data outside the required shadow. By spatial Sobolev embedding this is $C^1$ smallness in spacetime, proving property 3. The compact regions and the comparison at zero parameter are fixed as $\omega$ increases. Existence of the genuine nonlinear families need only hold on separate parameter intervals for the different seeds.

At the point $o$ the top-order jets agree with (2). At the frozen principal order the gauge for the four time components is
$$
         \partial^a(h_{ab}-\tfrac12 \mathbf m_{ab}\mathrm{tr}_{\mathbf m} h)=0
$$
for the tangent Minkowski metric $\mathbf m$, and the other six normal derivatives come from the second form. The polynomial (2) satisfies these conditions and the flat wave equation. The first time derivatives on $B$ are determined uniquely, and the remaining time derivatives are determined recursively by the reduced wave equation. All terms containing a lower jet vanish in the limit. This proves property 1.

### 3.3. Excluding the effects of both wave directions at earlier events

For a point $q\in P$ off $B$, evaluation of any fixed linearized metric jet at $q$ is a distribution on the two Cauchy data fields. Its wavefront at $o$ can have only spatial covectors whose null lift at $o$ reaches $q$. We recall why this includes the case of caustics. For the bundle wave system use the advanced or retarded fundamental solution and [Sanders, arXiv:0911.1304, Theorem A.5](https://arxiv.org/abs/0911.1304). Off the diagonal the kernel wavefront is contained in pairs of null cotangents linked by the null bicharacteristic relation, up to the kernel sign. Derivatives do not enlarge this set. The Cauchy representation near $(q,o)$ uses the restriction of the kernel and its base-normal derivative, multiplied by smooth coefficients. For instance apply the Green operator to the jump source obtained by multiplying a homogeneous solution by the Heaviside function of a defining time of $B$, choosing the appropriate side. The jump source consists of a delta and a first normal derivative of a delta on $B$. Restriction to the evaluation point and base together is permitted by the wavefront pullback theorem because a nonzero null covector at the base cannot annihilate the spacelike tangent space. Taking the indicated jets in the first variable before restriction and then passing to the spatial metric and second form by differential operators preserves the inclusion. On $B$ away from $o$ it follows directly by the local Cauchy jet recursion. The argument concerns the true smooth linearization and uses no geometric optics approximation through a conjugate locus.

By §2 both signs of $d\phi(o)$ are excluded from this wavefront. For a compactly localized evaluation distribution $U$ equal to the given one near $o$, $\widehat U$ is rapidly decreasing in fixed cones about both signs after restricting the localization sufficiently. The amplitudes in (3) and the finite corrections have, including polynomial factors or any fixed finite number of derivatives, Fourier bounds
$$
            C_N \omega^m(1+|\zeta|/\omega^{3/4})^{-N},
                          \qquad N\ge0,                            \tag{6}
$$
where $m$ is fixed independently of $N$. This follows by integration by parts or rescaling the support and the derivative bounds on $u_j$. The phase is linear. Pair in Fourier variables with the translates of these functions by $\pm\omega n$. Within a small fixed fraction of $\omega$ of either center the rapid decay of $\widehat U$ applies. Outside, (6) gains arbitrary powers since $3/4<1$, absorbing both the polynomial growth of $\widehat U$ and the volume integral. This gives decay faster than every inverse power for the seed part. The correction in (4) gives $o(1)$ for the same finite evaluations by taking sufficiently high residual orders and using ordinary fixed compact linear wave estimates. This proves property 2.

## 4. Imposing an exact marked pair of expansions

For the relative result take a regular datum of $\mathcal F_b$ in the sense of PrescribedExpansions.md §5. These data form an open dense subset of that fiber by §§6–7 there. We prove that the perturbations in §3 can be used without changing either marked function.

Transfer each genuine family from $B$ back to $\Sigma$ by the compact comparison of GenericVacuum.md §3.2. In the marked comparison keep $\Sigma$ fixed as a spacelike graph equal to $B$ outside a compact set, choosing the comparison with a margin around the compact change. At zero the derivative of the induced metric and second form on $S$ has size $o(1)$ in $C^1\times C^0$ by property 3, since restriction to a fixed embedding and the second form use at most the first ambient jet. Therefore the change of the expansion pair at first order tends to zero in $C^0(S)^2$. There is no assertion of smallness in all tangential orders.

At the original datum $d$ take the fixed finite seeds $q_i$ and the graph subspace complementary to the graph kernel in PrescribedExpansions.md §5. Add these parameters to the transferred families on $\Sigma$, using the original weighted right inverse at $d$ to correct constraints after adding the seeds. If $d(s)$ denotes any transferred family, solve
$$
       \Phi\left(d(s)+\sum t_i q_i+\mathcal R z(s,t)\right)=0,
                 \qquad z(s,0)=0 .
$$
The same implicit theorem as in GenericVacuum.md §2 applies at $(0,0)$ with $D_z=I$. For decay subtract $\Phi(d(s))$ and use its fixed finite-family bounds in the coefficient estimates of §2.2 there. The graph variables are realized by changing the marking and slicing on a compact set in the resulting spacetime, as in PrescribedExpansions.md §5. The map in these extra seed and graph variables to expansion changes is invertible at zero on the fixed complements. Solve the **two functions** equal to $b$ by that implicit theorem. Smoothness, the common collar for each fixed finite family and return to the weighted topology follow as in §§5,7 there.

Only the first variation of the finite seed part is needed for the spacetime estimates. Let $J$ be the graph derivative of the two expansions. Modulo $\operatorname{ran}J$, the chosen seed columns form a basis. Pairing the differentiated equation with the smooth adjoint null fields of $J$ shows that the derivatives of the additional finite seed parameters tend to zero. In fact those coefficients are bounded by a fixed constant times the $C^0$ size of the input expansion variation. Thus the extra physical perturbation tends to zero to every required finite order on the prescribed compact spacetime regions. The graph correction, whose higher derivatives need not tend to zero at the linearized level, does not change the spacetime at all. It changes which surface is the marked initial one in that spacetime. The compact Cauchy comparison ensures the maximal developments are identified.

More explicitly, for the transferred family without new seeds use the original compact spacetime charts based on $B$. For each value of its parameter compare the extra seed perturbations in charts based on $\Sigma$ and with zero extra parameters giving precisely the former charts. This is the parameter-dependent version of the compact comparison lemma, using the uncorrected family as wave-map background and the given marked graph as base. Pull back to the original charts. At zero the derivatives in the new seed variables use only the original background, the fixed marking and fixed seeds, independently of the localized direction. The chain rule therefore adds only $o(1)$ in any required finite norms to the three limits of §3. In using these comparisons one is free to evaluate at physical events and geodesics in the varying spacetime. The expansion pair, in contrast, is always evaluated on the final marked surface.


## 5. Ranks at multiple observations

At an event $o$ let $j=r-2$. The variation of $\nabla^j W$ from (2) has the plane curvature as leading value, with $j$ additional factors of $\ell$ in the derivative slots. At all earlier orders the limit variation is zero. In particular at a fixed vector $X$ the effect on $A_j$ is, up to an overall sign,
$$
   \tfrac12\ell(X)^j H(\ell(X)U-\ell(U)X,\ \ell(X)V-\ell(V)X)         \tag{7}
$$
in the slots $U,V$. The arguments of $H$ are understood modulo the null line in $\ker\ell$. This follows from the four leading second derivatives in the curvature formula, as in GenericVacuum.md (10). Thus it is independent of the choice of normal used to realize the polarization on the moved Cauchy surface.

For null $X$ choose the first direction from the open set of §2 with $\ell(X)\ne0$. The map between the screens in (7) is a similarity of ratio $|\ell(X)|$. This gives both components of a trace-free symmetric screen form. For timelike $X$ the resulting tensors as the first direction varies span all five components. Indeed in its rest space these are the trace-free plane tensors perpendicular to each available direction. A linear functional annihilating them on any open set of directions annihilates them for the whole sphere by analyticity of the orthogonal trace-free plane projection. The three coordinate axes already suffice. At a single spacelike $X$ without other points to avoid, use the same span argument as GenericVacuum.md §5 with $\ell^\sharp=X+U$ for unit spacelike $X$ and variable unit timelike $U\perp X$. On the Lorentz three-space $X^\perp$ the available tensors are the trace-free forms on $U^\perp$ extended by zero on $U$. For example a symmetric trace-free annihilator has isotropic spatial block in every boosted frame. Boost in either coordinate space direction from one frame and impose vanishing of the mixed spatial entry to kill both time-space entries. Equality of the two spatial entries after a boost then makes the form a multiple of the Lorentz metric and hence zero.

Fix a causal geodesic with finitely many distinct observations in increasing order. At each require $A_0,\ldots,A_{m_i-1}$ to vanish for some positive finite $m_i$. In a compact spacetime comparison vary the geodesic with a fixed starting position at the first observation, initial direction adjusted algebraically to the varying metric, and fixed affine increments in this normalization. Use local algebraic frames for the screens at the observations. Property 3 of §3 and the linearized ordinary geodesic equation give $o(1)$ first variations of position and velocity at all the observations, and of the algebraic frames. More precisely the forcing of the linearized equation is bounded by a constant times the $C^1$ norm of the metric variation on the reference segment. The remaining coefficients are fixed and bounded there. The additional changes of the evaluated tensors multiply fixed higher jets of the background and also tend to zero.

It follows that at any joint zero the differential in **data and geodesic labels together** has rank $2\sum_i m_i$ for null geodesics and $5\sum_i m_i$ for timelike ones. Indeed suppose a functional annihilates all variations. Take the latest point with a nonzero coefficient, and the highest nonzero coefficient there. Use (2) of corresponding degree, with $P$ all earlier points. Properties 1–3, (7) and the algebraic spans make the functional zero at that highest order, a contradiction. No estimate on higher derivatives at later points was used. The same reasoning with just one spacelike observation gives rank ten for its first two forms.

Here are details ensuring these ranks have the claimed finite-parameter meaning.

* Parametrize the oriented causal geodesics by their unique initial intersections with $\Sigma$, with future unit timelike velocity or initial null velocity of unit energy against the initial normal, and use variable affine parameters for the observations, allowed to be negative. These are smooth labels where the indicated segments exist. A family constructed in §4, in which the initial graph moves, can use the above geodesic comparison by varying these labels. Follow the compared geodesic to its transverse initial hit, renormalize and adjust its affine parameters. At a joint zero this has the same derivative of the equations up to invertible changes of components, including the powers of the velocity normalization. This procedure does not require small derivatives of the graph correction. Smoothness for each individual family follows from the compact comparison on a region including the segment back to its initial hit.
* A rank test from different moved slices can use one common smooth comparison based on the final marked data. On overlaps, spacetime identifications for a given smooth family differ by smoothly varying local diffeomorphisms, by solving the fixed comparison gauge or using geodesic coordinate charts from the marked base. In the causal calculation the outputs along the labeled geodesics are geometric. Changes of chart and frame at a joint zero therefore only change the representative data derivative by label derivatives and an invertible target identification. The same holds for independent physical events, directions or matching frames used below, allowing the respective label variations. We can fix the target bases at the original configuration in advance.
* The output space is finite dimensional, so finitely many actual variations and label columns suffice for each joint rank. They can be combined in **one** finite family. Take the induced initial-data derivatives of the finitely many genuine curves on the final marked $\Sigma$. They have end weights $1,2$ and solve the linearized constraints. Use them as seed directions in GenericVacuum.md §2, solving the exact constraints. The linear projection is the identity on them. In the fiber case solve also the expansion pair by the fixed seed and graph complement of §4. Its additional derivative is zero since the chosen tangent vectors already annihilate $D\Theta$. For these noncompact tangent seeds the same weak weighted implicit theorem applies. To check the endpoint, outside the fixed ball move the **linear** term of each seed through $P_\Sigma$, which is zero. In the equation for the flat Laplacians of the correcting potentials, all other seed contributions have an extra decay factor from a coefficient error or another varying factor, hence weight at least $2+2\delta>3$ with $1/2<\delta<\lambda$. The Newton estimates and differentiated version of GenericVacuum.md §2.2 apply unchanged. Equivalently one can first approximate these tangent inputs in sufficiently high weak norms by compact seeds, project and solve the expansion equations, preserving the finite rank by openness. The data derivative of the observations for each initial tangent is the same in a common marking by linearized Cauchy uniqueness in the comparison gauge.

## 6. Counting and the bound

For $N$ ordered observations, the respective physical dimensions and numbers of equations are
$$
 \begin{array}{c|c|c}
       &\text{geodesic with observations}&\text{equations}\\ \hline
  \text{null}&3+2+N&2\sum_i m_i\\
  \text{timelike}&3+3+N&5\sum_i m_i .
 \end{array}                                                        \tag{8}
$$
The initial normalization and the Cauchy hit remove both affine redundancies. A single spacelike direction has dimension $4+3$ with unit normalization and the two forms give ten equations.

Whenever the last column is larger, the joint zeros are avoided residually. We spell out the countability for this assertion. Use countable compact boxes in smooth initial position, direction and ordered parameter coordinates with rational bounds. Local frames on the initial space can be chosen by orthonormalizing a fixed coordinate basis, depending smoothly on the data. On each box the data for which all observations exist form an open set by compact Cauchy stability. Inside it the existence of a joint zero in the box is closed. Work first in the ambient space or in the regular part of the fixed fiber. Fix a datum there. By compactness of its zero set on the box and the rank test in §5, finitely many families suffice to retain full rank on neighborhoods of all these zeros. Combine their directions by the procedure there. For small parameters all zeros on the box are covered by the same neighborhoods by compactness. In each neighborhood the zero set in the joint parameters and labels is a smooth submanifold of dimension strictly less than the parameter dimension. Its projection has measure zero, by the finite-dimensional Sard theorem or the local Lipschitz image estimate. This also excludes zeros on the boundary of the box by using open neighborhoods of the configurations. Arbitrarily close data thus avoid all such zeros on the box. The relatively closed bad set has empty interior and is nowhere dense in the whole space since the parameter-domain set was open. The regular part of a nonempty fiber is relatively open dense, so the same conclusion holds on the full fiber.

For spacelike directions and independent event configurations use the redundant countable observation labels of GenericVacuum.md §6, namely points of the future timelike unit mass shell specified by initial velocities and proper times, with additional direction or frame coordinates. Each event has a lift. The physical variables near a configuration can be used in a compact comparison with the finite-parameter family. Equivalently choose local sections of the mass-shell projection. The equations depend only on those physical variables. The local dimension count is made after discarding the extra velocities, and compact label boxes are used to locate and cover the configurations. This does not require the weighted data space to be separable.

Take the countable union over boxes, $N$ and all positive integer tuples. All the spaces under consideration are Baire, using closedness of the fixed fiber in the vacuum space. For a null geodesic the forbidden inequality is $\sum_i(2m_i-1)>5$. Thus we can have neither six distinct zeros nor any zero of infinite order, and the full list satisfies (1). For a timelike geodesic even two distinct zeros give ten equations on eight variables and a double zero gives ten on seven variables. The single spacelike calculation rules out simultaneous zeros of the two indicated forms. This proves Theorem 1.

As a consequence, even on each realized fiber, for **every** spacelike two-surface anywhere in the development a null normal with initial expansion $\theta\le0$ has $\theta<0$ at every positive affine distance before its first focal point on the normal sheet. Indeed affine Raychaudhuri gives $\theta'=-|\chi|^2$. Equality through any positive interval forces the full second form and hence $A_0$ to vanish on that interval by the Riccati equation. At a marked outward MOTS, the geodesic generic requirement of Chruściel–Galloway Proposition 1.1(iii)(a) thus holds on every outward generator in these data.


## 7. Distinguishing events up to a similarity

Given distinct $o,o'$ suppose that for a Lorentz isometry $L:T_oM\to T_{o'}M$ and $c>0$,
$$
            W_o=c^2 L^* W_{o'},\qquad
          (\nabla W)_o=c^3 L^*(\nabla W)_{o'}.                     \tag{9}
$$
The tensors here are all covariant. These are necessary equalities for a local homothety with pullback metric $c^2\mathbf g$ and derivative $cL$, by the invariance of the connection under constant rescaling. We need only ten components of the first equality and ten of the second. Namely, take the full Weyl tensor and the covariant derivative in a fixed locally chosen unit timelike direction, contracted into the derivative slot. On the other side use the corresponding direction under $L$.

To verify the rank, vary at a point of the pair with no other point of the pair in its causal future. One exists by causality. Put the other point in $P$ and use §3 at degrees two and three. The plane curvatures span the ten-dimensional space of real Weyl tensors, even when the available null directions are restricted to an open set. Here are details. In the rest frame of a timelike vector the electric and magnetic tensors are symmetric trace-free spatial tensors determining the Weyl tensor. For the electric tensor use $W_{i0j0}$, and for the magnetic one use $\tfrac12\epsilon_i{}^{kl}W_{klj0}$ up to sign. The symmetries and vanishing traces give the assertion, since the purely spatial block is determined by its three-dimensional Ricci contraction. Substitution in the linearized curvature of (2) gives, up to an overall factor and choice of sign, the pair
$$
             \big(H,\ (n\times)H\big)
$$
for any spatial unit direction $n$ and any trace-free transverse $H$, where the cross product acts on the first index. This is independent of the original realization frame as in (7). The two opposite spatial directions in this rest frame separate the two blocks by adding and subtracting. The three axes and their transverse planes span each block, since rotation on the plane preserves and surjects on the two-dimensional polarization space. Real analyticity of the projection onto the transverse trace-free part as a function of $n$, and of the cross product, again gives the same span on every open set. Using both opposite directions in this **span verification** does not require both to be available in that frame in §2. For the contracted first derivative the extra factor $\ell(U)$, with $U$ timelike, is never zero. This again gives ten components, leaving the lower-order tensor unchanged in the limit.

The rank here is a rank in event, frame and data parameters together. One can define the equations locally using algebraic orthonormalizations in the chosen spacetime charts, with the Lorentz group matrix of $L$ as a label. At each zero of the full (9) the selected twenty equations have joint rank twenty by the preceding calculation and §5. If the comparison of configurations is changed, identify both events, the frames and the chosen timelike direction accordingly. For detail, one may fix the timelike direction by its components in the first chart frame. A varying comparison could then change this direction. Its contribution multiplies the difference of the **full** derivative tensors, zero at (9). Thus the rank of the selected equations at full matches is unchanged.

There are only $4+4+6+1=15$ physical variables. The proof in §6, now using local neighborhoods of the full matches and the selected twenty equations on each neighborhood, excludes all such pairs residually. For countability use the open domain of distinct physical events in the product of the two mass-shell parametrizations with Lorentz matrix and positive scale, with all components of the group allowed. Compact boxes contained in this domain for a given datum remain in it for nearby data. One can mark each frame by parallel transport of the initial frame along its timelike geodesic label, orthonormalizing at the initial event first. Different extra labels change only the Lorentz matrix parametrization of the possible matches. In a compact comparison use physical event charts and local orthonormalizations to count the rank and dimension just proved. The redundant label velocities impose no additional conditions for existence of some matching isometry and scale. This proves Theorem 2.

**Scope.** A nonidentity local homothety would move some point, so the conclusion also rules out a nonzero local homothetic vector field. In particular no open subset has a nonzero Killing field. This is a statement about the original full developments and uses no regularity at a singular endpoint. The finite count on geodesics cannot replace a quantitative lower bound on an integrated tidal flux. For example it supplies no lower bound on the values of a nonzero tidal form on the last part of an incomplete generator. Neither visibility of singularities nor the existence of a trapped surface in every enlarged singular footprint follows from these results.
