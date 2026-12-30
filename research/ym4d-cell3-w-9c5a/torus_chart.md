# A global small-action chart on growing Wilson four-tori

30 December 2026, w-9c5a. Proof for review. This gives a deterministic reduction to twelve harmonic coordinates and the remaining transverse variables on an ordinary periodic lattice. We also treat a single center twist for comparison. The input from the centered 81-shift map is its scale-independent, sign-compatible [classical energy bound](classical.md). The chart is for the original Wilson measure, with no modification of that measure.

## 1. Conventions and assertions

Take cubic side $n=R\,2^k$, with $R\ge8$ fixed, $V=n^4$, and $l=1+\log n$. The constants can depend on $R$. A bound denoted by $P_l$ is polynomial in $l$, with fixed exponents which can increase finitely often. Use counting norms, the unit three-sphere metric for SU(2), and
\[
                S(U)=\sum_p(1-s_p\operatorname{Re}U_p).
\]
For the ordinary torus all $s_p=1$. For the single twist $s_p=-1$ on the 12-plaquettes based at $x_1=x_2=n-1$, and $+1$ elsewhere. A site rotation acts by $U_{x\mu}\mapsto g_x U_{x\mu}g_{x+\mu}^{-1}$. The difference operator on vertex variables at a background $A$ will use $d_A\phi=\phi_x-\operatorname{Ad}_{A_{x\mu}}\phi_{x+\mu}$. Its sign is immaterial in the slice condition. The norm $\|\nabla z\|_2$ uses all ordinary nearest-neighbor differences of each component, with background transport in the twisted case.

**Ordinary coordinates.** Let $\epsilon_\mu=\pm1$ be four signs. Use them on their respective seams $x_\mu=n-1$, with signs one elsewhere, writing this flat sign field as $\epsilon_e$. Take $a=(a_\mu)\in(\mathbb R^3)^4$, $|a_\mu|<\pi/2+1/10$. Write
\[
   A_{x\mu}=\epsilon_{x\mu}\exp(a_\mu/n),\qquad
   U_{x\mu}=g_x\exp(z_{x\mu}) A_{x\mu}g_{x+\mu}^{-1},\qquad g_0=1,
 \tag{1}
\]
where each direction of $z$ has zero average and $d_1^*z=0$. Here $d_1$ is the ordinary gradient with the above sign. Write $\mathcal C$ for the matrices $a$ of rank at most one, the commuting tuples. Set
\[
    y_\mu=a_\mu\,\operatorname{sinc}(|a_\mu|/n),\qquad
    P(y)=2\sum_{\mu<\nu}|y_\mu\times y_\nu|^2,\qquad
    \operatorname{sinc}(x)=\sin(x)/x .
\]
Then $S(A)=P(y)$ exactly by the quaternion commutator formula.

**Twisted coordinates.** Use the same formula (1) for $U$ with a fixed $A$ equal to $\mathbf i,\mathbf j,\epsilon_3,\epsilon_4$ respectively on the four seams and to 1 off them. There is no $a$ variable. Take $d_A^* z=0$ and all site gauges, modulo $g\sim-g$. The adjoint transports are flat, with three scalar frequency shifts $\pi e_1,\pi e_2,\pi(e_1+e_2)$ divided by $n$. This follows from the diagonal signs of conjugation by $\mathbf i,\mathbf j$. The differences in the definition of $\nabla$ use this adjoint transport. In this case $S(A)=0$.

**Chart theorem.** The following statements hold with a sufficiently small inverse polynomial radius $\delta_0(l)$ and with constants uniform in the side.

1. For one fixed choice of seams the chart is injective and nonsingular on
\[
                     \operatorname{dist}(a,\mathcal C)+\|z\|_4
                                                \le \delta\le\delta_0(l).
 \tag{2}
\]
Omit the $a$ term for a twist. The twisted charts are disjoint. In the ordinary case the charts with $|a_\mu|<\pi/2-C\delta$ for all $\mu$ are disjoint for different signs. In all these assertions the gauges are as specified above.
2. Every field with $e=\sqrt{S(U)}$ below a sufficiently small inverse polynomial of $l$ is in at least one chart, with
\[
        \operatorname{dist}(a,\mathcal C)+\|z\|_4\le P_l\sqrt e,\qquad
           |a_\mu|\le\pi/2+P_l\sqrt e,\qquad
                      \|\nabla z\|_2\le C e .
 \tag{3}
\]
In the twisted case the fourth norm bound improves to $P_l e$.
3. In (2) the hard Hessian $H_a$ of $S$ in $z$ at zero satisfies $H_a\asymp\nabla^*\nabla$ on the slice. Moreover
\[
       S(U)=S(A)+\tfrac12 z^*H_a z+\mathcal R_a(z),\qquad
      |\mathcal R_a(z)|\le C P_l\|z\|_4\|\nabla z\|_2^2 .
 \tag{4}
\]
The Hessian of the remainder in the $\nabla$ norm is bounded by $P_l(\|\nabla z\|_2+\|\nabla z\|_2^2)$ on this domain.
4. Use ordinary Euclidean volume on the $a,z$ spaces and the product Riemannian volume on the indicated gauge variables. For the Jacobian $J(a,z)$ to the link Riemannian volume,
\[
                 |\log J(a,z)-\log J(a,0)|\le C\|z\|_2^2 .
 \tag{5}
\]
At a commuting $a^0_\mu=u\theta_\mu$, $|u|=1$, put $s(p)=4\sum_\mu\sin^2(p_\mu/2)$ and $p=2\pi j/n$ on the Fourier grid. Then
\[
 \frac{J(a^0,0)}{\sqrt{\det H_{a^0}}}
     =n^6\prod_\mu\operatorname{sinc}^2(\theta_\mu/n)
              \prod_{\substack{p\ne0\\q=0,2,-2}}
                                s(p+q\theta/n)^{-1}.
 \tag{6}
\]
For any $a$ as in (2), take a closest rank-one approximation $a^0$ by projecting the columns on a common color axis. The log of the left side of (6) changes by at most
\[
                  C n^2 |a-a^0|^2 \ \le\ C' n^2\sqrt{P(y)}
 \tag{7}
\]
in going from $a^0$ to $a$. For a twist (6) is replaced by
\[
 \frac{J(0)}{\sqrt{\det H}}=
          \prod_{p}\ \prod_{\theta\in\{\pi e_1,\pi e_2,\pi(e_1+e_2)\}}
                                                s(p+\theta/n)^{-1}.
 \tag{8}
\]
The gauge volumes to use with these formulas are $(2\pi^2)^{V-1}$ in (6) and $(2\pi^2)^V/2$ in (8), per seam choice. Probability Haar on the input links supplies $(2\pi^2)^{-4V}$.

A key point is that (7) costs $n^2$ times a **squared** displacement. A first-order error with coefficient equal to the whole volume would lose the range of the Gaussian integration.


## 2. Fourier and inverse function estimates

Here are the uniform estimates used for gauge selection. For zero-average scalar fields on the ordinary torus and for the shifted fields of the twisted case, we use
\[
          \|f\|_\infty\le C l\|\nabla f\|_4,\qquad
          \|f\|_4\le C l\|\nabla f\|_2,\qquad
          \|f\|_2\le Cn\|\nabla f\|_2 .
 \tag{9}
\]
For a rooted potential in the first inequality apply it after mean subtraction and use the value at the root. To verify (9), invert the gradient by its multiplier $h^*/s$ with $h_\mu=1-e^{ip_\mu}$, omitting zero, with the corresponding shifted version for a twist. The convolution kernel has $4/3$ norm at most $Cl$. Indeed localize frequency to smooth dyadic annuli of radii $b$ down to $1/n$. Derivatives of order $j$ of the localized symbol are bounded by $C_j b^{-1-j}$. Its Fourier kernel on the integer lattice is bounded by $C_M b^3(1+b|x|)^{-M}$ by integration by parts, and sampling periodizes with at most unit phases. Each annulus has bounded $4/3$ norm by this estimate. The finitely many innermost frequencies obey the same norm bound directly. Young's inequality gives the first two assertions, and the spectral gap gives the third. The same proof gives an $\ell^4\to\ell^4$ bound $Cl$ for any order-zero multiplier with derivative bounds $C_j b^{-j}$, by the kernel first norm on each annulus. All estimates work in flat adjoint frames on the cover. For signed shifts one may also use doubled periods.

Consider first a commuting $a^0$ in the ordinary angle box. The linearization of (1) in left tangent components uses
\[
      d_A\phi + L\,\alpha/n+w,\qquad
        L_\mu=\big(d\exp\big)_{a_\mu^0/n}\exp(-a_\mu^0/n),
 \tag{10}
\]
where $w$ belongs to the $z$ slice, $\alpha$ varies $a$ and $\phi$ is rooted. The second term denotes a directionwise constant link field. In a charged sector the first term on $p\ne0$ uses $h'=h(p+q\theta/n)$. We have
\[
     |h'|\le C|h|,\qquad
             \operatorname{Re}(h^*h')\ge c |h|^2 .
 \tag{11}
\]
For each nonzero component take $p_\mu\in[-\pi,\pi]$ with $|p_\mu|\ge2\pi/n$. The shift is at most $(\pi+1/5)/n$. The ratio of the two half-angle sines is positive and bounded below by an absolute constant and the phase difference is at most $(\pi+1/5)/(2n)$. The extra components at zero $p_\mu$ are controlled by the lowest nonzero frequency. This proves (11).

The nonzero modes of the potential are recovered by $h^*/(h^*h')$ and those of $w$ by the complementary projection. The multiplier for $\nabla\phi$ and the one for $w$ are of order zero as above, with the finitely many lowest frequencies estimated separately. Set the potential's additive constant to restore the root. Its contribution to the constant part of $d_A\phi$ is at most $C\|\phi\|_\infty/n$ per link. The remaining constant part determines $\alpha$ from $L$, whose singular values are 1 and the two copies of $\operatorname{sinc}(\theta_\mu/n)$ in each direction. This gives a linear inverse bounded by $P_l$ from the fourth norm on link variations to
\[
                   \|\nabla\phi\|_4+|\alpha|+\|w\|_4.
 \tag{12}
\]
A constant link field divided by $n$ has fourth norm equal to its unscaled Euclidean size. On the twist use the orthogonal covariant projection with no constant variables or root fixing. Its shifted gradient multipliers give the same result.

For explicit local invertibility take logarithms relative to the background and write $g=\exp\phi$. In these spaces the second derivative on a small inverse polynomial ball is bounded by $P_l$. To see why there is no volume loss, move the neighboring gauge exponent past $A$. The local expression involves
\[
           \exp\phi_x\,\exp z_e\,\exp(-\operatorname{Ad}_{A_e}\phi_{x+\mu})
\]
when $a$ is unchanged. It reduces to 1 if $z_e=0$ and the two gauge arguments agree. Use the first gauge argument and their transported difference as variables. In a derivative containing no differentiated difference or differentiated $z$, the coefficient still has a factor bounded by the size of the difference plus $|z_e|$. The undifferentiated or differentiated differences have fourth norm at most $P_l$ times the corresponding potential norm by (9) and $|A-\epsilon|\le C/n$ in the ordinary case. Any differentiation in $a$ contributes a factor $1/n$. All remaining factors are bounded in sup norm by (9) and (12). These facts give the second-derivative bound also for the relative logarithm. They apply with twisted transported differences directly.

Consequently around any such flat background the chart contains a link fourth-norm ball of inverse polynomial radius and has a unique inverse in a possibly larger inverse polynomial parameter ball. For example, with linear inverse bound $D$ and second-derivative bound $M$, use the iteration subtracting the linear inverse applied to the nonlinear error in a ball of radius $r$ with $D M r\le1/4$, for targets within $r/(2D)$. This proves local nonsingularity and uniqueness with polynomial constants and bounds the parameter displacement by twice the linear inverse bound times the target displacement.


## 3. Global uniqueness and coverage

We record why the local inverse suffices. For a full coordinate cycle the difference in holonomies caused by $z$ is bounded by the sum of the link perturbations on that cycle, by telescoping unit products. Averaging over parallel cycles bounds the mean difference by $n V^{-1}\sum_x|z_{x\mu}|\le\|z\|_4$. Real parts of holonomies are gauge invariant. Thus for two representations in (2) with different ordinary seam signs in direction $\mu$, the corresponding signed cosines differ by $O(\delta)$. In the inner angle box this is impossible for a large enough margin $C\delta$. The same test separates the signs in directions 3 and 4 for the twisted fields.

Within a fixed ordinary seam choice suppose two representations $(a,z)$, $(b,w)$ are related by the rooted gauge $v$. Replace $a,b$ by their commuting approximants $a^0,b^0$, each differing by at most $\delta$. As a quaternion-valued function the relative gauge then satisfies, with one of the two possible order conventions,
\[
   \left\|v_{x+\mu}-\exp(-b_\mu^0/n)\,v_x\,\exp(a_\mu^0/n)\right\|_4
                                                        \le C\delta .
 \tag{13}
\]
The two commuting families act by left and right multiplication. Their joint complex phases are sums of signed angles divided by $n$, with each numerator bounded by $\pi+1/5$. On nonzero modes recover $\nabla v$ from (13) by the order-zero multipliers $h(p)h(p+\omega/n)^*/s(p+\omega/n)$ for these shifts $\omega$, omitting zero. The same bounds as in (11) apply. Hence $\|\nabla v\|_4\le P_l\delta$ and $\|v-1\|_\infty\le P_l\delta$ by the root condition. Taking the constant component in (13), with mean $\bar v$, gives
\[
             n|\bar v-\exp(-b_\mu^0/n)\bar v\exp(a_\mu^0/n)|\le C\delta.
\]
Replacing $\bar v$ by 1 costs at most $C|\bar v-1|$ on the left, by subtraction of the identity map and the small angles divided by $n$. Thus $|a-b|\le P_l\delta$. Now $v$ has a rooted logarithm with gradient fourth norm bounded by $P_l\delta$. Both parameter tuples are in the uniqueness ball of Section 2 about the same commuting approximant, after removing one gauge. This proves injectivity for sufficiently small inverse polynomial $\delta_0$.

In the twisted case (13) becomes the smallness of the difference of $v$ transported by conjugation with the fixed background. Its imaginary vector satisfies the shifted version of (9), and its real part is nearly constant by the ordinary estimate. The unit norm therefore places $v$ within $P_l\delta$ of one of $1,-1$. After taking the allowed overall sign, apply the twisted local inverse. This proves uniqueness there. Local nonsingularity throughout the indicated charts follows by the same inverse estimates, composing with a fixed gauge.

Here is a construction proving coverage. Take $k$ dyadic steps using **only the directions of the centered means**, with the prescribed local sign corrections of the classical comparison in the twisted case. The cost $D$ at every transition is zero. By the lower bound there each level has total squared face chords at most $C e^2$. In particular each local mean has length at least $1-Ce^2$ by the path variance estimate, and its direction differs from the straight double by a bounded sum of neighboring face chords. These estimates hold also for the partial histories, so the construction is well defined inductively. The signs under blocking are again the same seam convention.

On the fixed side $R$ use an axial tree and the four based holonomies. In the tree frame the links are within $C_R e$ of the corresponding seam holonomies, identity on the interior, and these holonomies commute up to $C_R e$ with the prescribed sign for each pair. Indeed on the cut cube each comparison reduces to interchanging steps and erasing retracings, using a bounded number of faces depending on $R$. Order two different winding paths in opposite ways to obtain the signed commutator by filling the full coordinate rectangle. The single twist occurs once for the pair 12.

In the ordinary case the cross products of the four imaginary parts have size at most $C_R e$. If their largest length is at most $\sqrt e$, replace all holonomies by nearest signs. Otherwise project each imaginary part on the axis of the largest one, retain the real part and renormalize. The changes are $O_R(\sqrt e)$. Take nearest center signs and angles in $[-\pi/2,\pi/2]$ and distribute the commuting angles uniformly along each axis by a site gauge. This gives a field (1) with commuting $a^0$ within $C_R\sqrt e$ in fourth norm after gauge. For the twist the two almost anticommuting unit quaternions have real parts $O_R(e)$ and their axes are perpendicular up to $O_R(e)$. For example compare each with its negative conjugate by the other to bound its real part and then use the real part of their anticommutator. Orthonormalizing and using a common conjugation makes them $\mathbf i,\mathbf j$ to this accuracy. The two remaining holonomies commute approximately with both, so are $O_R(e)$ from signs. This gives the twisted background with error $C_R e$.

Lift this fixed flat comparison down the dyadic grids, dividing angles by the side and using the same seam holonomies for the twist. Use local frames of the flat adjoint transport. Write $b$ for the link logs relative to that comparison on a coarser grid. The finer tree gauges can be chosen so that the next logs $b'$ satisfy
\[
                   \|b'\|_4\le \|b\|_4+C(e+\|b\|_4^2).
 \tag{14}
\]
For detail use the half interpolation of Section 2 of [the residual coordinates](residual.md) in the local flat frames. At the fine site $2X+\sigma$, $\sigma_i\in\{0,1\}$, take half the coarse $\mu$ increment averaged over corners in each transverse direction with $\sigma_i=1$, using translates in the positive directions. Transport to the link base, keeping the same increment for the two successive half edges in a parallel frame. This definition agrees in overlapping frames, also for a twist, since the adjoint background is flat. It has fourth norm at most one as a map by the row sum $1/2$ and column sum 8. Straight doubles give the desired coarse links exactly. Its linear curl is the quarter transverse interpolation of the coarse curl and has second norm at most that of the input curl. The latter is bounded by $C(e+\|b\|_4^2)$ by expanding face products in the flat frames, so the predicted fine links have face chord second norm at most $C(e+\|b\|_4^2)$ too.

Prescribe these predicted links on the fine internal trees rooted at the retained sites, by a gauge fixing those sites. Each other edge dressed by the trees is compared with the identity path inside a block or a straight double for a crossing, using bounded local fillings. On a crossing the actual straight double differs from the desired coarse link by the local face chord sum above. In a twisted comparison use the same filling signs for both fields. By bounded overlap the second norm of the actual minus predicted link differences is at most $C(e+\|b\|_4^2)$. The predicted and hence actual logs are in a fixed small ball, so this estimate carries over to their log differences. Its fourth norm is no larger than its second norm. This proves (14).

Starting at $O_R(\sqrt e)$, the recurrence stays at $O_R(\sqrt e)$ if $(k+1)\sqrt e$ is sufficiently small, by direct summation with twice the starting bound enlarged by a fixed constant. Starting at $O_R(e)$ in the twist gives $O_R((1+k)e)$ under the same restriction. At the fine side apply the local inverse of Section 2. An overall gauge at the root can be removed in the ordinary case by conjugating $a,z$ and the reference axis together, preserving the slice and all norms. We obtain the chart and fourth-norm claims of (3). The last estimate there follows from (4), proved next.


## 4. Hard Hessian and nonlinear remainder

Use the plaquette function $F_p=s_p U_p-1$ at $g=1$ so that $S=\|F\|_2^2/2$. With a constant $a$ the seam signs cancel and translation invariance makes every first derivative of $S$ vanish on the mean-free slice at $z=0$. The twist is stationary by flatness. At a commuting $a^0$ the hard Hessian is the square of the covariant curl. On $h(p)^\perp$ in a charged sector this is the restriction of
\[
                         s(p+q\theta/n) I-h'h'^* .
\]
The lower and upper bounds relative to $s(p)$ follow from (11), since the orthogonal projection from $h^\perp$ onto $(h')^\perp$ has smallest singular value $|h^*h'|/(|h||h'|)$. For a twist the projection is already orthogonal to the shifted gradient.

In the ordinary chart $S''(A)$ in left link coordinates has a Hermitian Fourier symbol at any constant $a$. Let $H_a(p)$ denote its restriction to $h^\perp$ including the three colors. For $p\ne0$ and unit parameter variations we have
\[
 \|\partial_a H_a(p)\|\le C (|h|/n+1/n^2),\qquad
 \|\partial_a^2 H_a(p)\|\le C/n^2 .
 \tag{15}
\]
Indeed the differential of $F$ is a fixed stencil equal to ordinary curl at zero angles, so its symbol is $O(|h|+1/n)$ and its first two parameter derivatives are $O(1/n)$ and $O(1/n^2)$. The remaining Hessian term pairs $F(A)$ with the second link derivative. The constant plaquette and its first two parameter derivatives differ from the identity and its derivatives by $O(1/n^2)$ by the commutator formula. All link derivatives here are bounded local maps. This proves (15), and since $|h|\ge c/n$ it proves uniform ellipticity along the whole segment from the approximant in (2).

For the nonlinear bound, write $F(z)=F(0)+F'(0)z+L_2(z)$ in this chart. The first derivative has second norm at most $C\|\nabla z\|_2$ by the same symbol estimate and (9), including the twisted curl version. Bounded local derivatives give $\|L_2(z)\|_2\le C\|z\|_4^2$ and the remainder after its quadratic term has second norm at most $C\|z\|_\infty\|z\|_4^2$. Also $\|F(0)\|_2$ is bounded independently of side. Pairing these terms in the square gives (4) by (9). For the Hessian bound one uses the first variation of $L_2$ bounded by $C\|z\|_4\|w\|_4$, the second by $C\|w\|_4^2$, and the difference of the second from its value at zero by $C\|z\|_\infty\|w\|_4^2$. These follow by the same local Taylor estimates and Hölder. Thus in (2), for sufficiently small inverse polynomial $\delta_0$, the hard action above $S(A)$ is bounded below by $c\|\nabla z\|_2^2$. This completes (3).

## 5. Absolute Jacobian and the two cancellations

In the ordinary chart replace the rooted gauge columns in the differential at $g=1$ by the mean-free columns. A constant infinitesimal rotation is exactly a tangent of the other variables, by rotating $a$ and $z$ simultaneously, so the only factor to include is the determinant of orthogonal mean subtraction on rooted site variables. It is $V^{-3/2}$, since in one color the unit constant vector has root component $V^{-1/2}$. This remains true when $z$ is nonzero. In the twist use the full gauge columns. Left or right group translations reduce the general derivative to this calculation.

At $z=0$, (10) now splits into the mean-free modes and the constant block. The latter has determinant $n^{12}\prod_\mu\operatorname{sinc}^2(|a_\mu|/n)$ using $\sqrt V/n=n$. On each nonzero momentum at commuting $a^0$ the gauge column is $h'$ and the three orthonormal hard columns span $h^\perp$. This gives volume $|h'|$ times the absolute determinant of projection from $h^\perp$ to $(h')^\perp$. The hard Gaussian Hessian square root determinant gives $|h'|^3$ times the same projection determinant. Thus their ratio is $s(p+q\theta/n)^{-1}$. The conjugate sectors combined give the real determinant, with each real eigenvalue counted once. Multiplying by the constant and root factors proves (6). The twisted case has no harmonic or root block and uses the shifted transverse projections directly, giving (8). The only gauge redundancy is the common sign as shown in Section 3.

For general $a$ as in (2), the nonzero momentum gauge and hard column matrix stays uniformly invertible after dividing its gauge columns by $|h|$. Its first two parameter derivatives then have size at most $C/(n |h|)$ and $C/(n^2|h|)$. Use the matrix log determinant differentiation rule, (15) and ellipticity. The second derivative of the log of the quotient in (6), on each nonzero momentum with all colors, has size at most $C/(n^2 |h|^2)$. Its sum is at most $C n^2$ by the four-dimensional shell count. The harmonic sinc factors have bounded second derivatives as well. There is no linear term along $a-a^0$: conjugation by a half-turn around the common color axis fixes $a^0$ and negates this displacement, and the absolute determinants are invariant. Finally for singular values $\sigma_1\ge\sigma_2\ge\sigma_3$ of $a$, $|a-a^0|^2=\sigma_2^2+\sigma_3^2$ and $P(a)=2\sum_{i<j}\sigma_i^2\sigma_j^2\ge c|a-a^0|^4$. Changing each column by its bounded positive sinc multiplier preserves this inequality up to an absolute constant, by the cross product formula. This proves (7).

For (5) let $M(z)$ be the differential matrix including the orthonormal slice basis and the gauge columns just described, expressed by left trivialization of each link. Suppress the constant root factor. Let $M_0=M(0)$. The variation before multiplication by $M_0^{-1}$ involves at link $e$ only the neighboring gauge value, that link's hard variation and its constant angular variation divided by $n$. Indeed the columns are
\[
 \phi_x-\operatorname{Ad}_{\exp z_e A_e}\phi_{x+\mu},\qquad
       \operatorname{Ad}_{\exp z_e} L_\mu\,\alpha_\mu/n,\qquad
                        (d\exp)_{z_e}[w_e]\exp(-z_e).
 \tag{16}
\]
Omit the middle term for a twist. The coefficients of their differences from zero-field columns are $O(|z_e|)$ and the remainders after the linear terms are $O(|z_e|^2)$.

After applying $M_0^{-1}$ to arbitrary link data the indicated local inputs have Euclidean row norms bounded by $C$. For the gauge value this follows from the diagonal of the inverse Laplacian bound $C V^{-1}\sum_{p\ne0}|h|^{-2}\le C$ and the normalized inverse estimates above, with shifted frequencies for a twist. Hard rows and the constant block have bounded norm directly. The gauge output has fourth norm at most $P_l$ times the second norm of the data by (9) and the gradient inverse estimate. The hard and constant outputs as link fields obey this too. Thus
\[
 E=(M(z)-M_0)M_0^{-1},\qquad
       \|E\|_{\rm HS}^2\le C\|z\|_2^2,\qquad
                        \|E\|_{\rm op}\le P_l\|z\|_4\le 1/2.
\]
The contribution of the quadratic and higher parts of (16) to $\operatorname{Tr} E$ is at most $C\sum_e |z_e|^2$ by the row bound. The linear trace vanishes. In the ordinary chart it is a translation-invariant linear functional on mean-free data, since the central signs drop out of (16). For the twist, the two common adjoint rotations by $\mathbf i,\mathbf j$ commute with all adjoint seam transports and preserve the slice. They have no joint invariant color vector. Equivariance of (16) under them kills that trace. The series for $\log\det(I+E)$ above first order is bounded by $C\|E\|_{\rm HS}^2$, proving (5).

## 6. Tests and limitations

`torus_chart_checks.py` compares the rooted Jacobian and Gaussian quotient with direct real matrices on a small periodic grid and all four twisted representatives. Using an orthonormal mean-free gauge basis without the root factor gives a measured log error $4.15888308$ on 16 sites, exactly $\tfrac32\log 16$. Away from a flat it checks the root correction and the quadratic order in (5). Other checks verify the sine-coordinate energy of noncommuting constants, stationarity in the hard variables and the shifted angle bounds. Allowing an entire adjoint period instead of choosing the center signs makes a nonzero momentum into a zero one. The separate small-grid computations test finite matrix identities, not the coverage theorem at the smallest size.

The fixed-volume toron calculation of w-7d21, *The untwisted torus, I. Absolute coefficient and finite part of the logarithmic valley* (28 December), gives the absolute factors in its fixed-volume setting. The purpose of the chart above is to control the shrinking spectral gap and the Jacobians uniformly as $n$ grows. Its smallness condition concerns the **whole torus action**. It cannot be applied to typical fields on the physical sequence $n$ exponential in $B$.
