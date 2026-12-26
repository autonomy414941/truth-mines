# Oblique incoming boundaries in the four-dimensional vacuum exterior

**Paper theorem for audit.** We construct nonspherical domains for the quantifier in [Christodoulou A26](https://www.math.tecnico.ulisboa.pt/~jnatar/nonarxivpapers/Christodoulou.pdf). We first prove the part up to and including the crossing **without any interior assumption**. The construction prescribes a generally order-one obliquity at infinity. In particular the rays to be controlled have both optical coordinates varying. Bounds on the curvature on just the original incoming rays do not by themselves give this result.

## 1. Statement

Take smooth complete vacuum initial data on $\mathbb R^3$, with one end in Cartesian coordinates satisfying
$$
     g-I=O_8(|x|^{-\lambda}),\qquad k=O_7(|x|^{-1-\lambda}),
                         \qquad \lambda>1/2 ,
$$
with the usual extra power per indicated derivative. Work in the actual smooth maximal globally hyperbolic development. Use the known exterior of ExteriorDelay.md §2 from [Shen, arXiv:2405.00735v2, Theorem 3.3](https://arxiv.org/abs/2405.00735v2), with the checks of IntegrableExterior.md §1.1. The marking is
$$
 \begin{gathered}
    u|_\Sigma=-w,\quad v|_\Sigma=w,\quad e_3=-2\nabla v,\quad
    e_4=-2\Omega^2\nabla u,\quad T_o=e_4+e_3/4,\quad G_o=G_{T_o},\\
             G_T=\mathbf g+2T^\flat\otimes T^\flat .
 \end{gathered}
$$
Here $w$ is the initial area radius of coordinate spheres, $\mathbf g(e_3,e_4)=-2$, and $C_0=\{u=-w_b\}$ is the complete outgoing boundary from a sufficiently large fixed such sphere with a margin in the known exterior. Denote the closed inner ball by $\overline B_0$. We use the angular marking $\Theta$ given by the initial coordinate angles transported on the $e_3$ rays, including on $C_0$.

On the standard unit sphere with metric $\sigma$, take any fixed smooth function
$$
     H>0,\qquad D^2H+H\sigma>0.
$$
With gradients represented as Euclidean tangent vectors, put
$$
 \begin{gathered}
  z(n)=H(n)n+DH(n),\qquad x(n)=2z(n)/|z(n)|^2,\qquad
                 F(n)=1/H(n),\\
  P_H(n)=\frac{2}{1+|D\log H(n)|^2},\qquad n\in S^2.
 \end{gathered}                                                     \tag{1}
$$
Let $B_R$ be the bounded side of the initial rim $R x(n)$, using **coordinate** dilation on the end. It exhausts the initial space. Normalize its future inward null normals by $K=T_\Sigma-N_{\partial B_R}$ at the rim and use affine transport. Write $\ell$ for affine parameter from the rim until explicitly reset.

**Theorem.** For every such $H$, for all sufficiently large $R$, the following hold.

1. All the normals generate the actual future dependence boundary to and through their unique crossings $q_R(n)$ of $C_0$. At the crossings, uniformly on the sphere,
$$
 \begin{aligned}
   \ell/R&=F(n)+o(1),&\quad v/R&=2F(n)+o(1),&
                            \Theta&=n+o(1),\\
   -\mathbf g(K,T_o)&=1+o(1),& -2\mathbf g(K,e_4)&=P_H(n)+o(1).
 \end{aligned}                                                       \tag{2}
$$
The crossing set is a smooth cut meeting every outgoing generator once. In the incoming marking it is a graph $v=G_R(\Theta)$ with $|DG_R|\le C_H R$.
2. The cut metric pulled back to $n$ is uniformly comparable to $R^2\sigma$. For any sufficiently small fixed $\xi>0$ with the exterior taken sufficiently far out,
$$
       |\nabla_Y K|_{G_o}+|\nabla_Y e_4|_{G_o}
                  \le C_H R^{-1+\xi}|Y|_{\rm cut}                  \tag{3}
$$
for cut tangents. The screen second form $C_K$ is $O_H(R^{-1+\xi})$ also throughout the last fixed affine intervals before crossing. On physical label disks in $R^2\sigma$ of radius at most one,
$$
    \operatorname{osc}_{B_r} \operatorname{tr} C_K
                      \le \exp(C_H R^\xi)\, r^{1/2}                 \tag{4}
$$
at the crossings. The very weak modulus (4) is for use at extremely small radii. Its coefficient is allowed to grow.
3. In (2) the statements on positions, energies and incidence have a uniform single-ray version. Start at $x_0$ on the initial end with $c R\le |x_0|\le C R$, in any future null direction $K$ of initial energy one. Suppose the ray reaches $C_0$ with $v\le C'R$. Then the crossing energy is $1+o(1)$ and $-2\mathbf g(K,e_4)\ge c'>0$, with constants independent of the initial shape.

All comparisons for fixed $H$ may depend on its whole geometry. The order of limits matters in applying this result to A26.

## 2. The flat geometry of the rim

By strict positivity, $z$ is the Gauss parametrization of a smooth strictly convex surface enclosing zero. For a direct check, for any unit-speed great circle from $n$ subtract $z(n)\cdot n'$ from $H(n')$ along the circle. The difference and its first derivative start at zero, and its second derivative plus itself is strictly positive. The sine kernel makes it strictly positive through distance $\pi$. Thus
$$
                  z(n)\cdot n'<H(n')\qquad(n'\ne n).
$$
The differential of $z$ on the tangent plane is $D^2H+H\sigma$. Radial projection of $z$ is a local diffeomorphism since $z\cdot n=H>0$, hence is a diffeomorphism by compactness and simple connectivity. The same holds for $x$, proving the initial domain assertions.

Work in flat coordinates at scale one and set
$$
               m(n)=n-x(n)/F(n),\qquad |m(n)|=1 .
$$
The ball centered at $F(n)n$ with radius $F(n)$ is inside the closed model domain, with just one contact $x(n)$. Indeed
$$
 |x(n')-F(n)n|^2-F(n)^2
       =\frac{4F(n)}{|z(n')|^2}\,[H(n)-z(n')\cdot n].
$$
It is nonnegative with equality only at $n'=n$. The open ball meets the interior near zero. At equality the Hessian on the right is a strictly positive multiple of $D^2H+H\sigma$, since $dz$ takes values tangent to the sphere. The vector $m$ is therefore the inward normal. For $0<t\le F(n)$ the ball of center $x(n)+tm(n)$ and radius $t$ is nested in this ball with the same contact. Its squared distance test has positive Hessian too, by linear interpolation in $t$ with the one at $t=0$. The flat normal map
$$
                     (t,n)\longmapsto (t,x(n)+tm(n))
$$
is one-to-one and immersive on this whole compact region. In fact the angular derivative paired against $dx$ equals half this Hessian, by differentiating $m\cdot dx=0$.

The final point is on $t=|x|$. The derivative of $t-|x|$ along the ray there is $1-m\cdot n=P_H(n)$, bounded away from zero. Along each preceding segment the derivative is at least this large since distance to zero is convex. In particular all the spatial positions on the compact region stay a positive distance from zero. In flat optical coordinates $u=t-|x|$, $v=t+|x|$, the frame used in (2) has $T_o=\partial_t$ and $e_4=(\partial_t+\partial_r)/2$. This explains both factors in (2).

## 3. A curvature bound along varying optical directions

Here is the estimate used near the crossing. Use $y=-u$, $v\asymp R$, and $w_b\le y\le\epsilon R$ with $\epsilon$ sufficiently small compared with the lower comparison for $v/R$. In this section small auxiliary losses in Shen can be taken much smaller than $\xi$. The known bounds include
$$
 \begin{gathered}
  (2\Omega)^{\pm1}\le C,\qquad
     |\nabla e_i|_{G_o}\le C R^{-1}(R/y)^\xi\quad(i=3,4),\\
     |d_S\Theta|\le C/R,\quad |e_4\Theta|\le C R^{-1-\nu}
                       \quad\text{for some }\nu>0 .                 \tag{5}
 \end{gathered}
$$
Use ExteriorDelay.md §2 and the proof of DurationProfiles.md §2 up to any intermediate sphere. In $\Theta$ the section metric is comparable to $R^2\sigma$. The fields $\Omega^2 e_3$ and $e_4$ differentiate $u$ and $v$ respectively to one, with the other optical derivative zero. At fixed $\Theta$, $\partial_u=\Omega^2 e_3$ and $\partial_v$ differs from $e_4$ by an angular vector of bounded physical norm.

Use $\alpha,\underline\alpha$ for the two extreme Weyl components using two $e_4$, respectively two $e_3$ slots, and $\Psi$ for all the middle components. For a dyadic interval $Y\le y\le2Y$ one has
$$
 \begin{aligned}
 \|\sup_{v,\Theta}|\underline\alpha|\|_{L^2_y}
           &\le C R^{-1}Y^{-1/2}(R/Y)^\xi,\\
 \|\sup_{y,\Theta}|\alpha|\|_{L^2_v}
           &\le C R^{-3/2}(R/Y)^\xi,\\
 |\Psi|   &\le C R^{-2}(R/Y)^{1/2+\xi}.                           \tag{6}
 \end{aligned}
$$
The ranges of $v$ here are fixed multiples of $R$ within the stated rectangle. At a truncated dyadic endpoint use a full comparable interval inside the known region. We give details since simply exchanging an integral and a supremum in a flux estimate would be invalid.

Write $H^2_S$ for the sum of the normalized angular $L^2$ norms through two $R\mathcal D$ derivatives. With an auxiliary $0<\delta\ll\xi$, the incoming and outgoing flux estimates of Shen §§3.1.2, 3.2 give
$$
 \begin{aligned}
 \sup_v\|\underline\alpha\|_{L^2_y H^2_S}
           &\le C R^{-1}Y^{-1/2}(R/Y)^{2\delta},\\
 \sup_v\|\underline\beta\|_{L^2_y H^2_S}
           &\le C R^{-3/2}(R/Y)^\delta,\\
 \sup_y\|(\alpha,\beta)\|_{L^2_v H^2_S}
           &\le C R^{-3/2}(R/Y)^\delta .
 \end{aligned}                                                       \tag{7}
$$
Here $\beta$ denotes the outgoing curvature one-form. The area-to-normalized conversion costs $C/R$, and the $u$ endpoint of the incoming flux is $-Y$ as in SquareRootCollar.md §2. The pointwise middle bound follows from Shen Definition 3.1 and the $O_1,O_2$ norms of §3.1.3 by angular $W^{1,4}$ embedding. The extra half power allows the worst group containing $r\underline\beta$ with $r$ the section radius. Undoing the scalar renormalizations adds products bounded by (5). Both the exponent in (5) and the loss after the half power can be taken smaller than $\xi/10$ in proving (6).


We use a scalar inequality on a fixed three-dimensional cylinder of parameters $(s,\theta)$, with one longitudinal coordinate and two angular coordinates. For any fixed $p>4$,
$$
 \|f\|_\infty\le C_p\|(f,\partial_s f,\partial_\theta f)\|_{L^2_sL^p_\theta}.
                                                                    \tag{8}
$$
For example extend by reflection and cutoff and use the gradient potential with kernel bounded by $C|x|^{-2}$. Its local $L^2_s L^{p/(p-1)}_\theta$ norm is finite since the angular norm near $s=0$ costs at most $C|s|^{-2/p}$. Use a finite covering and the same argument up to the ends. On sections $H^2_S$ bounds the normalized $L^p$ norms of the tensor and its scaled first derivative by scalar Sobolev applied also to the norm of the latter. Only first-order comparisons of the angular charts are used.

For the first line of (6) apply (8) at each $y$ to $|\underline\alpha|$ with $s=v/R$, then take $L^2_y$. Norms at zero can be regularized throughout. The angular and shift terms are bounded by (7). By the last Bianchi equation of Shen Proposition 2.13, the other derivative is bounded by
$$
 R|\nabla_4\underline\alpha|
    \le C R|\mathcal D\underline\beta|+
             C(R/Y)^{\xi/10}(|\underline\alpha|+|\Psi|).
$$
Here and below use the projected metric connection. The contribution from the pointwise middle bound in the mixed norm is at most $C\sqrt Y R^{-2}(R/Y)^{1/2+\xi/5}$, within the desired bound. All $L^2_y,L^2_s$ integrations commute. This gives the first line. For the second line use (8) at each $v$ on $|\alpha|$ with $s=y/Y$, using
$$
    Y|\nabla_3\alpha|
       \le C Y|\mathcal D\beta|+
           C(Y/R)(R/Y)^{\xi/10}(|\alpha|+|\Psi|).
$$
This is the first equation in the same proposition, with a bounded multiplier $\Omega^2$ for $\partial_u$. The middle bound now costs at most $C\sqrt R R^{-2}(Y/R)(R/Y)^{1/2+\xi/5}$. Again use (7), which suffices for all first derivatives. This proves (6).

Let $K$ be a future null velocity of bounded $G_o$ norm on this rectangle, parametrized by $l$, with $du/dl\ge c>0$. Then on any segment there,
$$
 \begin{aligned}
 \int |\mathbf R(K,\cdot,\cdot,\cdot)|_{G_o}\,dl
        &\le C R^{-1+\xi},\\
 \int y\,|\mathbf R(K,\cdot,\cdot,\cdot)|_{G_o}\,dl
        &\le C\epsilon^{1-\xi}.                                   \tag{9}
 \end{aligned}
$$
Indeed $v'=dv/dl\ge0$ is the $e_4$ coefficient of $K$ and nullity gives an angular component bounded by $C\sqrt{v'}$. In the part of the curvature supported on $\alpha$, the first pair must have one $e_4$ and one angular slot. Contraction with $K$ thus costs at most $C\sqrt{v'}|\alpha|$. On each dyadic interval its integral is bounded by
$$
   C\sqrt Y\left(\int |\alpha|^2 v'\,dl\right)^{1/2}
                    \le C\sqrt Y R^{-3/2}(R/Y)^\xi .
$$
The other extreme costs at most $C R^{-1}(R/Y)^\xi$ by the first line of (6) and Cauchy–Schwarz in $y$. The middle components cost at most $C YR^{-2}(R/Y)^{1/2+\xi}$. Summing these geometric bounds with factors one and $2Y$ proves (9). No lower bound on $v'$ has been used.

## 4. Reaching the true crossing

On compact scaled optical regions
$$
      -u/R\ge\epsilon,\qquad v/R\le C,\qquad u+v\ge0,
$$
for fixed $\epsilon>0$, the geometry tends to Minkowski in smooth charts through at least three derivatives, with the corresponding optical fields converging through first derivatives. Here and in this proof, convergence of higher derivatives is used only to available finite order. One way to see the statement is to use compact Cauchy stability in wave coordinates on an annulus at scale $R$. The flat past of this region stays between radii $\epsilon$ and $C$ in the initial slice. Use a margin on both sides and a finite cover or extend the scaled wave data by cutoff on the larger annulus. The free wave-coordinate data for lapse and shift can be one and zero initially, and the remaining initial derivatives are fixed by the gauge. The extended reduced wave problem is a small $H^8\times H^7$ perturbation on a fixed finite time interval. The part with past inside the smaller data region solves the vacuum equations by gauge propagation and lies in the given development by domain uniqueness. Null geodesic dependence and the nonsingular flat optical maps on the region with margin give the claimed optical comparisons there, including in $(u/R,v/R,\Theta)$. The matching optical sheets are unique from the initial angles and normal velocities. This also shows that the angular metric in $\Theta$ on $C_0$ satisfies
$$
                 4 v^{-2}\gamma\longrightarrow\sigma
                       \quad\text{uniformly as } v\to\infty .       \tag{10}
$$
Indeed at $u=-\epsilon v$ the rescaled limit is $(1+\epsilon)^2\sigma$. Integrate the incoming form in (5) along fixed $\Theta$ from there, with logarithmic cost $C\epsilon^{1-\xi}$, and let $\epsilon$ decrease.

For the shape (1), take $\epsilon$ below a sufficiently small fixed constant depending on $H$. Through $u=-\epsilon R$ the scaled normals are close in $C^1$ to the flat family of §2 by this convergence. They are embedded there. For example, the flat maps extend as immersions over a margin past these compact parameter regions. Uniform local injectivity follows in projection from the $C^1$ comparison and distinct parameters separated by a fixed distance cannot have converging images in common by compactness. All rays start on the original smooth rim. The compact-slab last-point argument below identifies their boundary property.

On the remaining layer assume as a bootstrap that the energy $-\mathbf g(K,T_o)$ stays between $1/2$ and $2$, the incidence $-2\mathbf g(K,e_4)$ exceeds half a fixed positive lower bound from §2, and $v/R$ stays in a fixed enlarged compact subinterval of $(0,\infty)$. Then $du/d\ell$ is bounded above and below by positive constants since it equals $-\mathbf g(K,e_4)/(2\Omega^2)$. Thus the layer costs $O(\epsilon R)$ in parameter. Changes in energy and incidence cost $O(\epsilon^{1-\xi})$ by (5) and parallelism of $K$. The changes of $v/R$ and $\Theta$ are $O(\epsilon)$. Taking $\epsilon$ small, then $R$ large closes this bootstrap through the crossing by smooth continuation in finite optical triangles. The constants in the bootstrap are independent of small $\epsilon$. Letting it tend to zero proves (2).

The single-ray assertion follows by the same argument. To check uniform transversality, suppose $x_0/R\to X\ne0$ and the initial spatial direction tends to $m$. For each small fixed $\epsilon$, existence through $u=-\epsilon R$ with $v\le C'R$ gives a point on the limiting flat ray with $t-|X+tm|=-\epsilon$ and bounded $t$. In applying compact convergence the flat ray must reach this level within the time bound, by taking subsequences of first hits in the larger compact optical region and using smooth geodesic convergence there. As $\epsilon\downarrow0$ this implies
$$
       |X+tm|=t,\quad 0<t\le C'/2,\qquad
       1-m\cdot(X+tm)/t=|X|^2/(2t^2)>0 .
$$
The intersection is unique since $|X|^2+2tX\cdot m=0$. This gives a uniform lower bound, and the same bootstrap yields (2) with this limiting $t$, direction $(X+tm)/t$ and incidence. This proof also applies to initial directions without a prescribed smooth family.

For the Jacobi argument use parallel frames of bounded boost from entry to the layer, by (5). For initial variations of size one on the unit parameter sphere take the connecting fields $J$ at fixed affine parameter. At entry $|J|\le C R$, $|\nabla_KJ|\le C$, and $\mathbf g(J,J)\ge c R^2$, uniformly in small fixed $\epsilon$ for sufficiently large $R$. Indeed the first two bounds follow from the flat immersion and convergence, and the last bound holds on the entire flat family by §2. Pairing with $K$ gives zero. From the integral Jacobi equation in these frames,
$$
 \sup |J-J_{\rm entry}|\le C\epsilon R+
             C\epsilon^{1-\xi}\sup |J|,\qquad
             \sup|\nabla_K J|\le C+C R^{-1+\xi}\sup|J|.
$$
For the first inequality the time remaining from each integrand is at most $Cy$, so use the second bound of (9). This proves the same two-sided metric comparison throughout, and $|\nabla_KJ|\le C R^\xi$. To vary the parameter at fixed $u$ add a multiple of $K$ to $J$. Its coefficient is $O(R)$ by transversality, the squared length is unchanged, and $\nabla_J K$ is unchanged. This proves (3) and the second form bounds. It also gives $|d_n v|\le C R$ in each such section.

At each fixed $u$ in the layer the angular projection by $\Theta$ of the varied rays has inverse differential bounded uniformly. The variation has angular physical length at least $cR$ since $du=0$, and its $e_4$ component contributes only $O(R^{-\nu})$ in $\Theta$ by (5). Its differential is bounded from above as well. This is a local diffeomorphism of spheres, hence a diffeomorphism. Thus there are no intersections here either. At the crossing projection along the actual $e_4$ generators onto their quotient is also a local diffeomorphism by the positive cut metric, hence a diffeomorphism. We obtain the graph and gradient bound in assertion 1.

For the boundary identification one can use the first and last point argument of ExteriorDelay.md §8. On the future side the frontier is that of the future of the initial complement. All first arrivals come along these normals by closed causal relation, compact initial shadows and first variation, including for a nonspherical smooth rim. They start as unique generators in a neighborhood of the rim. A competitor at or before the crossing must lie entirely on the known side by past saturation, and must be among the preceding rays by monotonicity of $u$ there. At a crossing a second ray cannot have crossed earlier and run along $C_0$, by transversality. Until the layer monotonicity excludes any arrival already in the layer. This gives uniqueness. A regular unique arrival on the frontier cannot be last. Nearby frontier arrivals lie on the same immersed branch by compactness of the causal slab from the rim to a common slightly later point. In a smooth temporal function the causal velocities divided by time speed are bounded there, and integration of the logarithmic energy bound controls the time speeds and reciprocals in the original normalization. A subsequence escaping the local branch would yield a second normal or contradict smooth geodesic dependence. Both the frontier and the branch are graphs along timelike lines, so the inclusion gives local equality. This proves the boundary property through the crossing. There is no second crossing by achronality of $C_0$ and the timelike shortcut at a transverse corner.


## 5. The initial trace for a subsequent optical evolution

Here we supply (4) without differentiating (9) transversely. Constants in exponentials can change. On the known side the function $f=u+v$ has uniform temporal margin in $G_o$, and
$$
                         |\nabla df|_{G_o}\le C .                    \tag{11}
$$
Only a transverse derivative of $\log\Omega$ requires checking. Put $X=\Omega^2 e_3$, $U=\log\Omega$. Then
$$
             e_4(XU)=-X\omega+[e_4,X]U .
$$
The bracket is angular, bounded by $C v^{-1}(v/y)^\xi$ as in (5), and the angular derivative satisfies the same bound. The $X\omega$ term is bounded by $C v^{-2}(v/y)^{3\xi}$ by the last equation in Shen (2.20), the scalar $\check\rho$ estimate in ExteriorDelay.md §2 and the bounded lapse. This is integrable on outgoing rays with $y$ fixed. The initial value of $XU$ is bounded by the initial jets or by the derivative tangent to the initial surface and $e_4U=-\omega$. This proves (11).

On $v\asymp R$ along the family including the crossings, with a fixed small margin, we have the following estimates on unit spatial patches of $f$ levels,
$$
             \sup |W|_{G_o}+\|\nabla W\|_{L^6}
                             \le M_0=\exp(C R^\xi).                 \tag{12}
$$
Use the known exterior extended by a fixed amount in $u$ past $C_0$ by choosing its initial inner sphere a little smaller from the start. Apply ObserverEnergy.md to $f\ge0$ with observer $T_o$, length function $(1+f)^{1-\xi}$, and a cutoff the product of two nonincreasing smooth functions of $u,v$. It equals one for $u\le-w_b+c$ and $v\le C_1 R$, and vanishes by $u=-w_b+2c$ or $v=2C_1 R$, with $c>0$ fixed sufficiently small and $C_1$ large. The cutoff is nonincreasing on future causal curves with bounded derivative. Its support above the initial surface is relatively compact, its volume and bottom terms at most polynomial by the optical volume formula and the initial jets. The observer derivative has the required decay by (5) with $R$ replaced by $v$ and $v\ge f$, and the integral in the exponential is $O(1+R^\xi)$. The parameter $D$ in that lemma is polynomial. The spatial patches of $f$ levels in $(v,R\Theta)$, using local coordinates on the sphere, are uniformly comparable to Euclidean by (5), the bounded lapse and temporal margin. Thus §4 of that note gives (12), also by passage to endpoint levels. This reasoning bounds spacetime covariant derivatives in the $L^6$ term.

Choose local smooth parallel frames along the rays from the rim, starting with bounded components and derivatives on unit physical label disks. Their boosts are bounded uniformly by (5) on the layer and compact convergence earlier. At fixed $f$ the connecting fields from a unit physical variation have bounded norm, since the fixed-affine fields do and the adjustment costs a bounded multiple by temporal transversality. In particular $f$ at crossing is Lipschitz in these labels with bounded constant. The covariant derivative of the parallel frame along these variations is bounded by $M_0^2$ after enlarging its constant. Indeed commute the derivative through the parallel equation in $f$, use (12) and integrate over $O(R)$ time. Also $Kf$ is uniformly positive and bounded and has bounded variation derivative on the same label disks by (11) and the Jacobi velocity bounds of §4.

For labels in a disk of radius $r\le1$, compare first up to the least crossing value of $f$ in the closed disk. At common $f$, any two points of the family in this disk are joined on the level by an image path of length $O(r)$. We claim that the components of $W$ in the ray frames differ there by at most $C M_0^C r^{1/2}$. It suffices to treat small fixed $r$. In a unit comparison chart on this level choose a Lorentz frame by parallel transport on coordinate radial segments from its center. Boost is bounded by the observer derivative. The frame has covariant derivative along the chart bounded by $C M_0$, by the parallel transport commutator, since the radial variation fields have bounded norms. Components of $W$ in it have spatial $W^{1,6}$ norm bounded by $C M_0^2$ by (12), and hence the claimed modulus by three-dimensional Morrey. The transformation to the ray frames varies by $O(M_0^2 r)$ along the image path by the derivative estimates. This proves the claim with a changed power. The estimates use neither second derivatives of these charts nor a differentiated curvature flux.

In parallel components use the first order Jacobi system for the columns $(J,R\nabla_K J)$ from unit physical label variations at the rim. Its coefficient in $f$ is bounded by
$$
      C(R^{-1}+R|\mathbf R(K,\cdot,\cdot,\cdot)|_{G_o}),
$$
since $Kf$ is bounded away from zero. Its integral is $O(1+R^\xi)$ by (9) and compact convergence on the rest. Coefficient differences at equal $f$ for the two rays are bounded by $C M_0^C r^{1/2}$ by the previous paragraph, as the components of $K$ are parallel. The initial columns have uniformly bounded Lipschitz norms in the physical labels by the smooth fixed rim and scaled data. The integral equation and Gronwall thus give differences bounded by $\exp(C R^\xi)r^{1/2}$ up to the common last level. The remaining $f$ intervals have lengths $O(r)$ and are covered by (12), so the estimate holds at the two crossings as well. For the affine trace use the inverse of $\mathbf g(J_i,J_j)$ contracted with $\mathbf g(\nabla_KJ_i,J_j)$. The matrix inverted here has uniform bounds and lower bound by §4, and adding a multiple of $K$ in passing to the crossing cut has no effect. This proves (4).

The result does not assert arbitrary additional affine length on the inner side, or impose any inequality on the electric tides there. It supplies the curved-spacetime entrance and the initial estimates for testing that length.
