# Complete future null infinity from a timelike field near a single outgoing hypersurface

**Paper theorem for audit.** We give an exterior criterion for the actual generator test of [Christodoulou, A26](https://www.math.tecnico.ulisboa.pt/~jnatar/nonarxivpapers/Christodoulou.pdf). There is **no curvature growth hypothesis**, no integral condition in the central region, and no requirement that the observer be hypersurface orthogonal. In the usual Cauchy formulation, bounded exterior lapse with bounded reciprocal and inverse-time decay of the exterior deformation suffice, with arbitrary constants and a linearly expanding excluded interior. With lapse converging to one we give a sublinear band version. This removes the separate curvature test in NarrowBands.md under the stated continuous-in-time first derivative hypotheses.

The new ingredient is AffineDelay.md. It estimates the penetration of the causal past of a point just beyond the fixed exterior. Under the stated first derivative bounds, signals arriving at **bounded delay** from the reference cone cannot come from arbitrarily late interior breakdown. A causal cutoff and the vacuum estimate of ObserverEnergy.md then give enough regularity to control focal points. The proof includes the competing arrivals that can end the generator property even at a regular point.

## 1. Results

Use a smooth complete asymptotically flat vacuum initial data set on $\mathbb R^3$ with Cartesian coordinates on its end,
$$
         g_{ij}-\delta_{ij}=O_8(|x|^{-\lambda}),\qquad
             k_{ij}=O_7(|x|^{-1-\lambda}),\qquad \lambda>1/2 ,
$$
with the corresponding additional power per derivative. Work in its smooth four-dimensional maximal globally hyperbolic development. Fix an outgoing null hypersurface $C_0$ of the known far exterior, from a sufficiently large initial coordinate sphere. Use the area radius $w$ of initial coordinate spheres and the optical marking
$$
 u|_\Sigma=-w,\quad v|_\Sigma=w,\quad
 C_0=\{u=-w_b\},\qquad
 V=-\nabla u,\quad e_3=-2\nabla v,\quad e_4=2\Omega^2 V,\qquad
 \mathbf g(e_3,e_4)=-2.                                            \tag{1}
$$
Here $e_4(v)=1$, $V$ is affine, and $T_o=e_4+e_3/4$ is future unit timelike. The known exterior is $v\ge |u|\ge w_b$, $u<0$, including $C_0$. The required choice of $w_b$ can depend on the exponents and initial end. Section 2 specifies the external input precisely.

**Theorem 1.** Fix $7/8<\beta\le1$. Suppose that for all sufficiently large crossing values $v$ there is a common smooth unit future timelike field $T$ in a neighborhood of the following portions of its flow from $C_0$.

* At the crossings, $-\mathbf g(T,T_o)\le K$.
* Its proper-time flow from each crossing exists for $|h|\le c v^\beta$, with $h=0$ at the crossing. There
$$
             |\nabla T|_G\le K v^{-\beta},\qquad
                       G=\mathbf g+2T^\flat\otimes T^\flat.          \tag{2}
$$

Here $c>0,K<\infty$ are arbitrary fixed constants and $v$ in (2) is the **crossing label**, kept fixed on each flow line. No assumption about the rest of the interior or a filling foliation is made. Then the development has complete future null infinity in the sense of A26. More precisely, with this fixed $C_0$, for each $A>0$ and **all sufficiently large** $R$, use the initial coordinate ball with rim $w=R$. Every inward generator of its positive-time dependence boundary crosses $C_0$ and continues **on that boundary** for at least affine length $A$ beyond the crossing, with the original normalization $T_\Sigma-N_\Sigma$ by the future slice normal and outward spatial unit normal at the rim. The outgoing reference boundary has complete generators.

Here is a version not referring to the location of a solution-dependent null hypersurface. Use a smooth Cauchy time $0\le t<\infty$ beginning at the initial slice and transport the initial labels along its future unit normal $T$. Thus $\mathbf g=-n^2dt^2+g(t)$. Suppose the lapse and its reciprocal are bounded just on $|x|\ge a+j t$, where $a>0$, $j\ge0$. The following are two sufficient sets of hypotheses.

**Theorem 2.**

1. Suppose uniformly on that exterior $b_- -o(1)\le n\le b_++o(1)$ as $t\to\infty$, $0<b_-\le b_+$. Put $\kappa_\pm=b_+\pm\sqrt{b_+^2-b_-^2}$. Assume $j<\kappa_-$ and for some $0<\varepsilon<\kappa_- -j$
$$
          |\nabla T|_G\le K/t\qquad
       ((\kappa_--\varepsilon)t\le |x|\le(\kappa_++\varepsilon)t)     \tag{3}
$$
for all sufficiently large $t$.
2. Suppose $j<1$ and $|n-1|\le C(1+t)^{-\eta}$ on that exterior with $\eta>0$. Choose $7/8<\beta\le1$ and $0<2\nu<\min(1/4,\eta,\lambda)$ with $1-2\nu\le\beta$. Assume for some $\varepsilon>0$
$$
          |\nabla T|_G\le K t^{-\beta}
              \qquad\big(\big||x|-t\big|\le\varepsilon t^{1-\nu}\big) \tag{4}
$$
for all sufficiently large $t$.

In either case the conclusion of Theorem 1 holds. In particular an exterior lower and upper lapse bound with $|\nabla T|_G\le K/t$ there suffices on $|x|\ge a+j t$ for $j<\kappa_-$, including any fixed excluded ball. In case 2 with $\eta,\lambda\ge1$ one may use half-width $\varepsilon t^{(1+\beta)/2}$ for $7/8<\beta<1$.

Neither theorem assumes future timelike completeness. A smooth Cauchy time as a bare parameter in Theorem 2 does not imply the lapse or deformation inequalities. We do not prove the existence of the fields in Theorem 1 for residual data.

## 2. The known side and affine normalization

We use [Shen, *Exterior stability of Minkowski spacetime with borderline decay*, arXiv:2405.00735v2, Theorem 3.3](https://arxiv.org/abs/2405.00735v2). Use the input-size verification in IntegrableExterior.md §1.1 and the extraction in NarrowBands.md §2, including the initial values of both optical functions in Shen §2.1. In particular the angular surfaces are not being chosen by a terminal-slice prescription. On a farther initial exterior $w\ge W$ the initial size after rescaling by $W$ is $O(W^{-\lambda})$. The area radius has $w=|x|+O(|x|^{1-\lambda})$ and outward unit derivative tending to one. By domain uniqueness and geodesic uniqueness the optical fields agree on common domains. The exterior is on the actual side outside the future of the initial inner ball. The incoming rays $v=R$ are actual generators to $C_0$ with no cut. These are the initial-shadow and continuation statements of the two cited notes. Concretely, in the known exterior $u,v$ are nondecreasing on future causal paths, null equality along an incoming $v$ ray is rigid, and the whole past to the initial surface lies in the known domain. There can be no earlier arrival in it from a larger initial radius. The same argument, or its boundary limit on $C_0$, applies to the reference generators.

Write $G_o=\mathbf g+2T_o^\flat\otimes T_o^\flat$. We recall the following estimates, using $\xi>0$ arbitrarily small and then $w_b$ sufficiently large. If $\mathfrak r$ is the area radius of an optical section, then
$$
 \begin{gathered}
 \mathfrak r\asymp v,\qquad
       |\nabla e_3|_{G_o}+|\nabla e_4|_{G_o}
                          \le C v^{-1}(v/|u|)^\xi,\qquad
       (2\Omega)^{\pm2}\le C(v/|u|)^\xi,\\
 \|\mathcal D\operatorname{tr}\underline\chi\|_{L^4(S(u,v))}
                      \le C v^{-3/2}(v/|u|)^\xi .                   \tag{5}
 \end{gathered}
$$
Here $\underline\chi$ is the form of $e_3$, $\mathcal D$ is the angular covariant derivative and the norm uses ordinary area. These are NarrowBands.md (6)–(7). They use Shen (2.13)–(2.14), the groups in Definition 3.1, the normalized fourth-power bounds of §3.1.3 through one angular derivative, Lemma 4.2 and Proposition 4.11. By the improved smallness on the region based at $W=|u|/2$ the connection errors relative to their flat expressions gain a factor $C|u|^{-\lambda/2}$ there, allowing the square-root smallness in the bootstrap. We only use this gain for $|u|\ge\sqrt v$.

We need a further conclusion. The normalization of the affine field $V$ on the fixed cone has no power loss:
$$
        C^{-1}\le 2\Omega\le C,\qquad
        |\nabla_X V|_{G_o}\le C v^{-1+\xi}|X|_{G_o}
                    \quad\text{for }X\text{ tangent to }C_0 .        \tag{6}
$$
The lapse comparison holds on the whole known side. Here are details. The inaffinity $\omega=-e_4(\log\Omega)$ has size $O(v^{-1-c_1})$ on $|u|\ge\sqrt v$ for some $c_1>0$ by the preceding gain. On $w_b\le |u|\le\sqrt v$ use Shen's last equation in (2.20) for $\nabla_3\omega$. Its right side has absolute value at most $C v^{-2+3\xi}$. Indeed the quadratic terms are controlled by (5) and the connection estimates just used. For the renormalized scalar curvature component $\check\rho$ use the membership of $\mathfrak r\check\rho$ in $\Gamma_g^{(1)}$ and its scaled first angular derivative in $\Gamma_g^{(2)}$, the normalized $L^4$ bounds $O_1,O_2$ and the same spherical Sobolev inequality as in (5). This gives $|\check\rho|\le C v^{-2+\xi}$ after reducing the auxiliary losses. Undoing renormalization costs a product of the shears. Integrating along the $v$ ray, using $\Omega^2du$ as the $e_3$ parameter, therefore costs at most $C v^{-3/2+4\xi}$ by (5). Thus $\omega$ is uniformly integrable in $dv$ from the initial sections along $e_4$. This proves the first part of (6). The tangential derivatives of $\log\Omega$ are controlled by $\omega$ and the sum of the torsions by Shen (2.14), proving the second. We have not estimated a transverse derivative of the optical lapse. The outgoing affine length diverges since $e_4=2\Omega^2 V$ and $v\to\infty$.

The metrics on $S_R=C_0\cap\{v=R\}$ admit charts of physical radius $cR$ uniformly comparable to Euclidean disks. Indeed transport the initial angles along $e_3$ and scale them by $R$. Integrating the incoming shape estimate (5) uses
$$
           C\int_{w_b}^R R^{-1}(R/y)^{2\xi}\,dy\le C .
$$
Use these charts at a fixed $R$ and extend along $e_4$ on $C_0$. Their angular metric comparisons persist for $|v-R|\le c R^\alpha$ whenever $\alpha<1-\xi$, by the outgoing estimate. The $G_o$ norm on the tangent space of the sheet is uniformly comparable to the product norm in these coordinates, since $e_4$ is $G_o$ orthogonal to the angles and has fixed positive length there.


## 3. The observer collar and the time function

Fix exponents
$$
       7/8<\alpha<\beta,\qquad 0<\delta<1/7,\qquad
                 \alpha(1+\delta)>1,\qquad 0<\xi<1-\alpha .
$$
Take $\xi$ as small as necessary in §2 as well. In the following the label $v$ on the observer lines is denoted by $\bar v$ to distinguish it from the original coordinate on the known side. Work on $|h|\le c_0\bar v^\alpha$ for large $\bar v$ with a sufficiently small fixed $c_0>0$. These are smooth coordinates on the flow image together with the two angular labels. Indeed transversality gives the local statement, and integral curves of the same timelike field cannot meet $C_0$ more than once by achronality. Use $h>0$ for the inner side.

The chart $(h,\bar v,y^1,y^2)$ from §2 on a ball of radius $c_1 R^\alpha$ about any crossing at $\bar v=R$ has $G$ uniformly comparable to Euclidean metric. At $h=0$ this follows from the chart on $C_0$, the boost bound and transversality with a uniform margin. For the latter, the projection of a tangent vector of the null sheet into $T^\perp$ retains at least $1/\sqrt 2$ of its $G$ length. Transport the comparison by $\mathcal L_T G=O(|\nabla T|_G)$ along $T$ using (2). The negative flow lies in the known side for these times. Along it the boost between $T,T_o$ stays bounded. While $v\asymp R$ and the boost stays within a fixed larger bound, the variation of the boost per unit proper time is at most $C(R^{-\beta}+R^{-1+\xi})$ and $|T(v)|\le C$ by (5). Over the required time the variation is $o(1)$, so first exit proves the assertion. Optical time there is positive and comparable to $R$, by (6) and the same bound on $T(u)$, so the backward line cannot leave through the initial section.

On the known side use the time $f=u+v$. On the inner side use
$$
                    f=\bar v-w_b+C_* h .                            \tag{7}
$$
These agree on $C_0$. On the known side $df$ is uniformly timelike in $G_o$ by (6). At the crossing from the inner formula,
$$
        dh=du/T(u),\qquad df=dv+(C_*-T(v))dh .
$$
Here the two future-increasing null covectors $dv,dh$ have bounded norms and uniformly negative scalar product by (6) and the boost. Fix $C_*$ sufficiently large to give a uniform timelike margin. Both $Th$ and $Tf$ are constant on this collar for the transported formulas. Hence their differential covectors $\ell$ satisfy $\nabla_T\ell=-\ell\circ\nabla T$, and have the same comparison bounds with a possibly reduced margin for $df$ throughout the collar. In particular for future causal $X$ there
$$
                 c|X|_G\le df(X)\le C|X|_G .                        \tag{8}
$$
The known-side formula satisfies the same estimate near the interface.

Use a smooth observer $\widehat T$ equal to $T$ on and inside $C_0$ and on the negative portion $h\ge-c_2\bar v^\alpha$, equal to $T_o$ on the remaining known side for $h\le-2c_2\bar v^\alpha$ or outside the collar. Here $2c_2<c_0$. Interpolate by the unit normalization of a convex combination with smooth cutoff of $h/\bar v^\alpha$. Do this only on the region $f\ge f_0$ for a sufficiently large constant $f_0$. There is no lower crossing-label edge involved, since $f\asymp \bar v$ in the collar and we may discard bounded labels. On the transition $d\bar v$ has bounded norm by the chart comparison, so the cutoff derivative is $O(\bar v^{-\alpha})$. The observer metrics $G,\widehat G$ are uniformly comparable on the collar and $G_o,\widehat G$ on the known side. Since $0\le f\le v$ there, this gives
$$
           |\nabla\widehat T|_{\widehat G}
                               \le C(1+f)^{-\alpha}.                \tag{9}
$$
Thus (8) in $\widehat G$ holds throughout our domain with each one-sided differential. The piecewise levels are uniformly spacelike. In collar coordinates they have uniformly Lipschitz charts, for example by projection along the $h$ lines since $Tf$ is bounded above and below on both sides. A causal path meeting the interface obeys (8) almost everywhere, also on portions in the interface by the common tangential trace.

## 4. A bound on the past of a bounded delay

On the inner collar define
$$
                 H=h\,[-\mathbf g(T,V)]_{\rm crossing}.
$$
It is comparable to $h$ by (6) and the boost bound. We prove the following assertion for **each fixed $B>0$**. Increase $f_0$ depending on $B$, and retain the domain consisting of the whole known side for $f\ge f_0$ and the attached inner collar for $f\ge f_0$, $0\le h<c_2\bar v^\alpha$. A causal path traced backwards from $0<H\le B$ stays at $H\le 2B$ while on the inner side, until hitting the known side or the bottom $f=f_0$. It cannot reach the inner lateral edge before one of those hits. Backwards travel on the known side stays there. In fact on bounded $f$ intervals the indicated past portions for compact starting sets are precompact up to the bottom, by compact optical triangles and the crossing charts, so there is no additional way to leave the region.

To apply AffineDelay.md, divide lengths near each crossing of label $\bar v=R$ by $L=c_3 R^\alpha$ for small fixed $c_3$. The metric in observer boxes of fixed rescaled radius has uniform comparison in positive signature and the rescaled $\nabla T$ is bounded. A uniform harmonic chart for $G$ with $W^{1,p}$ control for any required fixed finite $p>8$ follows from OpticalShear.md §2.1. To recall the dependencies, vacuum and the covariant curl of $\nabla T$ give $\mathrm{Rm}(G)=D\mathcal B+\mathcal Q$ in contractions, where $D$ is the connection of $G$ and $|\mathcal B|\le C|\nabla T|$, $|\mathcal Q|\le C|\nabla T|^2$. The harmonic-radius contradiction in that section uses only these bounds, uniform coordinate comparison and $p>8$ for the quadratic first derivative terms, so the same proof works with $p=4/e$ of AffineDelay.md. No curvature supremum from the subsequent frame estimate there is used here. Since $D-\nabla=O(|\nabla T|_G)$, the Lorentz metric and $T$ have the same $W^{1,p}$ control in that chart.

After an affine linear adjustment at its center the uniform cone margins in the harmonic chart give a graph patch for $C_0$ of fixed smaller radius. Indeed its tangent null hyperplanes are uniformly transverse to the coordinate time axis. The graph lifts straight spatial radial lines up to a fixed radius by the uniform slope bound and the interior margin, and achronality excludes another graph above them. The chart and its inverse have bounded differentials relative to the original observer box, so the side is the same local domain with a margin. On the known side in this chart the components of $e_4$ are uniformly $W^{1,p}$ by (5) and the bounded boost. This uses $R^\alpha R^{-1+\xi}\le C$. Morrey up to the Lipschitz graph, for example by reflection extension in graph coordinates, gives the $C^{0,\gamma}$ bound **on** the graph. The tangential differential of $\log\Omega$ is bounded there in the rescaled units by §2. This gives the required Hölder bound for $V$ without a Sobolev estimate on its transverse derivative. In these comparisons, after constant metric rescaling the unit fields and the normalized affine generator are multiplied by $L$, so their products are unchanged and delays are divided by $L$.

Suppose the asserted past bound fails. In the forward direction take a subarc from $H=2B$ to $H=B$ on which $B\le H\le 2B$. Such an arc is necessary also to come from the inner lateral edge for large $f_0$. Partition forward by Proposition 1 of AffineDelay.md, using full steps until a final possibly partial step. At each start take $L\asymp(1+f)^\alpha$. Full steps have physical length in $G$ comparable to $L(H/L)^{4/7}$, stay in the comparison box and change $f$ by an amount comparable to their length by (8). On them the decrease of $H$ is at most
$$
                   C_B L^{-1-\delta}\Delta f .
$$
Indeed divide (4) of that note in physical units by the full step length. Throughout a step the starting $1+f$ remains comparable to its current value, since the step is $o(1+f)$. The last partial step costs at most $C_B L^{-\delta}$ by (5) there. On a finite arc there are only finitely many full steps by the lower bound on their lengths. The total possible decrease is thus bounded by
$$
 C_B\int_{f_0}^\infty (1+z)^{-\alpha(1+\delta)}\,dz+
                    C_B(1+f_0)^{-\alpha\delta}=o(1).
$$
This contradicts the decrease $B$ and proves the claim. A fixed $B$ is important. There is no estimate here uniform in the required affine test length.


## 5. A cutoff for the energy

We record details of the cutoff because its support, its derivative and the sign of that derivative have different uses. Let $D\ge2$ be a fixed proper-time width to be chosen for the ray test. Take $R$ large. Put a smooth cutoff $\psi$ supported in
$$
             |\bar v-R|\le 2D,\qquad |h|\le 2D ,
$$
equal to one through $|\bar v-R|,|h|\le D$, with values in $[0,1]$ and bounded first derivatives in $\widehat G$. This uses the crossing label even on the negative part. Its support is compact with $f=R+O_D(1)$ by the bounded derivatives of both formulas along $T$ and the agreement on $C_0$. Choose $B$ large enough for §4 to apply to all the positive-side points of this support, then choose $f_0$ as there independently of $R$. Define on this truncated region
$$
        \phi(p)=\sup\{\psi(q):p\text{ can reach }q
                          \text{ by a future causal path in the region}\},
                                                                         \tag{10}
$$
including $p$ itself. It is nonincreasing on every future causal path there.

Its positive set and closure lie on the known side in $v\le C_D R$ or on the inner side in $H\le 2B$, $\bar v\le C_D R$. In fact we have the past bound of §4. A crossing back to $C_0$ has $v=f+w_b$ there, and on the known side $v$ is nondecreasing toward the future. Thus the closure is compact up to the initial level $f_0$, away from the inner lateral edge, and has spacetime volume bounded by a polynomial in $R$. For the latter assertion on the known side integrate $2\Omega^2\,du\,dv\,dA$ using (5)–(6). In the collar use the comparison of §3 or integrate the flow from the crossing density $|\mathbf g(T,e_4)|\,d\bar v\,dA$ through bounded $h$, with bounded distortion by (2). There is a margin to the upper level $f_1=2R$.

For clarity put
$$
     r(f)=(1+f)^\alpha,\qquad I_R=\int_{f_0}^{2R}\frac{dz}{r(z)} .
$$
The function (10) is locally Lipschitz with
$$
                   |d\phi|_{\widehat G}\le C_D\exp(C I_R).           \tag{11}
$$
Here is a proof using the flow of $\widehat T$ and no energy of the metric. For an initial shift $\lambda_0>0$ small along this flow, deform any reaching curve from $p$ to $q$ with $\psi(q)>0$ by translating each point of it to the future by observer time
$$
       \lambda(z)=\lambda_0
            \exp\left(C_4\int_{f(p)}^z\frac{dy}{r(y)}\right),
             \qquad z=f\text{ on the curve}.
$$
This can be done uniformly for small enough $\lambda_0$ for the fixed $R$ by compactness and the margins, including at the bottom since the shifts are to the future. Parametrize by $z$. By (8) the tangent has uniformly bounded $\widehat G$ norm and positive energy against $\widehat T$ bounded below. The differential of a constant flow time $\lambda$ changes its Lorentz square by at most $C\lambda/r(z)$ and changes the energy by at most the same bound. This follows by integrating $\mathcal L_{\widehat T}\mathbf g$ and $\mathcal L_{\widehat T}\widehat G$ using (9), since $r$ remains comparable and the observer is invariant under its flow. The extra velocity is $C_4\lambda/r(z)$ times $\widehat T$. For $C_4$ large and the shifts sufficiently small this makes the new path causal, also almost everywhere at the interface. Its endpoint value of $\psi$ differs by at most $C_D\lambda_0 e^{C_4 I_R}$. The same comparison works for a path of zero length. Taking suprema and using monotonicity proves the bound on forward decreases along the observer.

This also gives local Lipschitz control in all directions in the interior. For two nearby points take a short forward shift of one along $\widehat T$ lying to the timelike future of the other, and conversely. In a sufficiently small smooth coordinate ball normalized for $\widehat G$ at its center, shifts at most a fixed constant times their coordinate separation suffice by the cone margin. Compare by monotonicity and the observer bound. Near the lower boundary the comparisons can be made inside $f\ge f_0$ since $f$ increases on the short future curves. The same argument gives continuity to the bottom. Outside the compact part indicated above the cutoff vanishes, so this proves (11) and justifies its use with weak derivatives. In particular we do not differentiate a family of maximizing rays.

## 6. Obtaining the curvature bound in every fixed collar

Use ObserverEnergy.md with $\widehat T,f,r,\phi$ and the derivative constant in its (2) chosen at most $\exp(C_D(1+I_R))$, since $r\le C R^\alpha$ and $\alpha<1$. For the initial level at $f_0$ the contribution to its $B$ from the inner collar is bounded independently of $R$. The portion on the known side has at most polynomial cost. We explain this to avoid requiring an extra asymptotic assumption on a later slice.

At unbounded $v$ on $u+v=f_0$, the point is reached from the starting section $w=v$ by the $e_3$ geodesic in bounded affine length by (6). In length units $v$, the scaled initial geometry on a fixed annulus about this section has uniformly small smooth errors through the stated finite orders. Compact local Cauchy stability of Minkowski, in finitely many overlapping spatial patches on this unit annulus with a margin, gives bounded spacetime curvature through two covariant derivatives on a time interval of fixed scaled size and uniform comparison of the smooth chart metric and its first derivatives. For example one can use wave coordinates with initial lapse one and zero shift, the initial spatial metric, second form and the gauge-determined remaining time derivatives. The scaled norms through orders $8,7$ give the local $H^8\times H^7$ bounds to apply quasilinear wave existence and the $C^4$ metric bounds by Sobolev. The ray with bounded initial unit-frame velocity stays in these charts over the required $O(f_0/v)$ interval by the geodesic equation. The frame $T_o$ has bounded boost there by transport from its bounded initial value, using (5) and the bounded chart connection. In detail, transport an initial unit timelike vector parallel along this ray. The absolute logarithmic change of its boost against $T_o$ is bounded by the integral of $C|\nabla_{e_3}T_o|_{G_o}$ in the affine parameter. In the chart that transported vector remains bounded. Hence the physical $F_i$ in the observer $\widehat T=T_o$ are bounded there (indeed $O(v^{-2-i})$ for $0\le i\le2$). The level volume to $v\le C_D R$ is polynomial by the optical volume formula and (6), (8). The remaining initial region is compact and smooth. This proves the claimed cost.

The resulting estimate, using (3) and (9) of ObserverEnergy.md, is
$$
         \sup_{\{|\bar v-R|,\,|h|\le D-1\}} |W|_G
                         \le \exp\big(C_D(1+R^{1-\alpha})\big).       \tag{12}
$$
Here one may decrease the margin by any fixed positive amount and change the constant. The box condition for (9) there follows from §3. In particular a piecewise level is a graph over the coordinates kept fixed by $T$, with bounded first derivatives and uniform spacelike margin on both sides. The purely polynomial costs are absorbed in (12). The constant may depend on the fixed width. It has not been inferred from curvature control on a complete time slice through the collapsing interior.


## 7. No focal points on any fixed additional interval

We give the local argument to specify where (12) is needed. It is the short-interval case of OpticalShear.md §§2,4–5. Fix any $D_1<\infty$. At $S_R$ continue the incoming normals with affine velocity $P=e_3$ there, and use the parameter $\tau$ with $\tau=0$ on $S_R$ and
$$
            p=\partial_\tau=P/a_1=T+\nu,\qquad
                    a_1=-\mathbf g(T,P),\qquad |\nu|_G=1 .
$$
Here $\nu$ is spatial relative to $T$. All these rays exist on $|\tau|\le D_1$ for $R$ sufficiently large and $a_1^{\pm1}\le C$ there. In fact the uniformly comparable observer charts give bounded speeds in $\tau$, the initial energy and its reciprocal are bounded by the boost assumption, and $|\partial_\tau\log a_1|\le C R^{-\alpha}$ by (2). Thus neither exit from the chart nor loss of geodesic continuation is possible for this fixed interval. We can choose $D$ in the earlier sections depending on $D_1$, so every such packet and a unit neighborhood have the estimate
$$
                |W|_G\le M=\exp\big(C_D(1+R^{1-\alpha})\big)
$$
by (12). In selecting this neighborhood use the uniform chart comparisons on the whole crossing sphere. Constants in geodesic speed and energy comparisons can be taken independent of fixed $D_1$ by increasing the threshold radius.

**Frame bound.** There is a common smooth orthonormal frame $E_0=T,E_1,E_2,E_3$ near each packet of rays starting on a fixed bounded disk, with
$$
           |\nabla E_i|_G\le \eta_1=C R^{-\alpha/2}                  \tag{13}
$$
at all its points. Use a comparison box of radius $L_1=R^{\alpha/2}$ from §3. Only the points at which one evaluates the bound need a curvature estimate on their unit neighborhoods. To check the localization, apply OpticalShear.md §2.2 in units $L_1$. The construction of the harmonic chart and the divergence-free covariant differential $q=dP_*+A P_*$ there uses only the rescaled $|\nabla T|$ bound $h_1\le C L_1 R^{-\alpha}$ and comparison on the box. Here $A$ is the coordinate connection and $P_*$ is the matrix solution of $\Delta(P_*-I)=-\partial_i(A_iP_*)$ with identity boundary value on a small harmonic ball. It has uniform $W^{1,p}$ bounds and is close to the identity as in that proof. For the pointwise estimate of $q$ use the Newton potential of its divergence and curl, splitting at radius $c'/(2+L_1^2 M)$ in scaled units. On the smaller ball the direct curvature bound costs a constant, and that ball lies in the available physical unit neighborhood by the chart comparison. On the remaining annuli the curvature acting on $P_*$ is a divergence of size $C h_1$ plus a term bounded in $L^p$ by $C h_1$, by the curl of $\nabla T$ argument in §3. This costs $C h_1(1+\log(2+L_1^2 M))$. The connection product $A\wedge q$ costs a constant by $p/2>4$. Projection and orthonormalization give the same estimate with first vector $T$. In physical units the bound is
$$
           C\big(L_1^{-1}+R^{-\alpha}\log(2+L_1^2 M)\big)
                          \le C' R^{-\alpha/2}
$$
since $\alpha>7/8$. In particular the framing is common to a packet, even though the curvature bound has not been assumed throughout the larger box.

**Shape.** Represent the null second form of $p$ on the screen in $T^\perp$ perpendicular to $\nu$ as a symmetric three-by-three spatial matrix $C$, extended by zero on $\nu$. Let $b=\operatorname{tr}C$. We claim
$$
                 \sup_{|\tau|\le D_1} |C|=o(1).                     \tag{14}
$$
Here are details of the use of the two-dimensional estimates. Initially $|C|\le C' R^{-1+\xi}$ by (5), and $a_1 b$ has a $1/2$-Hölder bound on unit disks of size $O(R^{-1+\xi})$ by (5) and Morrey. The initial angular derivatives of $a_1,\nu$ use (2), (5) and (13). Bootstrap immersion and $|C|\le B_*=R^{-\alpha/8}$ through a positive parameter interval of length at most $D_1$, and similarly in the negative direction. For a connecting vector $Y$ at fixed $\tau$, $\mathbf g(Y,p)=0$. Its screen projection $Z$ has squared length $\mathbf g(Y,Y)$. The screen projection of $\nabla_Yp$ is $CZ$, with the remaining multiple of $p$ bounded by $C' R^{-\alpha}|Y|_G$ by differentiating the observer normalization. Since $[p,Y]=0$, Gronwall gives $|Y|_G\le C'|Y(0)|_{S_R}$ and cut metrics uniformly comparable to the initial metric, with relative difference $o(1)$. These constants can be taken fixed as $D_1$ is held fixed. The affine trace equation and commutation give
$$
    \partial_\tau(a_1 b)=-a_1|C|^2,\qquad
    \operatorname{osc}_{B_l} a_1\le C_{D_1}\min\{R^{-\alpha},(1+M)l\}
                                                                        \tag{15}
$$
for label disks $B_l$ of radius $l\le1$. Indeed the first oscillation bound uses the initial derivative and the change of $a_1$ in time. For the second use $\nabla_p P=0$ and $\nabla_p\nabla_Y P=\mathrm R(p,Y)P$. The components of $\nu$ vary by at most $C_{D_1}\min(\eta_1,(\eta_1+B_*)l)$ on these disks, by transport in (13) from the initial section or by the angular derivative estimate.

For a precise summary let $E(l)$ denote the supremum of root mean square oscillations of $C$ on label disks of radii at most $l$, at all current times and centers, using one packet frame at each center for nested disks. Similarly write $\mathcal B(l)$ for $b$. The integrated formula (15), subtracting constants on disks and using $||C|^2-|\overline C|^2|\le2B_*|C-\overline C|$ with $\overline C$ the disk mean, gives
$$
       \mathcal B(l)\le C_{D_1}B_* E(l)+
                  C_{D_1}\min(R^{-\alpha},M^3 l^{1/2}).              \tag{16}
$$
For completeness, the disk comparison used with (16) is as follows. Rotate the spatial frame by a constant so $\nu$ is the third direction at the center. On the cut map $F$ of the labels put $\omega_i=\mathbf g(E_i,dF)$, $h_0=-\mathbf g(T,dF)$ and $\pi_i=\omega_i-\nu_i h_0$. The $\pi_i$ represent the screen metric and $d\omega_i=O(\eta_1)$ by the connection bound and torsion freeness. The radial primitives $z_1,z_2$ of $\omega_1,\omega_2$ on a coordinate label disk satisfy $dz_i=\omega_i+O(l\eta_1)$. The variation bound for $\nu$ gives uniform invertibility of $dz$ since $\nu\cdot\pi=0$. By lifting straight segments there is an inverse branch on a disk of fixed relative size containing a smaller relative label disk, with uniform measure comparisons, as in OpticalShear.md (14).

Write $C_2$ for the first two rows and columns. In these $z$ coordinates the vector $U=(\nu_1,\nu_2)$ satisfies
$$
        |D_z U-C_2|+|C-\operatorname{diag}(C_2,0)|
                                  \le C_{D_1}\eta_1 .
$$
This follows by the formula for $\nabla_Yp$, (13) and the comparison of $\pi$ with $(dz_1,dz_2,0)$. At small scales instead take radial primitives of $\mathbf g(\nabla_{dF}p,E_i)$ for $i=1,2$. The exterior derivatives of these forms are $O_{D_1}(1+M)$ by the curvature commutator and first frame bounds. The replacements of $\pi$ by $(dz_1,dz_2,0)$ and of $C$ by its block have errors $O_{D_1}(l)$ by the fine oscillation bound for $\nu$. Thus one may replace the preceding right side by $C_{D_1}\min(\eta_1,M^2 l)$. This avoids requiring a modulus for the derivative of the frame.

On a unit disk the first choice of $U$ has size $O_{D_1}(\eta_1)$. The divergence and curl differ from $b,0$ by this amount. Apply the Euclidean Dirichlet integral identity for divergence and curl after a fixed cutoff. The root mean square of the trace is at most $C_{D_1}(R^{-1+\xi}+B_* Y_0)$ by (15), where $Y_0$ is the supremum of the unit disk root mean squares of $C$. Cover a unit disk with boundedly many of the resulting smaller disks and absorb $C_{D_1} B_*Y_0$ to get $Y_0\le C_{D_1}\eta_1$. At smaller radii the divergence and curl estimate on the $z$ disk gives
$$
 E(\rho l)\le C\rho E(l)+C_{D_1}\rho^{-1}
              \big(\mathcal B(l)+\min(\eta_1,M^2 l)\big)
$$
for sufficiently small fixed $\rho$. In detail, solve for the divergence and rotated-gradient source of $\Delta U$ after subtracting the constant label-disk mean of $b$ in the divergence, with zero Dirichlet values. Testing the equation bounds the gradient of this correction in root mean square by the terms in parentheses. The harmonic remainder has gradient oscillation at relative radius $O(\rho)$ bounded by $C\rho$ times its gradient distance from a constant matrix in root mean square on the disk. Take the label mean of $C_2$ and use the uniform area comparisons. The correction on the smaller disk costs $O(\rho^{-1})$ times the same bound. This is the estimate of OpticalShear.md (18), with no growing comparison losses here.

Fix $\rho$ small, use (16), and increase $R$ to obtain
$$
 E(\rho l)\le\tfrac12 E(l)+C_{D_1}\min(\eta_1,M^4 l^{1/2}).
$$
Also $E(1)\le C_{D_1,\rho}\eta_1$ by using $Y_0$ on $[\rho,1]$ and this inequality at 1. Sum over $l=\rho^j$ and telescope the disk means to the center. Paying $\eta_1$ for $O(1+\log M)$ terms and summing the remaining geometric tail gives
$$
              |C|\le C_{D_1} R^{-\alpha/2}(1+\log M)=o(B_*)
$$
by $\alpha>7/8$. This improves the bootstrap. The metric comparisons exclude loss of immersion while the estimate holds. Compactness of the label sphere, smooth geodesic dependence and continuity prove (14) on the prescribed interval. In this entire argument the derivative of $T$ is used, not existence of slices normal to it.


## 8. The boundary test

Take a fixed desired affine length $A$ and choose $D_2$ sufficiently large depending on $A$ and the fixed initial comparison constants. The incoming affine tangent normalized on $w=R$ is
$$
                    P/(2N_\Sigma(w)_{\rm rim}) .
$$
Indeed $-\nabla v=N_\Sigma(w)(T_\Sigma-N_\Sigma)$ there. The affine length in that normalization corresponding to the interval $0\le\tau\le D_2$ is $2N_\Sigma(w)_{\rm rim}\int_0^{D_2} a_1^{-1}\,d\tau$, which exceeds $A$ uniformly by §7 for $D_2$ sufficiently large. We must still prove that the incoming normals continue to generate the actual dependence boundary on this interval.

Every point after the crossing on this interval stays in a bounded-width inner collar, with $f\le R-w_b+C D_2$ by (8). For the upper bound on its delay one only needs the observer box comparisons. The positive-side assertion follows from crossing transversality and the separating known null boundary. Apply §4 with a sufficiently large fixed $B$ covering this delay. Any other generating arrival from the rim must also cross $C_0$ at $v=R$, since the incoming normal is already known up to there. Tracing backwards from the meeting point, the arriving segment must reach that crossing in the collar without first exiting at the bottom. Indeed the bounded-delay part of the bottom at fixed $f_0$ on the inner side is compact, and its initial past shadow is compact by global hyperbolicity. No ray from the rim for unbounded $R$ can pass there. Reaching the known side is then the crossing in question, by the initial segment and achronality. Thus (8) gives a bound $C' D_2$ on the other ray's parameter $\tau$. The initial labels on $S_R$ are at distance at most $C''D_2$ in the comparison coordinates. In fact both segments stay in the same observer box by first exit, since the box size tends to infinity, the meeting has bounded coordinate distance from the first crossing, and their $G$ lengths are at most a fixed multiple of $D_2$. The coordinate statement follows by projection to the crossing variables. At a meeting on $C_0$ itself one uses uniqueness on the known side.

We recall why local immersion suffices even for very close labels. Use (14) on an interval $|\tau|\le D_1$ with $D_1$ a sufficiently large **fixed** multiple of $1+D_2$. Take a parameter ball centered at the first meeting parameter, of radius $C_5(1+D_2)$ in the initial angular coordinates and $\tau$, with $C_5$ large and then $D_1$ large enough. Include its negative part on the known side. Map by the ray map and project along $T$ to the three coordinates $(\bar v,y^1,y^2)$. Both differential and inverse differential are bounded by fixed constants on the ball. In fact a tangent $(a,Z)$ maps before projection to $ap+Y_Z$. Its Lorentz square is the cut metric on $Z$, uniformly comparable to $|Z|^2$. Since $|Y_Z|_G\le C|Z|$ and $|p|_G=\sqrt 2$, its $G$ length controls $|a|+|Z|$ and conversely. Projection retains the lower bound by nonnegativity of the Lorentz square and uniform chart comparison. All these constants can be held fixed as $C_5,D_1$ are chosen, by increasing $R$ afterwards.

Lift radial segments in the image by the inverse differential. This gives a smooth inverse branch over a ball of radius a fixed fraction of $C_5(1+D_2)$, the lifts staying inside the original ball. For sufficiently large $C_5$ the straight segment between the two proposed parameters lies in the parameter ball and projects within this image ball by the differential bound and the preceding distance estimate. It must coincide with the branch applied to its projection by local uniqueness of lifts. Equal endpoint projections therefore give equal parameters. This proves uniqueness of generating arrivals on the short interval.

For completeness, above the slice the dependence boundary of the open ball is the achronal boundary of the chronological future of its closed initial complement. Every boundary point is reached by a normal generator from the rim, since the initial shadow is compact, the causal relation is closed, and otherwise a timelike shortcut is possible. The initial direction must be inward by the first variation. If a continued ray had a last point on this boundary in the specified interval, there would be a local immersed null branch with no other generating arrival. All sufficiently nearby boundary points have their generators on this branch. Indeed a contradicting sequence of arrivals lies, up to its endpoints, in the compact causal slab from the initial rim to a common later point. A smooth temporal function on that slab and the geodesic energy inequality bound both the velocities and the reciprocal time speeds in the initial normalization. Compactness and geodesic dependence give a limiting arrival at the proposed last point. By uniqueness its initial label agrees, and temporality fixes the parameter as well. Local immersion and the projected inverse exclude the sequence. Both the boundary and branch are locally graphs under timelike projection, hence agree in a neighborhood of the point. This contradicts the last-point assertion. We obtain the complete generator claim and Theorem 1.

## 9. Deducing Theorem 2

Use the placement argument of NarrowBands.md §§2–4 with the indicated bands. We specify the conversion from its windows to a collar because normal flow lines are used here on **both** sides. In case 1 take the band parameter there to be $\beta=1$. In case 2 put $L(s)=s^{\min(\beta,1-\nu)}$. In case 1 put $L(s)=s$. The initial lapse assumption and $j<\kappa_-$ or $j<1$ give the first-contact exclusion there. At each large $R$ the entire section $S_R$ has $t\asymp R$. In case 1 the comparison (11) there gives
$$
        (\kappa_- -o(1))t\le |x|\le(\kappa_+ +o(1))t
$$
on the crossings. In case 2 its (12) gives $|x|-t=o(t^{1-\nu})$. The comparison uses the two proper-time inequalities on the known side. No estimate of the interior is involved. The uniform boost (13) there applies on the crossings. Indeed its construction takes $R=2b_+s+\delta_1 L(s)$ for a fixed small $\delta_1>0$, with $b_+=1$ in case 2. These values cover every sufficiently large $R$ by strict increase and continuity. The windows in that proof now have the required deformation bound by (3) or (4) of this note for every sufficiently large $s$.

The transported label $x$ does not change on the normal lines. In case 1 the band and lapse margins therefore persist for an interval of times of length $cR$ on both sides for small fixed $c$. In case 2 they persist for $c R^{1-\nu}$. The lapse and its reciprocal give the corresponding proper-time intervals by the Cauchy property of the normal flow. In case 2 we can use Theorem 1 with any exponent strictly between $7/8$ and $\min(\beta,1-\nu)$ as this minimum exceeds $7/8$ by the stated restriction. The corresponding weaker decay bound holds throughout that proper-time interval. This proves both cases.

**Scope and checks.** The field in Theorem 1 must have a two-sided neighborhood of suitable thickness on *all* large sections. Merely checking a sequence of short windows with no control between them would not justify the integral in §4. The fixed post-crossing length and the auxiliary energy cutoffs can depend on one another, in the order used above. The fixed outgoing reference ball does not depend on that length. The estimates show why a bound on the survival time of isolated transverse geodesics would be insufficient, and why no upper bound for the curvature evolution in a central excluded region enters either theorem.
