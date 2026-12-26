# A test for complete null infinity in narrow spacetime bands

**Paper theorem.** We localize the generator test of Christodoulou A26 in both space and time. In particular, for the usual inverse-radius initial decay and inverse-time convergence of the lapse in an exterior, the inverse-time deformation assumption of IntegratedOptics.md can be replaced by **any positive inverse power**, required only in a sublinear band and on a sequence of short intervals. There is a corresponding curvature growth threshold. We also treat a lapse between arbitrary positive constants, with an explicit range of radial speeds, and give a short proof of the polynomial endpoint of WaveZone.md avoiding the optical shear estimates.

The main new estimate compares the proper times of two families of histories inside the known asymptotic exterior. It gives bounds on the location of a transported label independently of the deformation of the foliation. This makes it possible to control boosts in a much smaller region. An additional time function on a collar compares all generating arrivals directly. The proper-time Cauchy–Schwarz and collar time ideas were suggested in the review of WaveZone.md, Truth Mines request 20261226T065027Z-28cf0d915db3.

## 1. Hypotheses and claims

Use smooth complete vacuum data on $\mathbb R^3$ with
$$
    g-I=O_8(|x|^{-\lambda}),\qquad k=O_7(|x|^{-1-\lambda}),\qquad \lambda>1/2
$$
on a Cartesian end, each additional derivative gaining one power. In the smooth maximal globally hyperbolic development take a smooth Cauchy time $0\le t<\infty$ beginning at the initial slice, and transport the initial labels $x$ along the future unit normal $T$. Put
$$
 \mathbf g=-n^2 dt^2+g,\qquad T=n^{-1}\partial_t,\quad
 G=\mathbf g+2T^\flat\otimes T^\flat,\quad
 F_j=|\nabla^j\mathbf{Rm}|_G,\quad H=|\nabla T|_G .
$$
Here the covariant derivatives are spacetime derivatives, and spatial norms use the induced metric. The coordinate $x$ is only used to specify the regions, with no comparison assumption on the metric there. Every normal line reaches each Cauchy level by the Cauchy property applied to its inextendible timelike integral curve. This gives the smooth transported coordinates by uniqueness of flow, also on unbounded time intervals by exhaustion.

We give two versions. The lapse bounds in both are imposed just on
$$
                      |x|\ge a+j t,\qquad a>0,\quad j\ge0.
$$
Here and in the band conditions take $a$ large enough to use the end. In each version the lapse and its reciprocal are bounded on this exterior.

**I. Bounded lapse.** Suppose uniformly there $b_- - o(1)\le n\le b_++o(1)$ as $t\to\infty$, with $0<b_-\le b_+<\infty$. Put
$$
 \kappa_\pm=b_+\pm\sqrt{b_+^2-b_-^2},\qquad
 j<\kappa_-,\qquad \beta=1,\quad \nu=0 .
$$
Fix an arbitrarily small $0<\varepsilon<\kappa_--j$. Use the bands and time windows
$$
 \mathcal B_t=\{(\kappa_--\varepsilon)t\le |x|\le
                                   (\kappa_++\varepsilon)t\},\qquad
 J_s=[b_-s/(2b_+),(b_+/b_-+1)s].                                   \tag{1}
$$

**II. Converging lapse.** Suppose $j<1$ and $|n-1|\le C(1+t)^{-\eta}$ there, for some $\eta>0$. Put $b_-=b_+=1$ and choose
$$
       0<2\nu<\min(1,\eta,\lambda),\qquad
       1-2\nu\le\beta\le1,\qquad \varepsilon>0 .
$$
Use
$$
 \mathcal B_t=\{\,\big||x|-t\big|\le\varepsilon t^{1-\nu}\,\},
 \qquad J_s=[s-L,s+L],\quad L=s^{\min(\beta,1-\nu)} .                \tag{2}
$$
For both versions write $S=s^\beta$ and $L=s^{\min(\beta,1-\nu)}$, so $\sqrt S=o(L)$ and $L\le S\le s$. All exponents and constants are fixed before sending $s$ to infinity.

**Theorem 1.** In either version suppose the development fails the complete future null infinity test of [Christodoulou A26](https://www.math.tecnico.ulisboa.pt/~jnatar/nonarxivpapers/Christodoulou.pdf). Fix $K<\infty$ and an integer $m\ge2$. At **every** sufficiently large $s$ for which
$$
              H(t,x)\le K/S \qquad(t\in J_s,\ x\in\mathcal B_t)       \tag{3}
$$
one necessarily has both
$$
 \sup_{t\in J_s,\ x\in\mathcal B_t} F_0(t,x)>\exp(S^{1.001}),
 \qquad
 \|F_m(s)\|_{L^2(\mathcal B_s,g(s))}>\exp(S^{1.001}).                  \tag{4}
$$
In particular, to obtain completeness it suffices to find an unbounded sequence satisfying (3) and violating either bound in (4). The deformation is unrestricted between these windows, and throughout the complement of the indicated band. The exterior lapse hypothesis is still required. In version I, if $n$ and $H$ are globally bounded above or if $|\nabla(nT)|_G$ is globally bounded, the second bound in (4) at $m=2$ is impossible by LapseEnergy.md, as detailed in §8.

For example, if $\lambda,\eta\ge1$, for **each** $0<\beta<1$ take $2\nu=1-\beta$. It suffices to have $H\le K s^{-\beta}$ for $|t-s|\le s^\beta$ in the band of half-width $\varepsilon t^{(1+\beta)/2}$ on the sequence, with even polynomial growth of a single one of the curvature norms there. In version I with $b_-=b_+=1$, any fixed relative width about speed one suffices, without any rate of lapse convergence.

**Theorem 2.** In version I, under (3) along a sequence, the condition
$$
              \|F_m(s)\|_{L^2(\mathcal B_s)}=o(s^{m-3/2})             \tag{5}
$$
along that sequence implies the same completeness by a proof using the energy estimate in WaveZone.md and elementary Jacobi comparison alone. No time-integrated optical shear estimate is needed. In particular this includes the zero normalized lower limit at the polynomial endpoint in that paper when the deformation is controlled on the original whole exterior.

In both conclusions one **fixed** initial coordinate ball has a complete outward boundary. For larger coordinate balls in a sequence, every inward null normal with unit initial energy stays on the dependence boundary through the crossing with the fixed boundary and for a further affine interval tending uniformly to infinity. The fixed ball may be chosen after the parameters of the criterion. The conclusion does not assume that continuation of a geodesic by itself preserves its generator property.

## 2. Exterior input and the integrated lapse error

Use [Shen, arXiv:2405.00735v2, Theorem 3.3](https://arxiv.org/abs/2405.00735v2) with the initial-size verification and the domain and uniqueness arguments in IntegrableExterior.md §1.1. We recall and check the specific inputs because the location of the initial spheres matters. Shen §2.1 (2.1)–(2.7) fixes the radial foliation in the initial data. **Both** optical functions $u,v$ have initial values $-w,w$ just after (2.6). Here choose $w$ to be the area radius of the coordinate spheres. Thus $w=|x|+O(|x|^{1-\lambda})$, with radial and outward normal derivatives tending to one. In particular one does not need to identify an optical function constructed by a terminal-slice condition with one from coordinate spheres. For area radius we use $4\pi w^2=|\mathbb S_w|$ as required by $2r=v-u$ initially in §3.1.4, correcting the missing square in (2.3) of that version.

Definition 1.2 (1.6) is a pointwise little-oh condition on the differentiated data. The initial size in (3.3) is exactly the supremum of §3.1.4, using normalized two-sphere norms and no spatial three-volume integral. The functional $J_0$ appearing separately near Definition 1.2 is not a hypothesis of Theorem 3.3. In particular, by the scaled optical and vacuum jet calculation of the cited §1.1, one can take initial size $C W^{-\lambda}$ on the exterior initialized from $w\ge W$ for all sufficiently large $W$.

Write
$$
 L_o=-\nabla u,\quad e_3=-2\nabla v,\quad e_4=2\Omega^2 L_o,\quad
 \mathbf g(e_3,e_4)=-2,\quad T_o=e_4+e_3/4,\quad
 G_o=\mathbf g+2T_o^\flat\otimes T_o^\flat .
$$
On $v\ge |u|\ge w_b$ with $w_b$ sufficiently large, the area radius $r$ of the optical sections and the frame obey
$$
 r\asymp v,\quad
 |\nabla e_3|_{G_o}+|\nabla e_4|_{G_o}\le C v^{-1}(v/|u|)^\xi ,
 \qquad (2\Omega)^{\pm2}\le C(v/|u|)^\xi .                           \tag{6}
$$
Here $\xi>0$ can be arbitrarily small, with the input end sufficiently far out. Indeed Shen's (2.13)–(2.14) have $\underline\omega=\xi_{\rm null}=\underline\xi_{\rm null}=0$ in this frame. Besides the two spherical trace main terms, all the entries for differentiating these two null vectors, including $\omega,\zeta,\eta,\underline\eta$, are in the three groups of Definition 3.1. The normalized $L^4$ estimates of Lemma 4.2 for the group and its first $r\nabla$-derivative, followed by Proposition 4.11, give exponents bounded by $\max(3\delta_0,\delta)$ in the connection bound. Choose the two losses sufficiently small. The $O_\gamma$ norm of §3.1.3 gives the area and lapse statements. Use also
$$
 \|\mathcal D\operatorname{tr}\underline\chi\|_{L^4(S(u,v))}
                         \le C v^{-3/2}(v/|u|)^\xi                    \tag{7}
$$
for the second form of $e_3$, with ordinary area and angular derivative $\mathcal D$. This is the same first scaled derivative estimate with the constant principal trace removed and the factor $O(v^{1/2})$ to unnormalize.

By uniqueness along the initial generators the optical estimates from different initial exteriors agree on their common range. In particular at each point use Theorem 3.3 with $W=|u|/2$, after taking $w_b$ large. The $O_\gamma$ bound gives the useful improvement
$$
             |\log(2\Omega)|\le C |u|^{-\lambda}\log(C v/|u|).
                                                                         \tag{8}
$$
The constants in this application of the small-data theorem are uniform under change of scale. For any fixed
$$
                   2\nu<d<\min(1,\lambda)
$$
use $\xi<1-d$. Throughout a triangle ending at $v=V$,
$$
 \int_{w_b}^V
 \sup_{\substack{|u|=y,\ y\le v\le V\\\text{all angles}}}
   \big(|4\Omega^2-1|+|2\Omega-1|\big)\,dy
                         \le C_d V^{1-d}.                            \tag{9}
$$
Indeed bound the integrand by $C y^{-d}\log(CV/y)(V/y)^\xi$ by (6) and (8). In version II take also $d<\eta$. Taking smaller $\xi$ later poses no problem. No convergence of $\Omega$ at fixed $u$ is asserted.

As in IntegrableExterior.md §1.1 the known side $\mathcal S=\{u\le-w_b\}$ is past saturated down to the initial slice in the original development. Its boundary $C_0=\{u=-w_b\}$ is the complete outgoing null sheet of a coordinate ball, with compact intersections with compact time strips. For this compactness one can parametrize the generators by time on any fixed strip. Each reaches every level, since an escaping $v$ would imply escaping initial feet of incoming generators, impossible in the compact initial causal shadow of a point just beyond an assumed endpoint. Finite optical triangles are compact in a slightly larger exterior. This proves future inextendibility of the outgoing generators as causal curves in the manifold, as well as their intersection property by Cauchy temporality. Smooth dependence on the initial compact sphere gives the stated compactness. The closed exterior is the unbounded side, as in the cited identification argument.


## 3. Proper time forces a radial band

Up to and including a possible first contact of $\mathcal S$ with the tube $|x|\le a+j t$, consider a point of this exterior and put
$$
 v=V,\quad z=u+v,\qquad w=w(x),\qquad
                 y=w-|u|,\quad v-w=z-y .
$$
Here $w$ is the initial area radius of **its normal line**. Both $y$ and $z-y$ are nonnegative by optical monotonicity. All histories below lie in the known exterior up to this time.

First follow the timelike field $e_4+\Omega^2 e_3$ backwards to the initial surface. In its forward parameter $u,v$ both increase at rate one, and its proper-time speed is $2\Omega$. By (9) the elapsed proper time is at least $z/2-C V^{1-d}$. Next use the normal line. For any causal path the angular square in the double-null metric gives $d\tau\le 2\Omega\sqrt{du\,dv}$ in differential notation. Thus the normal line satisfies
$$
 \int_0^t n(t',x)\,dt'\ \le
    \left(\int_{\rm line}4\Omega^2\,du\int_{\rm line}dv\right)^{1/2}
           \le \big((y+C V^{1-d})(z-y)\big)^{1/2}.                   \tag{10}
$$
In particular $t\le C V$. The first comparison path has proper time at most the time integral of the exterior supremum of $n$. In I these two comparisons give, uniformly as $V\to\infty$,
$$
   z\le 2 b_+ t+o(V),\qquad (b_-t)^2\le y(z-y)+o(V^2).
$$
In II the corresponding errors are $O(V^{1-d})$ and $O(V^{2-d})$ since $d<\eta,1$. On $t\asymp V$, completing the square gives in I
$$
  2b_-t-o(t)\le z\le2b_+t+o(t),\qquad
  \kappa_- t-o(t)\le y,\ z-y\le\kappa_+t+o(t),                      \tag{11}
$$
where **each** of the last two quantities lies in this interval. Indeed each nonnegative factor $a'$ of the product satisfies $a'(2b_+t-a')\ge b_-^2t^2-o(t^2)$. In II one gets
$$
  |z-2t|\le C V^{1-d},\qquad |y-t|+|z-y-t|\le C V^{1-d/2}.           \tag{12}
$$
In particular the two error sizes in (12) are $o(L)$ and $o(s^{1-\nu})$, respectively, for $t\asymp s$. This separation of the two errors permits a short time window even with a larger spatial width.

There cannot be a first contact for arbitrarily large $w_b$. Otherwise take a sequence of them. There $w\ge w_b$, hence $t\to\infty$ (if $j=0$ contact is already impossible). Also $V=w+z-y\le C(1+t)+o(V)$ and $t\le C V$, so (11) or (12) applies. But $w=y+|u|\ge\kappa_- t-o(t)$, contradicting $|x|=a+jt$ since $w/|x|\to1$ and $j<\kappa_-$. Compactness of the separating sheet on finite strips and its initial separation justify the first contact argument. Equivalently the initial exterior remains on the unbounded side until its moving boundary meets the tube. This proves (10)–(12) everywhere on the known side. The lapse hypothesis was only needed as stated. In particular we did not need a uniform bound on velocities in the transported initial coordinates.

## 4. Locating all crossings and controlling the boost

Fix a sufficiently small constant $\delta>0$ and on the sequence in question set
$$
 R=2 b_+s+\delta L,\qquad V_*=2 b_+s+2\delta L,\qquad
 I_s=[s,(b_+/b_-)s+3\delta L/b_-].
$$
All choices of small constants sent into this construction are fixed independently of $s$. Write $S_R=\{u=-w_b,\ v=R\}$. The whole sphere lies in $I_s$ with time margins $\ge c\delta L$ by (11) or (12). The reference side in $I_s$ with $v\le V_*$ lies in $\mathcal B_t$ with room to spare. In fact the same holds down to $s-c_0L$ for a sufficiently small fixed $c_0>0$. To see this, $t\asymp v\asymp s$ there and
$$
               y\le w=v-(z-y)\le V_*-(z-y).
$$
In I use (11) and $2b_+-\kappa_-=\kappa_+$, taking $\delta,c_0$ small compared to the band margin. In II the lower bound is $t-o(s^{1-\nu})$ and the upper one is $t+(2\delta+2c_0)L+o(s^{1-\nu})$. Replacing $w$ by $|x|$ costs $O(s^{1-\lambda})$. We can use, for example, half the allowed spatial margin in these estimates. Crossing points with $v\le V_*$ and times in this enlarged interval have the same room on their normal lines through additional times $c_1L$ either way inside the windows, for small $c_1>0$. This statement concerns labels and time, regardless of any foliation deformation. Choose constants so that the enlarged intervals needed here are in $J_s$.

On the specified known region, including a slightly smaller enlargement, the boost satisfies
$$
                         b=-\mathbf g(T,T_o)\le C .                  \tag{13}
$$
We include details on the near-cone part where one cannot use a uniform optical lapse bound. For $\ell=c_2 L$ with $c_2>0$ small, first consider the part $|u|\ge\ell$. Follow the normal line backwards for a length $c_3 L$ in time, $c_3>0$ small. It stays in the allowed band and window, in the known region with $|u|\ge\ell$ and $v\asymp s$. On such a segment $(2\Omega)^{\pm1}\le C$ and $|\nabla T_o|_{G_o}\le C/s$. For the latter, use $W=\ell/2$ in §2 before dropping the small size from the connection errors. The additional factor $O(\ell^{-\lambda}(s/\ell)^\xi)$ is bounded if $\xi$ is small compared with the positive power defining $L$. For the former use (8).

Along this normal segment
$$
 \frac{dz}{dt}\ge c b,\qquad
 |d\log b|\le C\big(S^{-1}\,dt+s^{-1}dz\big).                        \tag{14}
$$
The first inequality follows from $dz=-\mathbf g(L_o+e_3/2,\cdot)$, the lapse bounds and the comparison in the optical frame. The second follows by differentiating the scalar product, using (3), observer comparison $|T|_{G_o}+|T_o|_G\le Cb$ and the connection bound. In I the total change of $z$ is $O(s)=O(L)$, in II it is $O(L)$ by (12) since $s^{1-d}=o(L)$. Thus the integrated logarithmic change is bounded and the mean of $b$ over this segment is bounded. This proves (13) here.

For $|u|<\ell$ use the incoming $e_3$ ray from $u=-\ell$ at the same $v$. All of this short optical segment lies in the band with time in $J_s$, and its elapsed coordinate time is $O(S)$. In I its starting time is at least $b_-s/(2b_+)$ **with a fixed multiple of $s$ to spare**, after reducing $c_0,c_2$, by (11) and $v\ge2b_-(s-c_0L)-o(s)$. Here comparability of time to $s$ at the starting point follows first from $z=v-\ell\asymp s$ and $z\le2b_+t+o(v)$. Throughout use $w=y+|u|$ and (11) with $\ell$ small compared to the margin. In II the time change is $\le\ell/2+o(L)$ by (12), with comparability obtained first in the same way, and use $w=y+|u|$ in (12). Thus the starting point also admits the preceding normal-segment proof for $|u|\ge\ell$, allowing the extra short backward time by choosing $c_3$ small. Along the incoming ray
$$
      |d\log b|\le C\big(S^{-1} dt+
                 v^{-1}(v/|u|)^{2\xi}\,du\big)
$$
by (6), (3) and the parameter $\Omega^2du$ for $e_3$. The first term has bounded integral by the time comparison, and so does the second for $2\xi<1$. This proves (13). All constants can depend on the fixed parameters, including the band width. No integration of $H$ over the history from time zero to this window has occurred.


## 5. A collar with a common time function

On normal lines crossing $C_0$ denote their crossing values of $t,v$ by $c,\bar v$. Define signed proper time and a second function by
$$
 h=\int_c^t n(t',x)\,dt',\qquad f=\bar v+C_* h .
$$
Use these only for crossings with $v\le V_*$ and $c$ in the range in §4, or for their local smooth extensions. The coordinates of crossings are smooth by transversality and are single valued by achronality. In particular $Th=1$, $T f=C_*$. Exactly at the crossing,
$$
                  dh=\frac{du}{T(u)},\qquad
                  df=dv+(C_*-T(v))dh .                              \tag{15}
$$
By (13), $T(v)$ is bounded above and below by positive constants. The future-increasing null covectors $dv,dh$ have bounded $G$ norms and a uniformly negative scalar product. Indeed the optical lapse cancels in $du/T(u)$ leaving the covector of $e_4$ divided by $-\mathbf g(T,e_4)$. Hence for a sufficiently large fixed $C_*$, $df$ is uniformly timelike at the crossing. The bounds persist for a collar with $|t-c|=o(L)$ on the permitted lines. For $F=h,f$ one has
$$
             \nabla_T dF=-dF\circ\nabla T
$$
since $TF$ is constant. Use (3) with the lapse bounds, and $\nabla_T G=O(S^{-1})$ in the observer norm. In particular, for future causal vectors on this collar
$$
          c' dt\le df\le C' dt,\qquad
          \big||\mathcal D h|-1\big|\le C |h|/S,                     \tag{16}
$$
with spatial gradient in the last estimate. The last inequality also follows by transport of the nullity defect of $dh$.

Choose a power $D_0=s^\rho$ strictly between $\sqrt S$ and $L$ in the sense $\beta/2<\rho<\min(\beta,1-\nu)$, and set $D(t)=D_0\exp(-C_0(t-s)/S)$, comparable to $D_0$ on $I_s$. Use a nonincreasing smooth cutoff of $h/D(t)$ equal to one through $1/2$ and zero from 1 onwards, continued by one in $\mathcal S$. It has nonpositive derivative along future causal paths on its transition since
$$
 \partial_t (h/D)=(n+C_0 h/S)/D\ge n|\mathcal D(h/D)|
$$
for $C_0$ large by (16). Use also a smooth nonincreasing cutoff of the continuous function
$$
             V=\begin{cases}v&\text{in }\mathcal S,\\
                              f&\text{on the inner collar},
                \end{cases}
$$
equal to one through $R+\delta L/4$ and zero from $V_*$ onwards, with derivative bounded by $C/L$. Denote the product by $\phi$.

More precisely, on the inner side apply the formula only where the line has crossed, $c>t-c_4L$ and $\bar v<V_*$, for $0<c_4$ small as in §4. Extend the product by zero elsewhere. At $c=t-c_4 L$, the lapse lower bound on this line gives $h\ge c'c_4 L>D(t)$. At $\bar v=V_*$ one has $f\ge V_*$. Limits of the indicated crossings are crossings by compactness on finite time strips. This proves the extension is locally Lipschitz, also across $C_0$ by agreement of the traces. No bound on $\nabla T$ is needed outside the specified band. The support on the whole time interval is compact by the compact optical triangle and the compact part of its flow collar. We have
$$
 0\le\phi\le1,\qquad |\nabla\phi|_G\le C(D_0^{-1}+L^{-1}),\qquad
 \operatorname{supp}\phi(t)\subset\mathcal B_t\quad (t\in I_s).        \tag{17}
$$
Here on the known side use $|dv|_G\le C$ from (13). The cutoff is nonincreasing on every future causal path in this slab, by the two derivative signs and continuity. For instance on a causal path the composition is absolutely continuous and its derivative on the interface agrees almost everywhere there with the derivative of the common tangential restriction. All integrations with this cutoff use at most its first weak derivatives.

The spacetime volume of the support is at most $C s^2 L^2$. On the known side $v\asymp s$ and the allowed $v$ interval has length $O(L)$, with $|u|\le C L$ by (11) or (12). Integrate the density $C\Omega^2 r^2\,du\,dv$ after angular integration, using the uniform envelope (9) to bound the lapse integral by $C L$. On the flow collar its density at the sheet in proper time is $|\mathbf g(T,e_4)|$ times area times $dv$, for a $v$ interval of length $O(L)$. This follows in II from (12) applied at the crossings, in I directly. The normal volume distortion is bounded by integration of $\operatorname{div}T$ through proper time at most $D_0$. This proves the volume bound.

We will use boxes about $S_R$ with $G$ uniformly comparable to Euclidean in coordinates $(t,\bar v,y^1,y^2)$. Here the $y$ are initial angles multiplied by $R$, transported first along the incoming generators to $S_R$, then along $e_4$ on $C_0$, then along $T$ like $\bar v$. On each disk of radius $cR$ in the starting angular coordinates the induced metric on $S_R$ is uniformly comparable by integrating the incoming shape as in WaveZone.md §3 using (6). The comparison persists for $|v-R|\le C\sqrt S$ on $C_0$ by (6), and its crossing time has bounded differential by (13) and the lapse bounds. The projection of a vector tangent to a null hyperplane along $T$ to $T^\perp$ retains at least $1/\sqrt2$ of its $G$ length. This is precisely the spatial differential of the labels at a crossing for a fixed time slice. Thus the coordinate comparison there is uniform and persists on boxes of any fixed multiple of $\sqrt S$ about the central point, by integrating $\partial_tg=-2nk$ for times $O(\sqrt S)$. The boxes lie in $I_s$ and the plateau $\phi=1$, since $D(t),L$ are much larger than $\sqrt S$, and on the known part $v$ is at most its value at the crossing along the same normal line. The use of (3) and the lapse bounds here follows already from the label margins in §4.

## 6. Curvature propagation and the optical estimates

For a violation of the second inequality in (4), we need to turn the spatial bound into a pointwise one near the crossings. Apply (11)–(15) of WaveZone.md §5 with length unit $\ell=\sqrt S$. We record the scaling and endpoint details. The local proof in that section uses a time interval of rescaled length $l\ge1$ with uniformly bounded lapse and reciprocal on the support, rescaled derivative bound $H_*=(1+K)\ell/S\le1$, $|\nabla\phi|_G\le1$ in rescaled units and the causal derivative sign. These hold by (17) for large $s$. Take intervals of comparable physical lengths $cL$ partitioning $I_s$, with a fixed sufficiently small $c$. A bounded number suffices, since $|I_s|\asymp L$. The rescaled product $lH_*$ is sufficiently small. In particular the volume comparisons along all positive cutoff portions in the proof there are uniform.

For precision, the spatial integration by parts with exponent $p>2$ in (12) there can use the regularization $(F_j^2+\epsilon^2)^{(p-2)/2}$. For $2<p<4$ the two paired factors give $F_j^2(F_j^2+\epsilon^2)^{(p-4)/2}\le(F_j^2+\epsilon^2)^{(p-2)/2}$. Take limits on the compact support. In the proper-time maximal estimate the positive cutoff on a normal line is a single interval by monotonicity. For a point of value $\phi_0>0$, take the direction in which at least half the rescaled coordinate time interval is available. A proper-time segment of length $c'\phi_0$ is available using $c'<\min(1/2,\inf n/2)$ on the support. It cannot leave $\phi\ge\phi_0/2$ by the rescaled derivative bound. Thus the time-slot argument including the endpoints and the curl estimate there apply unchanged. Neither this step nor the flux inequality requires second derivatives of the cutoff.

The averaged support volume $\mathcal V$ in those units is at most $C s^2 L/\ell^3$ by §5. The physical slice norm is multiplied by $\ell^{m+1/2}$ in rescaled units. Consequently (15) there and absorption on each piece give
$$
 M_m:=\sup_{t\in I_s}\|\phi^{m+1}F_m(t)\|_{L^2(g(t))}
 \le C_m\left(\|F_m(s)\|_{L^2(\mathcal B_s)}
                         +\frac{s\sqrt L}{S\ell^{m+1}}\right).        \tag{18}
$$
All constants here can depend on the fixed window, deformation and lapse parameters. This is a bounded number of energy steps, even when $s/S$ tends to infinity.

The local interpolation (17) of WaveZone.md applies on the inner halves of the uniform comparison boxes in §5, in physical units, with
$$
              F_0\le C_m\left(\frac1{S r'}+(r')^{m-3/2}M_m\right),
                       \qquad 0<r'\le 1 .                            \tag{19}
$$
Indeed the four-ball curl estimate there uses $H\le K/S$, and the straight-path average uses only the uniform local metric comparison and $m\ge2$. Thus a violation of either bound of (4) gives
$$
                    F_0\le\exp(S^{1.002})                            \tag{20}
$$
in these boxes. For the supremum alternative this holds directly. For the other one take $r'=1$ and use that a polynomial in $s$ is absorbed since $\beta>0$. No assumption about the curvature inside the band before time $s$ has been made.

Here are the precise inputs to the optical argument of IntegratedOptics.md §§2–7. Replace its large parameter by $S$ and its initial cut by $S_R$. We do not use any of its former placements or its choice $R=S^{1+2\xi}$. The complete local hypotheses after placement are as follows.

* The inward normal sheet reaches the cut on the actual boundary without focal points or competing labels, by past saturation, optical monotonicity and the known foliation. The velocity $P=e_3$ there has the initial normalization factor $2N(w)$ times $T-N$, with $N$ the outward unit spatial normal on the rim. Both this factor and its reciprocal are uniformly bounded. Also $a_1=-\mathbf g(T,P)$ and its reciprocal are bounded at the cut by (13).
* In the boxes of radius comparable to $\sqrt S$ we have (20) and $H\le K/S$. The local frame construction of OpticalShear.md §2 gives an orthonormal frame starting with $T$ with connection bounded in $G$ by $C(S^{-1/2}+S^{-1}\log(2+\exp(S^{1.002})))\le S^{0.003}$ on smaller boxes. It only needs a uniform coordinate comparison there. For $p=P/a_1=\partial_\tau$, $|\tau|\le D=S^{4\theta}$, $\theta=10^{-5}$, each generator exists, has $dt/d\tau=1/n$ and stays inside its box. Indeed $|p|_G=\sqrt2$ and $|\partial_\tau\log a_1|\le 2K/S$, so ordinary continuation applies on the compact subboxes. The negative range is on the known sheet.
* On this negative range the shape of $p$ on the screen is bounded by $C s^{-1+\xi}$, and both null normals at zero have angular derivatives in unit directions bounded by the same amount by (6), (13). For the negative range $v=R$ and the boost bound persists by §4, or by the time-energy bound for $P$ and (6). The trace of the affine shape at zero has oscillation $\le C s^{-3/2+\xi}r'^{1/2}$ on initial disks of radius $r'\le1$ by (7), two-dimensional Morrey and the uniform angular charts. All these bounds are at least as good as $S^{-1}$ with an arbitrarily small prescribed power loss in $S$, by taking $\xi$ small depending on $\beta$. All spatial packet and initial disk margins in that proof fit since $R\asymp s\ge S$ up to a constant.

The estimates in those sections are local in these hypotheses. In particular the initial metric comparison, differentiated coframe bounds, two curl formulas, angular and temporal tests and Raychaudhuri bootstrap use no evolution estimates at any earlier time, except on the stated negative segment. Applying the improvement of (5) of that paper gives immersion for $-D\le\tau\le D$, with uniformly comparable angular metric on the parametrized cuts and a uniform bound for the $G$ norm of the image of unit initial variations. For the latter use (6) there with the now uniform initial comparison, integrating $|C|+K/S$ along the rays by Cauchy–Schwarz and the small integrated squared-shape bound. The derivative in the time direction is $p$.

For the independent proof of Theorem 2, (18) in I gives $M_m=o(s^{m-3/2})$, since the additive error is $O(s^{-m/2})$. Use $r'=A_s/s$ where $A_s\to\infty$ so slowly that $A_s^{m-3/2} M_m/s^{m-3/2}\to0$ and $A_s=o(s)$. Equation (19) gives $F_0=o(1)$ on all the boxes. Choose $D\to\infty$ slowly with $D^2\sup F_0=o(1)$ and $D=o(\sqrt s)$. Use affine length $l$ from the crossing, both signs, with velocity $P$. Through $|l|\le D$, the observer comparison of parallel frames is uniformly bounded by integrating $H$, and the velocities stay uniformly bounded above and away from zero. Each unit initial angular variation $e$ gives a Jacobi field differing from parallel transport of $e$ by at most $C D s^{-1+\xi}+C D^2\sup F_0=o(1)$, by the twice integrated Jacobi equation and absorption. This supplies the same immersion and comparison conclusions on this parameter range, including the uniform bound for variations, without (20) or the optical argument.


## 7. Controlling the other arrival

We finish both proofs together. Choose a positive $d_s\to\infty$ with $d_s=o(D)$, for example $\sqrt D$. The admissible time after crossing will be at least a fixed multiple of $d_s$ in the initial unit normalization. Suppose a ray from $p'\in S_R$ is met at $q$ on its segment of parameter length $d_s$ by another generating ray. Use $\tau$ for Theorem 1 and $l$ for Theorem 2. At the crossing uniqueness already holds. Strictly afterwards the point is off the known side by transversality and past saturation. Hence the other generating ray has passed its crossing $p\in S_R$ too.

Both crossings and $q$ lie within $I_s$ by the margins and the speed bounds. The whole other segment is then in $I_s$ by temporality. It is on the plateau of $\phi$, since $\phi(q)=1$ and $\phi$ is nonincreasing to the future. In particular it remains in the inner collar after the crossing, **regardless of its a priori length**. By (16), since $f(p)=f(p')=R$,
$$
     c'\big(t(q)-t(p)\big)\le f(q)-R
                \le C'\big(t(q)-t(p')\big)\le C d_s .
$$
Thus the other segment too has length at most $C d_s$ in $\tau$ and in $l$, by the lapse and the time-energy inequality along it. The two labels on $S_R$ have distance $O(d_s)$. To see this in one chart, follow the second arc backwards from $q$, in the box of §5 at $p'$. The time bound and uniform comparison imply displacement $O(d_s)$ all the way to $p$, by first exit since $D=o(\sqrt S)$. Its $\bar v$ label there is $R$. The uniform chart on $S_R$ and the straight angular segment give the stated distance. The comparison has used no derivative of the curvature or of the arrival map.

For clarity we give the inverse projection argument of IntegratedOptics.md §8 in this setting. About the first parameter point take a parameter ball of radius $cD$ with fixed small $c$, using the angular coordinates of §5 and the ray parameter. The negative segment in §6 ensures room on both sides. The mapped packet stays in the same box by the speed and initial chart comparisons. Project to the three spatial coordinates $(\bar v,y)$ along $T$. This square map has differential and inverse differential bounded by a constant. Indeed a parameter tangent with components $(a,Z)$ has image $aP'+Y_Z$ before projection, with $P'$ the ray velocity, $|P'|_G\asymp1$ and $|Y_Z|_G\le C|Z|$. Its Lorentz square is the cut metric on $Z$, comparable to $|Z|^2$, by null orthogonality. Hence its $G$ length controls both $|Z|$ and $|a|$. Projection retains at least $1/\sqrt2$ of that length by nonnegativity of the Lorentz square. The box comparison proves the differential claim.

Lift radial segments in the image from the central projected point by the inverse differential. This gives an inverse branch over a ball of radius $c'D$ for sufficiently small $c'>0$, since all lifts remain inside the parameter ball. The branch is smooth by ordinary differential equation dependence. The straight segment joining the two proposed parameter points has length $O(d_s)$, hence projects inside this image ball. By local uniqueness it must coincide with the branch applied to its projection. Equal endpoint projections would give equal parameters, a contradiction. This rules out even arbitrarily close distinct labels.

Finally the dependence boundary above the open ball is the achronal boundary of the chronological future of its closed initial complement. Each boundary point is reached from the complement by compactness of initial causal shadows, by a null generator starting orthogonally and inward at the rim, since otherwise it admits a timelike shortcut. A last boundary point on one of the short segments would have a local immersed null branch and no other generating arrival. Nearby boundary points must come from this branch. In fact their generators lie in the compact causal slab between the initial surface and a point just to the future. On this slab the smooth lapse, reciprocal and deformation have finite bounds. The time-energy inequality bounds velocities and reciprocal speeds for the unit initial normalization, giving a limiting generator to the last point for any contradicting sequence after extraction. Its label must agree and its parameter is then fixed by temporality. Local invertibility is a contradiction. The local branch and the boundary are both graphs along a timelike flow, so they agree near that point, excluding a last point. This proves both theorems since the initial normalization factors are uniformly bounded above and below.

## 8. Consequences and limits of the test

To apply LapseEnergy.md to version I, the cutoff in that paper needs a slight check because we have dropped the global exterior inverse-time estimate. Under either additional global condition in Theorem 1, $H$ is bounded on the lapse-controlled exterior. Use its cutoff between $v=s^2$ and $2s^2$ for times $0\le t\le s$. On this transition $z\le 2 b_+t+o(v)=o(v)$ uniformly by §3, hence $|u|\ge v/2$ for large $s$. On each past normal segment here $\Omega^{\pm1}\le C$ and the connection bound is $C/v$. Use (14) with the first term replaced by $C\,dt$ on the last unit time interval. If $t<1$ start with the bounded initial comparison. Otherwise $b$ is within a fixed factor of its mean on that interval. We have in fact $z\le Ct$ in this region by the first comparison path, since its whole optical history has $\Omega$ bounded below. Thus $b\le C(1+s)$ by integration of $dz/dt\ge c b$. Consequently the outer cutoff has uniformly bounded $G$ derivative, supported where $n$ and its reciprocal are bounded. This is precisely the derivative hypothesis for both choices of the weight in LapseEnergy.md. The sheet through $t=s$ has $v\le C(1+s)$ and the cutoff is one also on $\mathcal B_s$ by $v\le w+z$ and the same comparison with $o(v)$ absorbed. All its labels lie initially within a ball of radius $C s^2$ by $w\le v$ or earlier crossing. Thus the energy proof there gives $\|F_2(s)\|_{L^2(\mathcal B_s)}\le C\exp(C(1+s))$, contradicting (4) for $S=s$ on any such sequence.

A more general consequence is available if one has a subexponential energy estimate on the slab of the right order for (4). A fixed exponential in $s$ does **not** by itself imply the conclusion in version II when $1.001\beta<1$. Also the hypotheses must refer to the normal transport of the original labels. Replacing them by arbitrary coordinate bands could make the stated comparison false. The shrinking widths are permitted by the rate in (9) and lapse convergence. A lapse merely bounded between constants need not locate even the Minkowski cone at speed one, as constant time rescaling shows.

The criterion is an a posteriori result. The initial end hypothesis and the actual vacuum evolution enter essentially, and the lapse and deformation assumptions are not proved for generic initial data. There is no conclusion about the presence of a trapped surface from failure of one of the sufficient conditions. The nonflat one-ended radiating example of WaveZone.md §8 has a lapse converging to one on the whole future at a rate $O(t^{-1+\epsilon})$ for prescribed small $\epsilon>0$ by (22)–(23) there and the wave coordinate bounds. It illustrates that the bands may contain outgoing radiation. Small-data completeness itself is already known.
