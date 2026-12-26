# A characteristic obstruction to smooth formation of a vacuum profile

[Shlapentokh-Rothman, §4.5, questions 1–2](https://doi.org/10.5802/crmeca.284)
asks about stability of vacuum naked singularities and formation from
smooth data. A possible mechanism is convergence of smooth collapse to
the [known self-similar interior](https://arxiv.org/abs/2204.09891)
on compact subsets. The transverse behavior on the incoming cone is
then quite unconstrained. Even first derivatives of the smooth metrics
could grow in a thinner and thinner layer invisible on every compact
subset. Passing to a limit on compact subsets and observing that the
model is singular across its past cone does not exclude this mechanism.

[Solution.lean](Solution.lean) proves **one exclusion theorem** for
four-dimensional smooth vacuum spacetimes. In a whole characteristic
layer we impose size bounds on the two null second fundamental
forms, the nonaffinity and the value of $F$ only on one interior cut.
The incoming end has a per-ray normalization. The proof obtains
quantitative bounds between that cut and the null face.
It uses the vacuum equations in both null directions, including the
mixed Ricci equations. The inputs on the layer are detailed below.

The [paper application](#comparison-on-compact-interiors) rules out
convergence to a sufficiently small fixed member of the published
family on compact interior sets in a common marking, subject to
angular regularity. In one version the only uniform regularity through
the layer is angular regularity and ellipticity of the screen metric.
There is no required rate of convergence in scale. This leaves open
angular concentration, changes of marking, other profiles and the
generic completeness problem for asymptotically flat vacuum data.

## Formal theorem

[Claim.noInteriorProfile](Statement.lean) uses any smooth Lorentzian
metric with Levi-Civita connection and Ricci tensor zero. Use a region
in a chart, a smooth unit observer $T$, two weights $h,s$ and a smooth
cutoff $\phi$ as in the [directional theorem](../VacuumSimilarityRigidity/README.md).
In particular $0<h\le1$, $s>0$, $0\le\phi\le1$, $1-\phi$ is compactly
supported in the chart and $\{\phi>0,s\ge a\}$ is relatively compact
inside the region for every $a>0$. Fix $0\le c<1/12$. In the core
$\nabla h-T$ and $\nabla s$ are future causal and
$h|D_XT|\le c[-dh(X)]$ on the future causal cone.

On the open collar use
$$
 r=-u,\quad u\le w<0,\quad r\le 1/16,\quad
 q=-w/r=z^4,\quad z>0,\quad h=\sqrt r+\sqrt{-w},\quad s=uw .
$$
Use $g(L,R)=-2$, $L,R$ null, $T=(L+R)/2$,
$R^\flat=-2\,du$ and $L^\flat=-2(dw-F\,du)$. For $q>d^4$ impose
$$
 |F|\le cq/16,\qquad
 r|D_LT|,\quad r\sqrt q\,|D_RT|,\quad rz|D_eT|\le c/16
$$
for unit screen vectors $e$. On $0<q\le d^4$, the proof recovers
the relative lapse bound, the $L$ rate and the weighted screen rate.
The weighted torsion hypothesis below already implies the $R$ rate
since $r|D_RT|=|\tau|$ and $z^2|\tau|\le\sqrt{\varepsilon z^3}$.
The unweighted torsion estimate needed for the $L$ rate is new here.

### The layer

The layer may continue a little past the regular base to include full
generators. See the [connection table](Statement/Spin.lean), [frame](Statement/Frame.lean),
[screen conditions](Statement/Screen.lean) and [coordinate boxes](Statement/Layer.lean).
For orientation, in ordinary affine coordinates write
$$
 g=-4\,du\,dw+4F\,du^2+
   \gamma_{ij}(d\theta^i-b^i du)(d\theta^j-b^j du),
 \qquad R=\partial_w,\quad L=\partial_u+b+F\partial_w .
$$
Write $U=rR,\ V=rL$. All screen lengths use units of $r$.
Use the scaled optical endomorphisms $A=r\chi_R$, $B=r\chi_L$,
where $\chi_N$ is half the angular Lie derivative with an index raised.
Let $a,l$ be the traces, $S,H$ the trace-free parts,
$X=|A|^2$, $Y=|H|^2$, and $\kappa=UF$. Set $G=r^{-2}\gamma$,
$\beta=rb$ in angular coordinates. In this notation the torsion
one-form is $\tau=G(U\beta,\cdot)/4$. Let $K,\nabla$ be the Gaussian
curvature and angular connection of $G$. In Lean the frame is
$U,V,re_1,re_2$, with the prescribed scalar products and **actual**
covariant derivatives on neighborhoods. This fixes all these scalars
using the smooth spacetime geometry. The screen rotation coefficients
are $\omega_i$ in row $i$ of the table, indexed from zero.

Here is the gauge calculation behind the table imposed on the frames.
First omit the scaling by $r$. The metric dual of $R$ is closed,
so $g(D_XR,Y)=g(D_YR,X)$ and $D_RR=0$. The exterior derivative of
$L^\flat$ is $2dF\wedge du$, zero on two screen vectors. Hence both
optical forms are symmetric. The two null vectors have constant
pairing. Put $D_RL=2\tau^\sharp$ in these units, where
$\tau=b_w^\flat/4$. Indeed $[R,L]=b_w+F_wR$, and
$g(D_RL,e)=g(D_eL,R)=-g(D_e R,L)=-g(D_L R,e)$ by the two dual
identities. The null pairings of $D_RL$ vanish. The remaining
components follow by the same identities,
$$
 D_LR=-F_w R-2\tau^\sharp,\quad D_LL=F_w L-2\nabla_\gamma F,\quad
 D_eR=\tau(e)R+\chi_R^\sharp e,\quad
 D_eL=-\tau(e)L+\chi_L^\sharp e .
$$
For example $g(D_e R,L)=g(D_LR,e)=-2\tau(e)$.
Metric compatibility determines the normal components of $D e_i$,
leaving one skew screen rotation per direction. Rescale all four
vectors by $r$. Only $V$ differentiates $\log r$ nontrivially,
with value $-1$. This yields the stated coefficients, including the
repeated occurrences of the same scaled torsion. Lean uses the actual
covariant derivative identities as part of the gauge.

Take $0<d\le\varepsilon$, $10^8\varepsilon\le 1$ and
$10^6\varepsilon\le c$.

* Every point lies on a full $U$ segment from $z=d$ to $z=0$,
  excluding the latter endpoint. Along each segment separately,
  $$ Uf=a,\qquad e_*=Vf,\qquad f,\ e_*,\ qa,\ F\longrightarrow 0 . $$
  Thus $m=\exp f$ is area density relative to the face along that ray.
  There is no uniform convergence hypothesis, even for $f$.
* At the cut $z=d$ require
  $d^2 X\le\varepsilon^2$, $|l+2|\le\varepsilon$,
  $Y\le\varepsilon^2$, $|\kappa|\le\varepsilon$, $|F|\le d^4$ and
  $|\tau|\le\varepsilon$.
* On the layer require
  $$ z|\tau|^2,\quad z|K|,\quad z|(\nabla\tau)_{ij}|,\quad
     z|\tau\cdot\nabla f|\le\varepsilon . $$
  Use the angular coordinates described next. There is no size test
  on $\nabla F$ and no parallel screen requirement.
* The vector $V+(q-F)U$ admits arbitrarily long forward segments on
  the cut. From each point $V$ admits forward segments in the layer
  up to any given time or the cut, whichever comes first. Reaching
  the cut in finite time is **proved**.

### Local angular coordinates

At any point of depth $z$, put $Z=\min(2z,d)$, $T_*=Z^4-z^4$.
Use angular coordinates $s',n$ on a rectangle of sides $2z^2,z^2$
starting at $(0,0)$. Transport by $U=\partial_t$ on $[0,T_*]$
so the running depth has fourth power $Z^4-t$. The point in
question is at $(T_*,0,0)$. These coordinates may be chosen afresh
for every point. Write $E_2,E_3$ for the two scaled screen vectors.
Require
$$
 \partial_{s'}=b_1 E_2,\qquad
 \partial_n=k E_2+m_1 E_3,\qquad
 1/2\le b_1,m_1\le2,\qquad |k|\le2 .
$$
At the terminal corner take $k=0$ and $E_3$ in the direction of
torsion if nonzero. Denote the components of $\tau$ by $P,Q$,
those of $A$ by $A_{11},A_{22},y=A_{12}$. The coordinate
commutators in this frame read
$$
 \omega_0=y,\quad
 U b_1=b_1 A_{11},\quad U m_1=m_1 A_{22},\quad
 U k=k A_{11}+2m_1 y,\quad
 \partial_{s'}k-\partial_n b_1=b_1 m_1\omega_2 .
$$
The first four follow by equating $D_U\partial_i$ with
$D_{\partial_i}U$. The last is the $E_2$ component of the angular
commutator. Lean takes the displayed kinematics on parametrized
patches, with the last equality needed only on the line below.
It does not need global injectivity of these maps. The additional
angular tests are as follows.

* Along $n=0$, $0\le s'\le z^2$, assume $z\omega_2^2\le\varepsilon$.
  In each of the last two angular derivatives in the displayed equation,
  the absolute error of a forward difference **quotient** of step
  $z^2$ is at most $\varepsilon z$. The angular derivative
  $\partial_{s'}\omega_0$ is continuous on this rectangle in $(s',t)$.
* At the terminal corner the two angular forward difference quotients
  of $F$ at that step have error at most $\varepsilon/16$.

Uniform angular $C^2$ bounds on a uniformly elliptic metric in
transported coordinates give $O(z^2)$ errors for the coframe.
An angular $C^{1,\alpha}$ bound on $F$ gives $O(z^{2\alpha})$ errors.
No norm of an angular derivative of either null second fundamental
form is required.

### Conclusion

Take pairwise disjoint images of the closed unit ball under inverse
charts in $\{\phi=1\}$ in the region. The charts extend across the
balls and have uniformly bounded eccentricity in the observer metric,
as specified by [RegularScale](../VacuumSimilarityRigidity/Statement/Region.lean).
For each connection array in $L^2$ with nonzero distributional
curvature on the open ball there is a positive radius such that
eventually the chart Christoffel arrays avoid that neighborhood in
the maximum of the component $L^2$ distances. The radius is fixed
before the spacetime, the layer width and the eccentricity constant.
Any nondegenerate $C^2$ metric obtained by $C^1$ convergence of
constantly rescaled metrics has zero full curvature on the open ball.
There are no symmetry, small curvature, model equation or extension
assumptions on the limit.

The private proof `round_example` in [Solution.lean](Solution.lean)
checks the joint hypotheses on a spherical Minkowski cone. It includes
the physical connection of [the round frames](RoundConnection.lean),
[all three flows and their end conditions](RoundRays.lean), the axis,
disjoint samples meeting the optical side at every scale and a metric
limit. The [stereographic coordinates](RoundCoordinates.lean) and
[full local boxes](RoundBox.lean) are verified in the same example.
Every $0<r<1/32$, $0<q\le d^4$ occurs on the physical side
inside the layer. The samples can be away from this thin part, as in
the application.

## How the vacuum equations close the estimate

[FrameCurvature](FrameCurvature.lean) computes curvature from the
moving frame, contracts Ricci and uses pair exchange on the screen.
[VacuumEvolution](VacuumEvolution.lean) proves the following equations
on a `ScreenLayer`. This part and the optical estimates through step 4
below need **none** of the coordinate box estimates or the initial
torsion bound. This separation matters in the
comparison on compact sets.

Write $C=S:H$, $W_\pm=-2K+2|\tau|^2\pm2\operatorname{div}\tau$,
$Z=2K-6|\tau|^2$, $J_\pm=(2\tau\otimes\tau\pm2\operatorname{sym}
\nabla\tau)^{\rm tf}$ and $B_*=2H:J_+$. Then
$$
\begin{aligned}
 Ua&=-X,& Ul&=-al+W_+,& U\kappa&=al/2-C+Z,\\
 UY&=-aY-lC+B_*, & Va&=-(1+\kappa+l)a+W_-,\\
 VX&=-(2+2\kappa+l)X-la^2/2-aC+aW_-+2S:J_- .
\end{aligned}
$$
Here $Uq=-1$, $Vq=q-F$. The bracket is
$[U,V]=(1+\kappa)U+4\tau^\sharp$, so
$U(e_*-l)=Q_*=4(\tau\cdot\nabla f-\operatorname{div}\tau)$.
In particular there is no angular derivative of a null second
fundamental form in this system. One has $C^2\le XY$ and
$$
 z\max\{|W_\pm|,|Z|,|Q_*|\}\le16\varepsilon,\quad
 z|B_*|\le32\varepsilon\sqrt Y,\quad
 z|aW_-+2S:J_-|\le64\varepsilon\sqrt X.
$$

1. **Area recovery.** Along a ray use $y=1-t=z/d$, $0\le t<1$,
   $d/dt=\lambda U$, $\lambda=4dz^3$. Set $n=1/m$,
   $D=1-n<1$ and $P=f+qa$. Raychaudhuri gives
   $\dot P=-\lambda q X$ and $P\to0$, so $P\ge0$. Monotonicity of $a$
   and the cut bound give $qa\le2\varepsilon^4 y^4$, $n\le2$ and
   $m(t)\le2m(s)$ for $t\ge s$. Now $(ml)^\cdot=\lambda m W_+$
   keeps $ml$ bounded on each individual ray. Hence
   $e_*-l+ml\to0$ and its derivative is $\lambda(Q_*+mW_+)$.
   Estimating from the face and dividing by $m$ yields
   $$ |ne_*+lD|\le256\varepsilon^4 y^3 . $$
   On the cut the cylinder derivative of $D$ is therefore at least
   $-lD-264\varepsilon^4$. If $D>\varepsilon^2$, the excess grows
   at least at its own rate for arbitrarily long time, impossible since
   $D<1$. Propagating $m,ml$ now gives $|m-1|\le6\varepsilon^2$,
   $|l+2|\le6\varepsilon$ and $P\le4\varepsilon^2$.
   See [AreaFlux](AreaFlux.lean) and [AreaDeficit](AreaDeficit.lean).

2. **One-sided control despite possible concentration.** Put $I=mY$,
   $E=-\dot P\ge0$. The identity $\lambda y=4q$ and Cauchy's inequality
   applied to $\dot I=\lambda m(-lC+B_*)$ give
   $$ y\dot I\le I/2+72 y E+\varepsilon^4,\qquad
      y\dot I\le yI/2+72 E+y\varepsilon^4. $$
   The first bounds the derivative of $y(I+72P)$ by $\varepsilon^4$,
   giving $yY\le600\varepsilon^2$. The term $C$ can still be large.
   [Lapse](Lapse.lean) eliminates it exactly,
   $$
   U\left(\kappa+l/2-Y/l\right)
       =Z+W_+/2-B_*/l+W_+Y/l^2 .
   $$
   With $yY\le1$ the $t$ derivative costs at most $512\varepsilon^4$.
   Since $l<0$, this gives $\kappa\le7\varepsilon$ without yet bounding
   $Y$ uniformly. From $F\to0$ we get $F\ge-7\varepsilon q$ and
   $Vz\le z/2$.

3. **A quantitative end estimate.** Along $V$, $VD=ne_*$. Wherever
   $D-\varepsilon^2(z/d)^2>0$, its derivative dominates a fixed positive
   multiple of the excess by the drift estimate, $l\le-7/4$ and
   $Vz\le z/2$. Either the curve reaches the cut and contradicts step 1
   or this contradicts $D<1$. Thus $P\le3\varepsilon^2 y^2$, using
   $f\le m-1=mD$. The second inequality of step 2 now bounds the
   derivative of $(2-t)(I+72P/y)$ by $434\varepsilon^2$.
   [SharpShear](SharpShear.lean) gives
   $Y\le2048\varepsilon^2$, $|\kappa|\le8\varepsilon$,
   $|F|\le8\varepsilon q$ and $Vz\ge z/5$.

4. **Outgoing shear.** Every $V$ trajectory must now reach the cut.
   Above $32768\varepsilon^2$ the $V$ derivative of $z^2X$ dominates
   one sixteenth of its excess over this threshold. Indeed the weight
   contributes at least $2z^2X/5$, the term $-la^2/2$ has favorable
   sign and the loss from $aC$ is at most $64\varepsilon X$ before
   weighting. This contradicts the cut data. Thus
   $z^2 X\le32768\varepsilon^2$ by [Recovery](Recovery.lean).

5. **Mixed Ricci on an angular rectangle.** A direct differentiation
   of the shear in an angular direction would lose control. Instead
   [TorsionForce](TorsionForce.lean) uses $R_{03}=0$ in the transported
   frame. On the line $n=0$ it gives the balance law
   $$
     \partial_t[b_1(Q+\omega_2)]
       = \partial_{s'}\omega_0-2b_1(A_{22}Q+yP).
   $$
   Put $M=\varepsilon/z\ge1$. Across the short strip each optical
   entry is at most $256 M$ by step 4, and $|\tau|^2,\omega_2^2\le M$
   on the line. Since $T_*\le16z^4$, the kinematic equations give
   changes in $b_1,k,m_1$ of at most $32768\varepsilon z^3$
   by [GridTransport](GridTransport.lean). Take differences of
   $\partial_{s'}k-\partial_n b_1=b_1m_1\omega_2$ at the two times,
   using the same angular steps of length $z^2$. Division by $z^2$
   and the Taylor errors cost at most $132000\varepsilon z$ in total.
   Since $m_1\ge1/2$, the change of $b_1\omega_2$ is at most
   $400000\varepsilon z$ by [GridBend](GridBend.lean).
   Also $|\partial_{s'}Q|\le 4M$ by the torsion derivative test
   and $|\omega_2 P|\le M$.

   Integrate the balance law on the rectangle. After dividing by the
   angular length, the lateral flux costs at most
   $2(256M)T_*/z^2$, and the product terms at most $2048M^2 T_*$.
   This is [StripBalance](StripBalance.lean), using Fubini.
   Together the two costs are at most $50000\varepsilon z$.
   For each $s'$ the increment of the expression in brackets differs
   from $b_1(T_*,s',0)[Q(T_*,0,0)-Q(0,0,0)]$ by at most
   $450000\varepsilon z$. A terminal gain above $2000000\varepsilon z$
   is impossible by the lower bound for $b_1$. At the terminal
   corner $Q=|\tau|$, while initially $Q\le|\tau|$. At every change
   of chart the same length is computed as $|D_U T|$.
   [StripStep](StripStep.lean) and [TorsionRecovery](TorsionRecovery.lean)
   iterate to the cut. The sum of the lower depths is at most $2d$,
   so $|\tau|\le2\varepsilon$.

6. **Angular lapse gradient and observer.** At the terminal time
   $|F|\le8\varepsilon z^4$ throughout the angular patch. Each tested
   derivative is at most $16\varepsilon z^2+\varepsilon/16$.
   Orthogonality at the corner and the lower bounds on the two lengths
   yield $|\nabla F|\le\varepsilon$ by [GridGradient](GridGradient.lean).
   The frame table gives $r|D_RT|=|\tau|$,
   $r^2|D_LT|^2=\kappa^2+|\tau+\nabla F|^2$ and
   $r^2|D_eT|^2=\tau(e)^2+|(A+B)e|^2/4$ in normalized screen units.
   [ObserverRates](ObserverRates.lean) proves the required inequalities.
   The [directional argument](../VacuumSimilarityRigidity/Solution.lean)
   now controls the weighted Bel–Robinson current, gives finite
   spacetime curvature energy and separates the nonflat profiles.

## Comparison on compact interiors

This section is a **paper application**. Neither the existence theory
for the named spacetimes nor the angular regularity argument below is
part of the Lean claim.

**Proposition 1 (not formalized).** Use the common marked cone,
scale, axis charts, compact bands, smooth
past rim and affine collar in the
[application of the directional theorem](../VacuumSimilarityRigidity/README.md#application-to-the-published-interiors).
Assume smoothness through $w=0$ on each fixed positive scale band for
the physical solution, with $F=0$ there. No uniformity of this
smoothness as $r\downarrow0$ is assumed. Use the $u,w,\theta$ chart
above in the collar and the common smooth chart pieces through the
center in the core. Keep the geometry of the overlap maps as in that
application, now with convergence restricted to compact subsets of
the open cone. The comparison is in lengths scaled by the annulus
radius and is over **all** sufficiently late scales.

Fix a sufficiently small nontrivial member of the family of
[SR](https://arxiv.org/abs/2204.09891), Theorems 1.1 and 1.3 and
Definition 18.4, fixing angular and regularity parameters first.
Either of the following scenarios is impossible. Use any $0<\alpha<1$
and a fixed small $q_*>0$. Impose uniform ellipticity of $G$ relative
to the round metric for $0<q\le2q_*$ and all sufficiently small $r$.
Angular norms there are in a fixed finite atlas, at fixed $r,q$.

* **First-order interior convergence.** Assume $C^1_{\rm loc}$
  convergence in the open cone, with uniform angular $C^{2,\alpha}$
  bounds on $G$ and angular $C^{1,\alpha}$ bounds on $F$.
* **Only the screen metric controlled through the layer.** Assume
  $C^2_{\rm loc}$ convergence and a uniform angular $C^{3,\alpha}$
  bound on $G$. There is no uniform regularity assumption on $F$ or
  the shift at the side.

No angular norm here needs to be small or close to the model. In
particular the ellipticity and angular assumptions are natural for
the model itself by SR Proposition 18.3 in the lapse-renormalized
coordinates of Definition 18.5, which allow many angular
derivatives at fixed amplitude. The known spacetime fails the smooth
extension requirement at the regular base rim. Its limited transverse
regularity alone, as in SR Remark 1.2, says nothing about convergence
on the indicated compact subsets.

**Order of choices.** Fix the angular regularity parameters, then
$c$ and $\varepsilon$. Make the fixed model amplitude sufficiently
small. For any putative physical solution fix its finite angular
bounds and ellipticity constants, use interior control at $q_*,2q_*$,
choose a first width, then a possibly thinner width. Only then
restrict to all sufficiently late scales for the final tests. At
each choice of a fixed cut one may pass to later scales to get
interior control there. No uniform approximation of the model on
a scale-dependent strip is used.

### 1. From angular metric bounds to weighted angular sources

At fixed $r$ use $w'=w/r=-q$, so $U=\partial_{w'}$. Write
$\mu=\sqrt{\det G}$ in a local chart. Use
$f=\log(\mu(q)/\mu(0))$. Then $Uf=a$ since the covariant form of
$A$ is $UG/2$. The limits for the generator follow from smoothness
at fixed $r$ and tangency of $V$ at the face. The flow conditions
hold on the whole spherical strip $0<r\le r_0$, $0<z\le d$. Indeed
$V\log r=-1$ and $Vq=q-F$. On a finite time interval $r$ stays away
from zero and uniqueness prevents reaching $q=0$. The cut cylinder
has the same radial speed and constant $q$. Restrict the physical
region to a sufficiently late base to fit the strip.

Raychaudhuri alone gives the uniform **weighted integral**
$$
 \int_0^{2q_*} q X\,dq=(f+qa)(2q_*)\le C
$$
on each ray by ellipticity and interior control at the fixed cut.
Thus for $I=[s,t]\subset(0,2q_*]$ the quantity
$\mathcal V(I)=\sup_\theta\int_I|\partial_q G|\,dq$
is at most $C\sqrt{\log(t/s)}$. In coordinates the mixed vacuum
equation is
$$
 U(\mu\tau_i)=\mu(\partial_i a-\nabla^j A_{ji}).
$$
For instance the $wi$ entry of Ricci in scaled units is
$U\tau_i+a\tau_i+\nabla^j A_{ji}-\partial_i a$.
Bounding angular derivatives of this integral requires care since
the hypotheses give no uniform bound for $\partial_q\partial_\theta G$.

**Angular integral lemma.** Let $G$ have the uniform angular
$C^{k,\alpha}$ bound, $k=2$ or $3$. For any expression of the form
$$
 J_I=\int_I M(G)\left(\prod_j \partial_\theta^{b_j}G\right)
      \partial_q\partial_\theta^iG\,dq,\qquad
 h=i+\sum_j b_j\le k,
$$
with smooth coefficients on the elliptic range, one has
$|J_I|\le C(1+\mathcal V(I))$, and $J_I=o(1)$ uniformly as
$\mathcal V(I)\to0$. Orders here count total derivatives. Use
slightly larger charts and angular convolution at radius $\rho$,
with a smooth compactly supported kernel of integral one and moments
through order $k$ zero. Such kernels follow by linear combination
of distinct dilates using the Vandermonde system. Use a small fixed
starting radius so all smoothed metrics stay elliptic. Put
$\nu=k+\alpha$. Taylor's theorem and the convolution formula give
$$
 \|\partial_\theta^j(G_\rho-G)\|_\infty\le C\rho^{\nu-j},
 \qquad
 \sup_\theta\int_I|\partial_q\partial_\theta^jG_\rho|\,dq
 \le C\rho^{-j}\mathcal V(I) \quad (0\le j\le k).
$$
Compare the integrals with every occurrence smoothed at $\rho$ and
at $\rho/2$. Changing the factors outside the $q$ derivative costs
$C\rho^{\nu-h}\mathcal V(I)$. For the remaining difference integrate
by parts once in $q$. Its primitive costs $C\rho^{\nu-i}$, the other
factors are bounded, and their differentiated product has integral
at most $C\rho^{-(h-i)}\mathcal V(I)$. Summing the dyadic differences
and using smoothness on the fixed positive interval gives
$$
 |J_I|\le C\big(\rho^{-h}\mathcal V(I)+
            \rho^{\nu-h}(1+\mathcal V(I))\big).
$$
A fixed $\rho$ proves the first bound. For $0<\mathcal V(I)\ll1$
use $\rho=\mathcal V(I)^{1/\nu}$ to obtain the uniform estimate
$|J_I|\le C\mathcal V(I)^{1-h/\nu}$. If the variation vanishes the
integral is zero.

Apply this to the mixed equation, differentiated angularly up to
$k-1$ times. Each term has precisely the displayed form. For the
initial value at $q_*$, write $\mu\tau=c_0(\theta)+E(q,\theta)$,
where $E$ vanishes there. On $[q_*,2q_*]$ the $C^{k-1}$ norm of $E$
is bounded. Integrating $U\beta=4G^{-1}(\mu\tau)/\mu$ there isolates
$c_0$ using the two endpoint values of $\beta$, bounded in $C^{k-1}$
by interior convergence. The coefficient matrix, up to sign, is
the integral of a uniformly positive matrix over a fixed interval
and has a bounded $C^{k-1}$ inverse. Hence
$$
 \|\tau(q)\|_{C^{k-1}}\le C(1+\sqrt{\log(q_*/q)})\quad(0<q\le q_*).
$$
In addition, $|\nabla f|+|K|\le C$ by the angular bounds on $G$
and its face value. Thus all the weighted angular tests of
`ScreenLayer` hold on a sufficiently thin strip.

### 2. The first cut

Fix $c$ strictly between zero and $1/12$, then fix a sufficiently
small $\varepsilon$ satisfying the two numerical restrictions in
the theorem. Choose the model amplitude $\epsilon$ small relative
to those constants. The cut values for $l,H,\tau,\kappa,F$ are
uniformly admissible on the model for all sufficiently small fixed
$q$, with slack. Here are the details of that uniformity.

Use $u=-1$, $\xi=-v$ in SR's original coordinates. The
[affine change of variables](../VacuumSimilarityRigidity/README.md#transverse-control)
using SR Lemma 3.1, Lemma 16.1 (525) in the adjusted coordinates
and (680) in the proof of Proposition 18.3 gives, for $\sigma=1/32$,
$\xi^{1+\sigma}\lesssim q\lesssim\xi^{1-\sigma}$,
$|\kappa|+|\tau|\lesssim\epsilon$ and
$|A|\lesssim1+\epsilon\xi^{-3\sigma}$. Integrating from $F(0)=0$
gives $|F|\lesssim\epsilon q$. For $B$, write
$J=d_\theta w$, $P_0=\partial_u w$ at fixed $v$. Twice its covariant
form is
$$
 -2\gamma-\xi\partial_v\gamma+
 (F-P_0-b\cdot J)\partial_w\gamma+
 \mathcal L_b|_v\gamma-J\otimes(b_w)^\flat-(b_w)^\flat\otimes J .
$$
Here $|J|+|P_0|+|\partial_\theta J|\lesssim
\epsilon\xi^{1-3\sigma}$, $b$ and its angular derivative at fixed
$v$ are $O(\epsilon)$ and $|\partial_v\gamma|\lesssim
1+\epsilon\xi^{-3\sigma}$ by the same estimates. Thus
$|B+I_2|\lesssim\xi+\epsilon$ with an index raised. In particular
$z|A|\to0$ at the face. The smallness used here is independent of
the physical angular bounds.

Choose $d$ sufficiently small for step 1 of this comparison and for
these cut estimates. Interior convergence at $q=d^4$ gives the cut
data at every sufficiently late scale. Apply the first four steps
of the optical proof to get
$|F|\le8\varepsilon q$ and $|A|\le256\varepsilon q^{-1/4}$.
Thus $\mathcal V([s,t])\le C t^{3/4}$ near zero and $G$ varies
by at most $C t^{3/4}$ there. The angular integral lemma also bounds
the oscillation of $\mu\tau$ on this tail by
$C t^{(3/4)(1-1/(k+\alpha))}$, though the box proof does not need
that estimate.

### 3. Completing the layer and the contradiction

In the first version, the $C^{1,\alpha}$ bound on $F$ and
$|F|\le8\varepsilon q$ give $\|\nabla F\|_\infty=o(1)$ by taking
first differences over angular distances $q^{1/(1+\alpha)}$.

In the second version this follows instead from the transverse
vacuum equations. In scaled coordinate components take $P=(B,\kappa)$
with both indices of $B$ down. The equations have the form
$$
 UP=\sum_{ij}(UG_{ij})M^{ij}(G)P+
 D(G,\partial_\theta G,\partial_\theta^2G,\tau,\partial_\theta\tau).
$$
Indeed screen covariant differentiation gives
$\mathcal D_U B=-K G-(aB+lA)/2+2\tau\otimes\tau+
2\operatorname{sym}\nabla\tau$ with $A$ lowered. Passing to ordinary
components adds $A G^{-1}B+B G^{-1} A$. The equation for $\kappa$
is the one above. Thus the matrices $M^{ij}$ are smooth on the
elliptic range, $|P|$ is bounded by the optical estimates and
$|D|+|\partial_\theta D|\le C(1+|\log q|)$ by step 1 with $k=3$.
In particular $UP$ is integrable with uniform bound. Differentiate
the system angularly and integrate from the fixed first cut.
The only potentially uncontrolled forcing has primitive
$\int (U\partial_\theta G_{ij}) M^{ij}P\,dw'$. Integration by parts
bounds this uniformly since $\partial_\theta G$ is bounded and
$U(M^{ij}P)$ is integrable. The initial angular derivative is bounded
by interior $C^2$ convergence. Gronwall with integrable coefficient
$C|UG|$ gives a uniform bound for $\partial_\theta P$. Integrating
$\partial_\theta\kappa$ from the smooth aligned face proves
$|\nabla F|\le Cq$.

Now choose a thinner fixed strip with cut $q=d_1^4$. At each
point use affine angular coordinates in a slightly larger chart,
orthonormal for $G$ at that point with $E_3$ in the torsion direction
when needed. Keep their labels constant along $U$. The linear
coordinate change and its inverse are bounded by ellipticity.
Throughout each required box the change in $G$ from the terminal
corner is $O(z^2+Z^3)$ by the angular bounds and the variation just
proved. Hence Gram–Schmidt gives $1/2\le b_1,m_1\le2$ and $|k|\le2$
on all boxes for small $d_1$. The angular $C^2$ bound gives bounded
$\omega_2$ and Taylor remainders $O(z^4)$ for $b_1,k$. The angular
difference quotient errors for $F$ are $O(z^{2\alpha})$ in the first
case. In the second case they are $O(z^4)$ by the bound on
$\nabla F$ just proved, since the entire terminal angular patch
has the same $q=z^4$. Thus thinning supplies precisely the angular
tests used in Lean. Smoothness on any fixed box with $z>0$ gives
the continuity test.

At the new cut the same model estimates and interior convergence give
the cut bounds, including small torsion. This choice of the second cut
uses the first four steps of the proof, independent of the boxes.
On the remaining collar $q\ge d_1^4$, the model bounds for the four
directional tests have slack and pass by ordinary compact $C^1$
convergence. For the center, overlaps, smooth base cutoff and one
curved comparison ball use the
[core construction](../VacuumSimilarityRigidity/README.md#center-overlaps-and-compactness)
and [patch argument](../VacuumSimilarityRigidity/README.md#contradiction-on-one-patch).
They take place away from the face except for smoothness at a fixed
base and compactness of the side exhaustion, supplied above. In
particular a nonflat interior ball exists by SR Theorem 1.1(5a)
and the screen Jacobi argument there. Passing to geometrically
separated scales gives disjoint physical images with bounded
eccentricity. The rescaled metrics on this ball converge in $C^1$
to a nonflat $C^2$ metric. This contradicts `noInteriorProfile`.

## Checks on the scope

The distinction between area control and pointwise shear is real.
On a single affine segment take a Rosen vacuum wave
$$
 -4\,du\,dw+\rho(w)^2(e^{2p(w)}dx^2+e^{-2p(w)}dy^2),\qquad
 \rho''=-(p')^2\rho.
$$
At fixed $r_0$ start with $\rho=1,\rho'=0$ and take
$r_0 p'=M\psi(M^4(q-q_0))$ with $\psi$ smooth, supported in
$(-1,1)$, $|\psi|\le1$, $\psi(0)=1$, $q_0=d^4/2$. The squared
scaled derivative integrates to at most $2/M^2$ in $q$. Up to any
first zero the integral equation gives
$1-2d^4/M^2\le\rho\le1$, ruling out a zero for large $M$.
The initial optical matrix vanishes, the intrinsic cuts are flat,
and the area ratio is arbitrarily close to one, yet
$z^2X(q_0)\ge2\sqrt{q_0} M^2$. Here $l=0$. This tests an inference
from one generator alone. It explains why propagation using the
other null family with negative $l$ enters the proof.

### Curved check with nonzero shear (on paper)

The round witness is convenient for testing all fields jointly in
Lean. Here is a second way to test the assumptions. Use the exact wave
$$
 -4\,du_0\,dv_0+dX^2+dY^2+\lambda (X^2-Y^2)\,du_0^2,
 \qquad \lambda>0 .
$$
The only possible Ricci component is minus one half the transverse
Laplacian of the wave coefficient, hence zero. Take a small past cone
of the origin with central timelike geodesic $X=Y=0,\ u_0=v_0$.
Shoot future null cones from the center at proper time $2u$, using
directions in a parallel orthonormal frame. Normalize their affine
tangent $R$ by $g(R,\dot\gamma)=-1$ at emission. The Gauss lemma
gives $R^\flat=-2\,du$ since $g(R,\partial_u)$ is constant along
each generator. Translate the affine coordinate to be zero where the
ray meets the past cone. The face is then null and $F=0$ there.

To see the uniformity, dilate lengths by $r=-u$ on a unit band.
The resulting metric is the displayed metric with coefficient
$\lambda r^2$ by homogeneity. On the fixed collar away from the
axis the geodesic maps and the intersections with the past cone
depend smoothly on this parameter by ODE dependence and transversality
at the flat solution. The same holds on a slightly larger band in
which the emission time is allowed to vary. Thus the dimensionless
geometry is $O(\lambda r^2)$ close to the flat one in every fixed
finite differentiability norm. In particular this also bounds
$|F|/q$ by integration from the face. Pick $\varepsilon$ and
$d\ll\varepsilon$ first, then a sufficiently small base. The round
cut inequalities have slack, the angular tests follow as in the box
construction above, and smoothness supplies the individual limits.
The core, overlap and compact cutoff construction applies with the
flat target, using Cartesian coordinates at the center and deleting
the vertex. Geometrically separated interior balls have flat limit.

On the axial ray $v_0=u$ moving in the $\partial_{u_0}$ direction,
the affine distance from emission is $a_0=u_0-u=w-u$.
The two angular Jacobi factors satisfy $J_\pm''=\pm\lambda J_\pm$
with $J_\pm(0)=0$, $J_\pm'(0)=1$. Thus the eigenvalues of $\chi_R$
are $\sqrt\lambda\coth(\sqrt\lambda a_0)$ and
$\sqrt\lambda\cot(\sqrt\lambda a_0)$, different for every sufficiently
small $a_0>0$. The translation of the affine origin adds only null
multiples of $R$ to the variations. This tests nonzero shear and
curvature, without claiming to saturate the allowed growth rate.

### Related results

[RSR, Remark 1.5](https://arxiv.org/abs/1912.08478) concerns exterior
perturbations with a fixed past cone. In the unverified
[Zhou manuscript](https://github.com/OctopusTide/vacuum-naked-singularities/blob/638225cc9ef2593c3bf1c440962c580f4e5eeaaa/paper/trapping_the_vacuum_naked_singularity.pdf)
([Zenodo record](https://doi.org/10.5281/zenodo.24355963)),
Theorem 1.1(1a), Definition 1.3 and Theorem 1.4 fix the incoming data
on the singular cone. Theorem 1.5 transfers results to an exterior
asymptotically flat cone with further hypotheses. Theorem 1.8 joins
to the prescribed interior under additional assumptions.

[Li, Theorems 1.1 and 1.3](https://arxiv.org/abs/2508.07655)
treats spherical interior perturbations for the Einstein–scalar field.
[Li and Li, Theorems 1.2 and 1.3](https://arxiv.org/abs/2609.15107)
include nonspherical gravitational perturbations of scalar-field
solutions. [An and Wu](https://arxiv.org/abs/2607.07134) construct
nonspherical scalar-field examples and [study their instability](https://arxiv.org/abs/2609.04723).
[Zheng, Theorem 3.1](https://arxiv.org/abs/2605.16235) obtains
stability in a specified spherical scalar-field topology.
Our question concerns a smooth **vacuum** interior.
The [earlier directional result](../VacuumSimilarityRigidity/README.md)
would require transverse control through the whole layer as input.
The [shrinking-end theorem](../../VacuumShrinkingEndContinuation/README.md)
proves actual continuation assuming controlled ADM geometry and a
small logarithmic mean square of the scaled slice maximum of normal
deformation. A weighted $q^{1/4}|A|$ bound still allows an arbitrarily
large slice maximum. We obtain no actual continuation or statement
about a residual set of Cauchy data in the formal theorem.
