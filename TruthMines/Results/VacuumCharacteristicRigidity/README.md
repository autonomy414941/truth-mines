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
for unit screen vectors $e$. The following replaces
**all four** bounds on $0<q\le d^4$.

### The layer

The layer may continue a little past the regular base to include full
generators. See [the connection table](Statement/Spin.lean),
[the frame](Statement/Frame.lean) and [the tests](Statement/Layer.lean).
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
     z|\tau\cdot\nabla f|\le\varepsilon,\qquad
     |\nabla F|\le\varepsilon . $$
  Each generator admits its own screen parallel along $U$ on
  neighboring rays. Only on that generator require
  $|\omega_2|,|\omega_3|\le\varepsilon$. There is no global frame on a
  sphere in these hypotheses.
* The vector $V+(q-F)U$ admits arbitrarily long forward segments on
  the cut. From each point $V$ admits forward segments in the layer
  up to any given time or the cut, whichever comes first. Reaching
  the cut in finite time is **proved**.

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
limit. Every $0<r<1/32$, $0<q\le d^4$ occurs on the physical side
inside the layer. The samples can be away from this thin part, as in
the application.

## How the vacuum equations close the estimate

[FrameCurvature](FrameCurvature.lean) computes curvature from the
moving frame, contracts Ricci and uses pair exchange on the screen.
[VacuumEvolution](VacuumEvolution.lean) proves the following equations
on a `ScreenLayer`. This part and the optical estimates through step 4
below need **none** of the parallel-frame test, the initial torsion
bound or the bound on $\nabla F$. This separation matters in the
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

5. **Torsion and observer.** In a parallel screen write
   $\omega=(\omega_3,-\omega_2)$. The two mixed vacuum contractions
   in [TorsionForce](TorsionForce.lean) give, in components,
   $$ U(\tau-\omega)=-(aI_2+A)\tau+(aI_2-A)\omega . $$
   The $t$ derivatives cost at most $6144\varepsilon^4$ per component,
   so $|\tau|^2\le32\varepsilon^2$. The frame table gives
   $r|D_RT|=|\tau|$, $r^2|D_LT|^2=\kappa^2+|\tau+\nabla F|^2$ and
   $r^2|D_eT|^2=\tau(e)^2+|(A+B)e|^2/4$ in normalized screen units.
   [ObserverRates](ObserverRates.lean) proves the four required
   inequalities. The [directional argument](../VacuumSimilarityRigidity/Solution.lean)
   now controls the weighted Bel–Robinson current, gives finite
   spacetime curvature energy and separates the nonflat profiles.

## Comparison on compact interiors

This section is a **paper application**. Neither the existence theory
for the named spacetimes nor the angular regularity argument below is
part of the Lean claim.

Use the common marked cone, scale, axis charts, compact bands, smooth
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
the model itself by SR Proposition 18.3, which allows many angular
derivatives at fixed amplitude. The known spacetime fails the smooth
extension requirement at the regular base rim. Its limited transverse
regularity alone, as in SR Remark 1.2, says nothing about convergence
on the indicated compact subsets.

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

Here is the estimate we use. Let $G$ have the uniform angular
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
A fixed $\rho$ proves the first bound. Taking $\rho$ small first
proves the second. All estimates are uniform in the lower endpoint.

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
from SR (525) gives, for $\sigma=1/32$,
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
In particular $\mathcal V([s,t])\le C t^{3/4}$ near zero. The small
variation estimate of step 1 now gives uniform small oscillation of
$\tau$ on the tail since $\mu$ also has small oscillation.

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

Take a thinner fixed strip with cut $q=d_1^4$. At the new cut the
same model and convergence argument gives the cut bounds including
small torsion. For each ray start an orthonormal frame with zero
angular connection at its initial point, extend to a smooth local
family at the cut and parallel transport on the screens along $U$.
The coordinate matrix solves $Ue=-G^{-1}A e$ with $A$ lowered.
Its change on this tail is uniformly small since $\int|A|\,dq$
is small. Thus the components of $\tau$ in this frame have uniformly
small oscillation. The mixed equation in step 5 of the proof gives
on each compact subsegment starting at the new cut
$$
 \sup|\omega|\le \operatorname{osc}\tau+
 C\left(\int |A|\,dq\right)(\sup|\tau|+\sup|\omega|).
$$
The last term is absorbed by thinning the strip. This gives the
parallel test on each selected generator. Choose the width first,
then the late base scale. None of the intervening estimates uses
convergence on a set approaching the face.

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

[RSR, Remark 1.5](https://arxiv.org/abs/1912.08478) concerns exterior
perturbations with a fixed past cone. The [abstract of Zhou's
preprint](https://doi.org/10.5281/zenodo.24355963) also retains
singular incoming data in its generic trapping statement.
[Zheng](https://arxiv.org/abs/2605.16235) studies spherical scalar
fields. Our question concerns the smooth vacuum **interior**.
The [earlier directional result](../VacuumSimilarityRigidity/README.md)
would require transverse control through the whole layer as input.
The [shrinking-end theorem](../../VacuumShrinkingEndContinuation/README.md)
proves actual continuation assuming controlled ADM geometry and a
small logarithmic mean square of the scaled slice maximum of normal
deformation. A weighted $q^{1/4}|A|$ bound still allows an arbitrarily
large slice maximum. We obtain no actual continuation or statement
about a residual set of Cauchy data in the formal theorem.
