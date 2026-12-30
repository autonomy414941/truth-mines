# Optimizing the metric variation separately at each event

**Research proof for audit, 30 December 2026.** The density is the same one as in [PR 1826](https://github.com/autonomy414941/truth-mines/tree/54674b1b4/TruthMines/Results/VacuumPastContinuation). We allow a new time, lapse and spatial coordinate system for **each** target. No single slicing or common bound for its initial lapse and metric is required. There is a uniform exponential estimate for all curvature derivatives at the target and in its past. The constants are independent of the duration and the size of the shadow. We include a proof of a spatial product inequality at all orders to remove the duration from the estimate.

## 1. Definition and result

Consider a smooth time oriented globally hyperbolic four-dimensional vacuum spacetime with a marked smooth spacelike Cauchy surface $\Sigma\simeq\mathbb R^3$. For $y\in I^+(\Sigma)$ let
$$
        H_y=J^-(y)\cap J^+(\Sigma),\qquad K_y=J^-(y)\cap\Sigma.
$$
Both are compact. Take smooth charts on open neighborhoods of $H_y$, in which $t$ increases toward the future, $\Sigma$ is the zero level there and
$$
       g=-n^2dt^2+h_{ab}dx^a dx^b,\quad
       N=n^{-1}\partial_t,\qquad G=g+2N^\flat\otimes N^\flat .
$$
Require $n>0$, $h>0$. The class is nonempty by a Cauchy temporal splitting adapted to $\Sigma$, with its labels transported by the normal. A chart need only meet the requirements in some open neighborhood of $H_y$. In this chart put $T=t(y)$,
$$
 \begin{split}
   A(t)&=\max_{p\in H_y,\ t(p)=t}\sup_{W,V\ne0}
        \frac{n(p)\,|(\partial_Wg)_p(V,V)|}{|W|_G |V|_G^2},\\
   F(t)&=\int_0^t A(r)\,dr,\qquad M=F(T),\qquad
   \mathcal V_\Sigma(y)=\inf_{\text{such charts}} M .                \tag{1}
 \end{split}
$$
$\partial$ is the chart derivative. Set $\mathcal V_\Sigma=0$ on $\Sigma$. The integral is well defined, for instance by compactness and upper semicontinuity of $A$. The infimum is an invariant of the marked spacetime. It is nondecreasing on future causal curves by restriction of the charts. No minimizer is needed.

An arrival at $p$ is the parallel transport $U$ of the initial future unit normal along any future causal curve from $\Sigma$ to $p$. Use the metric $g+2U^\flat\otimes U^\flat$ for $|\cdot|_U$. Write $\tau(p)=d(\Sigma,p)$ for maximum proper time from the marked surface, and $|K_y|$ for initial three-volume.

**Theorem 1.** There is a universal $C$ with the following properties for each $y$.

1. At every $p\in H_y$ any two arrivals differ in hyperbolic distance by at most $C\mathcal V_\Sigma(y)$.
2. With $c_{\rm ball}=4\pi/3$,
$$
       e^{-C\mathcal V_\Sigma(y)}
       \le \frac{|K_y|}{c_{\rm ball}\tau(y)^3}
       \le e^{C\mathcal V_\Sigma(y)}.                              \tag{2}
$$
In addition, if $\beta$ is any future causal path from $\Sigma$ to $y$ and $\ell$ its length measured by minus the inner product of its velocity with the initial unit normal transported along $\beta$, then
$$
      \ell\le \tau(y)e^{C\mathcal V_\Sigma(y)},\qquad
      \tau(y)+\operatorname{diam}_{\Sigma} K_y
                              \le C\ell e^{C\mathcal V_\Sigma(y)}.   \tag{2a}
$$
The diameter can even use the internal length distance on the closed shadow.

3. For each integer $j\ge0$, every $p\in H_y$ and every arrival $U$ there,
$$
      |\nabla^j\mathrm{Rm}|_U(p)\le C_{*,j} \exp(C_j\mathcal V_\Sigma(y)).
                                                                    \tag{3}
$$
The exponent is universal at each order. The prefactor can be chosen from upper bounds for the $L^2$ and $L^\infty$ norms of the spacetime curvature jets through order $j+3$ on $K_y$ in the initial normal frame. In particular for the marked vacuum constraint data of the [draft](https://github.com/autonomy414941/truth-mines/blob/3dd0deae0/TruthMines/Results/WeakCosmicCensorship/Statement.lean) one prefactor for each $j$ works at **all** targets in **all** developments of **all** data in a neighborhood of any fixed datum. The neighborhood for each order can use finitely many of the defining seminorms.

The last assertion follows from initial Gauss and Codazzi, vacuum contraction, and successive recovery of time derivatives by the vacuum Bianchi equations. More explicitly every order $l$ is bounded by a sum of contractions of spatial derivatives of intrinsic curvature and of the second form. With length weights two for curvature, one for second form and one per derivative, every term has weight $l+2$ and contains an intrinsic curvature or a derivative of the second form or at least two second forms. To see this, recover all normal derivative slots by the tensor argument in §3, then spatial covariant derivatives of projected components differ from projections of spacetime derivatives by second form terms. Induct on order. Thus the marked decay gives $O_l(\langle x\rangle^{-3-l})$, uniformly on a suitably small neighborhood, using metric derivatives through $l+2$ and second form derivatives through $l+1$. Initial uniform ellipticity holds on such a neighborhood by the end bound and compact positivity. In particular the two norms needed are finite, even on the full slice.

## 2. Comparisons without initial chart constants

Fix a competitor in (1). Constant affine changes of the spatial coordinates, and translation and positive constant rescaling of time, leave $M$ unchanged. Normalize
$$
                     x(y)=0,\qquad h(y)=I,\qquad n(y)=1.
$$
At any $p\in H_y$ use a causal segment to $y$ in $H_y$. Equations (3) and (5) of [past curvature growth](past-curvature-growth.md) apply at every such point. Along any causal curve parametrized by $t$, $|\dot p|_G\le\sqrt2 n$. Thus throughout $H_y$
$$
      e^{-CM}I\le h\le e^{CM}I,\qquad e^{-CM}\le n\le e^{CM},
      \qquad |\nabla N|_G+|\nabla-\partial|_G\le C A/n.             \tag{4}
$$
Moreover on transporting the unit future normal from any earlier point along such a curve to any later one, the hyperbolic length of the curve of normals in a parallel frame is at most $C\int A$. Since $N$ is the marked normal on $\Sigma$, this gives the first assertion after taking the infimum.

All past vertical segments starting in $H_y$ reach $\Sigma$. When followed backwards they stay causal and in the history and cannot leave the coordinate chart, since the history is compact in its domain. The same continuation argument works for any prescribed strictly timelike backward path in the coordinates as long as the strict margin persists on the history. In particular
$$
      e^{-CM}T\le \tau(y)\le e^{CM}T,\qquad
      B(0,e^{-CM}T)\subset x(K_y)\subset \overline B(0,e^{CM}T).
                                                                    \tag{5}
$$
Use the vertical segment and the maximal lapse for the first comparison. For the inclusions use straight strict sublight speeds from $y$ and the upper speed bound, respectively. Volume comparison by (4) proves (2), with the exact flat normalization. Along $\beta$ the energy measured by its transported normal lies between $e^{-CM}$ and $e^{CM}$ times the energy measured by $N$, by the hyperbolic distance bound. Thus $\ell$ is comparable to $T$ with those factors after increasing $C$. For each $z\in K_y$ project a causal segment from $z$ to $y$ vertically to the initial slice, using its spatial labels. The projection stays in $K_y$ by the vertical segment argument. Its length in the initial metric is bounded by $e^{CM}T$ by (4) and the causal speed bound. Joining any two starting points through the projection of $y$ proves (2a) after taking the infimum. For an initially unit-energy affinely parametrized light ray, $\ell$ is just the affine length.

Write $P_t$ for the open spatial section of $I^-(y)$ at time $t$ and $Z_j=|\nabla^j\mathrm{Rm}|_G$, $w_j=\|Z_j\|_{L^2(P_t,h)}$. We work at $0\le t<T$. The positive energy flux calculation of [past curvature growth, §2](past-curvature-growth.md) gives the integrated inequalities
$$
       w_j'\le C_j A w_j+C_j\|n P_{j-1}^Z\|_2,\qquad
       P_{l}^Z=\sum_{i+k=l} Z_i Z_k,\quad P_{-1}^Z=0.               \tag{6}
$$
As there, all upper bounds on the open slices extend to the closed slices by continuity, using past timelike approximation or a limit from slightly earlier slices. In particular $w_0(t)\le B_0 e^{c_0F(t)}$ with $B_0\ge1$ fixed by the initial norms.

## 3. The good-time inequality at all orders

Fix an order $m\ge1$, a length $0<\lambda\le1$, and let $\Delta=e^{CM}\lambda$ using the reciprocal lower lapse bound in (4). Call $t$ good when
$$
    t+\Delta<T,\qquad A(t)\Delta\le\kappa_m,\qquad
               \int_t^{t+\Delta} A\le\kappa_m,                     \tag{7}
$$
where $\kappa_m$ is sufficiently small, depending only on $m$. We claim
$$
       \|n P_{m-1}^Z\|_2
              \le C_m A(t)\sum_{i=0}^m \lambda^{i-m} w_i(t) .       \tag{8}
$$
In particular the coefficient of $A$ is independent of global chart distortion and of $T$.

Use the intrinsic balls and centered maximal operator $\mathcal M$ of radii up to $5\lambda$ in [past curvature growth, §3](past-curvature-growth.md). There is a universal $L^2$ bound for $\mathcal M$. For each $x\in P_t$ write $b_x=A(t)/n(t,x)$. We have $b_x\lambda\le\kappa_m$, and $b_z\le 2b_x$ on each ball used at $x$. Either all $b$ vanish or all are positive. In constant spatial coordinates with $h_t(x)=I$, on these balls the coordinate and intrinsic norms are uniformly comparable. For every $0<r\le\lambda$ there are paths
$$
   Y_v(u)=c(u)+u v,\quad 0\le u\le r,\quad |v|<1/4,\quad c(0)=x,
                  \qquad |c'|\le 2                                 \tag{9}
$$
on the original slice. They lie in the respective intrinsic balls of radii $5u$ at $x$ for $u>0$. Construct $c$ by projecting a future arc and use straight backward segments as in that reference. Averages in $v$ with bounded density are bounded by a universal constant times $\mathcal M$ of the absolute value, with an additional factor for the density bound.

### Tensor reduction at a point

Denote by $V_i$ the full array of $\nabla^i\mathrm{Rm}$ on the frame $(N,\partial_1,\partial_2,\partial_3)$ of this slice, with covariant slots. The array norm is equivalent to $Z_i$. In the expression $V_i[D_1,\dots,D_i]$ only derivative slots are filled. Put $S_i$ equal to the symmetrization in those slots restricted to spatial arguments, keeping all curvature slots. At $x$,
$$
 \begin{split}
  |\partial_{\rm sp} V_i| &\le C_i(Z_{i+1}+b_x Z_i)
                                     \quad\text{on the balls},\\
   Z_i(x)&\le C_i\big(|S_i(x)|+P_{i-2}^Z(x)\big),                  \tag{10}
 \end{split}
$$
with $P_l^Z=0$ for negative indices. More precisely in the first line, the leading derivative in direction $D$ is exactly $V_{i+1}[D,\ldots]$ with the other slots unchanged. The errors come from (4) and derivatives of the frame. For the second line, reordering covariant derivatives costs at most $C_i P_{i-2}^Z$. Indeed commute an adjacent pair by Ricci commutation and apply the outer derivatives by the product rule. To remove a normal derivative commute it to the innermost derivative slot, then use the two vacuum Bianchi equations. In an orthonormal frame, the divergence equation gives $\nabla_0 R_{0kcd}$ by spatial derivatives and the curl gives $\nabla_0 R_{klcd}$ by spatial derivatives for spatial $k,l$. These are identities of covariant tensors even with further outer derivatives, by parallelism of $g$, before evaluating the slots at $x$. Repeating reduces the number of normal derivative slots. The remaining purely spatial slots may be symmetrized with the same commutation bound.

The spatial primitive estimate (11) of the same reference holds for the entire array $V_0$ with sizes $C b_x$ and $C b_x^2$. For components with two normal indices apply vacuum contraction with $h^{-1}$ in the spatial indices. The derivative of that matrix costs $C b_x$, so the extra error still has size $C b_x^2$. Consequently each fixed smooth test $\psi$ supported in $|v|<1/4$ satisfies
$$
 \left|\int \psi(v)V_0(Y_v(r))\,dv\right|\le C_\psi b_x/r,          \tag{11}
$$
by integration by parts, since $b_x r\le1$. No derivative of an acceleration or a boundary trace is used.

### Estimating spatial jets by averaged values

For $1\le l\le m$ put
$$
       D_l=\sum_{j=0}^l\lambda^{j-l}
                         \sum_{\alpha=0}^{d_l}\mathcal M^\alpha Z_j ,
$$
where $\mathcal M^0$ is the identity. We can take $d_l=2^l$. We prove successively at each order $l$,
$$
 \begin{split}
   r^{i+1} Z_i(x)&\le C_l\big(b_x+r^{l+1}D_l(x)\big)
                         \qquad (i<l,\ 0<r\le\lambda),                \tag{12}\\
   P_{l-1}^Z(x)&\le C_l b_x D_l(x).                                 \tag{13}
 \end{split}
$$
All constants below at fixed order absorb the number of components and the norms of a fixed finite family of tests.

Iterate the fundamental theorem of calculus along (9) with the first identity in (10), retaining only the leading derivatives for the next integration. The terms of orders $0\le i<l$ are $V_i(x)$ evaluated on the ordered integrals of the tensor products of $i$ velocities. The remainder of order $l$ has test average bounded by $C_l r^l\mathcal M Z_l(x)$. At step $j+1$ the error from the frame has average bounded by $C_l b_x r^{j+1}\mathcal M Z_j(x)$. For instance each integral is over ordered times between $0$ and $r$. All velocity factors are bounded, the unknown function is evaluated at $Y_v(u)$ at the earliest of these times, and the absolute average in $v$ at every such $u>0$ is controlled by the indicated maximal operator. This proves both remainder statements without differentiating $c'$.

Commute the arguments of the retained spatial jets to replace them by their symmetric parts. The cost is bounded by $C_l\sum_{i=2}^{l-1}r^iP_{i-2}^Z(x)$. On a symmetric form the ordered integral is exactly the displacement power divided by $i!$, by partitioning the cube of the times. The resulting polynomial in $v$ is therefore
$$
          \sum_{i=0}^{l-1}\frac{r^i}{i!}
               S_i(x)\left[\left(v+\frac{c(r)-x}{r}\right)^{\otimes i}\right].
$$
Each coefficient of the unshifted polynomial is controlled by finitely many integrals of the shifted one against fixed smooth tests. Indeed take all monomials through degree $l-1$ times a nonnegative bump positive on a smaller open ball. Their Gram matrix is invertible and the inverse translation has bounded coefficients since $|c(r)-x|/r\le2$. Use (11) on those tests, the bounds on the errors, and finally the second line of (10). This yields
$$
 \sum_{i<l}r^i Z_i(x)\le C_l\left(
     b_x/r+r^l\mathcal M Z_l(x)
      +\sum_{j<l} b_x r^{j+1}\mathcal M Z_j(x)
      +\sum_{i=2}^{l-1} r^i P_{i-2}^Z(x)\right).                   \tag{14}
$$

For $l=1$, $b_x\le\lambda^{-1}$ gives (12) directly. In the induction step bound $P_{i-2}^Z(x)$ by (13) at order $i-1$. Since
$r^i\lambda^{j-(i-1)}\le r^{j+1}$ for $j\le i-1$, all the last two sums are bounded by a constant times terms of the form
$$
             b_x r^{j+1}\mathcal M^\alpha Z_j(x),
     \qquad 0\le j\le l-1,\quad 0\le\alpha\le \max(1,d_{l-2})
$$
with $d_0=0$. At $j=l-1$ these terms are bounded by $r^l D_l(x)$ using $b_x\le\lambda^{-1}$. For $j\le l-2$ apply (12) of order $l-1$ under the averages.

For a general iterate $\alpha$, $\mathcal M^\alpha b(x)\le 2^\alpha b_x$ by the ball comparison and positivity. Subadditivity and (12) at order $l-1$ therefore bound the term by
$$
         C_l\big(b_x^2+b_x r^l \mathcal M^\alpha D_{l-1}(x)\big)
                \le C_l\big(b_x/r+r^l D_l(x)\big),                 \tag{15}
$$
provided $d_l\ge\max(1,d_{l-2})+d_{l-1}$. We fix $d_0=0,d_1=2$ and use $d_l=2^l$ at higher orders. This supplies the indicated room even for all iterates. In (15) use $\mathcal M^\alpha D_{l-1}\le\lambda D_l$ and $b_x r,b_x\lambda\le1$. This proves (12).

For (13), if $b_x=0$ let $r\downarrow0$ in (12) after division by $r^{i+1}$. Otherwise if $\lambda^{l+1}D_l\ge b_x$, choose $r$ with $r^{l+1} D_l=b_x$. Multiplying (12) for $i,k$ with $i+k=l-1$ gives $Z_iZ_k\le C_l b_xD_l$. In the other case use $r=\lambda$ for just the first factor, then $Z_k\le \lambda^{l-k} D_l=\lambda^{i+1}D_l$. This is the scale split in [PastProducts.lean](PastProducts.lean). This proves the simultaneous induction. Applying the $L^2$ estimate for $\mathcal M$ finitely many times in (13) at $l=m$ proves (8).

## 4. Controlling the exceptional times

We keep $\lambda$ **constant** throughout the history for each order. The set of bad times, those failing (7), has measure
$$
              |\mathcal B|\le C_m e^{CM}\lambda(1+M).              \tag{16}
$$
The last interval costs $\Delta$. For the second condition use $\int A=M$ and Chebyshev. For the last condition use Fubini, since the integral of the moving integral over $[0,T-\Delta]$ is at most $\Delta M$. This estimate also holds when $\Delta\ge T$.

Here are the crude earlier-time bounds used on bad times. Let $0<d\le1$, $\delta=\min(t,d)$ and $L_i$ bound the initial $L^2,L^4,L^\infty$ norms of $Z_i$ on $K_y$. Interpolation supplies $L^4$. At times $t\ge d$ we have
$$
 \|Z_i(t)\|_4\le C_i e^{C_i M}
       \left(d^{-3/4} w_i(t-d)+\int_0^d r^{-3/4} w_{i+1}(t-r)\,dr\right).
                                                                    \tag{17}
$$
At $t<d$ **replace** the first term in parentheses by $L_i$ and the integration limit by $t$. Use straight causal segments of spatial velocities in a ball of radius $c e^{-CM}$ ending at the event in question. The derivation is that of (13) in [past curvature growth, §4](past-curvature-growth.md), now with (4) for all coefficients. At the initial slice use $L^4$ to $L^4$ contraction of averaging in the coordinate measure, with conversion by (4). This avoids a loss at short times. Likewise two integrations on the same segments give at $d=1$
$$
  \sup_{P_t} Z_i\le C_i e^{C_iM}
        \left(L_i+L_{i+1}+\sum_{k=0}^2\sup_{0\le u\le t} w_{i+k}(u)\right).
                                                                    \tag{18}
$$
Indeed the twice-integrated term has weight $r^{-1/2}$, integrable down to zero. At $t<1$ the two endpoint terms use the initial supremum bounds and $\delta\le1$. All averaging is inside the history.

## 5. Energy bounds independent of elapsed time

We prove
$$
                   \sup_{0\le t<T} w_i(t)\le C_{*,i}e^{C_i M}       \tag{19}
$$
for all $i$. The prefactor at order $i$ can be taken from the initial norms through $i$. Order zero was proved in §2. At each subsequent order choose
$$
                  \lambda=\mu^{-1}e^{-kM},\qquad \mu\ge1 ,
$$
with $k$ universal at that order and $\mu$ allowed to depend on the initial bounds. Constants designated $C_{*,i}$ during the choice are independent of the current $\mu$.

**Order one.** Take $B_0\ge1$ in §2 also bounding $L_0,L_1$. On the running trial
$$
              w_1(u)\le X(u)=B_0 e^{K F(u)}/\lambda
                       \quad (0\le u\le t),\qquad K\ge c_0 ,
$$
use (17) at $d=\lambda$ to get
$$
      \|n Z_0^2(t)\|_2\le C e^{CM}\lambda^{1/2} X(t)^2 .           \tag{20}
$$
In fact $\lambda^{-3/4}w_0(t-\lambda)$ when present, or $L_0$ otherwise, is at most $\lambda^{1/4}X(t)$. The integral costs at most $4\lambda^{1/4}X(t)$. Good times instead use (8). For $z=w_1/X$, equations (6), (8) and (20) give on the trial
$$
       z'\le -(K-C_1) A z+C_2 A+
           \mathbf 1_{\mathcal B} C B_0 e^{(C+K)M}\lambda^{-1/2}.
$$
First choose $K$ universal so $C_2/(K-C_1)<1/4$, $K>C_1$. By (16) the last term has integral at most
$C B_0(1+M)e^{(C'+K)M}\sqrt\lambda$.
Choose $k>2(C'+K+1)$ and then $\mu$ large enough to make this integral at most $1/4$ and $z(0)\le1/4$, independently of $T,M$. The integrating factor gives $z\le3/4$, so there is no first contact with one. This proves (19) for $i=1$.

**Order $m\ge2$.** Assume (19) through $m-1$, choose a new $\lambda$ as above, and put $W(t)=1+\sup_{0\le u\le t} w_m(u)$. From (17) with $d=1$ and Hölder we get
$$
          \|n P_{m-1}^Z(t)\|_2 \le C_{*,m} e^{C_m M} W(t).          \tag{21}
$$
Indeed in each product at most one factor has order $m-1$. The other uses energies only through $m-1$. None of the constants in (21) uses the present $k,\mu$.

At good times use (8). The only term containing $w_m$ now has coefficient $C_m A$. At bad times use (21), taking $k$ universal at this order large enough and then $\mu$ so large that
$$
                C_{*,m} e^{C_m M}|\mathcal B|\le1
$$
by (16), allowing for the coefficient in (6). Integrating (6), using the induction bounds on the lower terms of (8), and taking the running supremum gives
$$
  W(t)\le C'_{*,m}e^{C'_m M}
    +\int_0^t \left(C_m A(u)+C_{*,m}e^{C_m M}
                            \mathbf 1_{\mathcal B}(u)\right)W(u)\,du .
$$
The prefactor here may now use $\mu$, and its exponent may use $k$, since the lower terms contain $\lambda^{i-m}$. Their integral uses only $\int A=M$. The integral of the coefficient of $W$ is at most $C_m M+1$. Grönwall proves (19), independent of duration. All running estimates may first be applied on compact subintervals of $[0,T)$.

Finally (18) and (19) give the desired bound in $G$, using initial norms through $j+2$ (the stated $j+3$ is harmless). At the vertex take a limit along its vertical line. Any arrival differs from $N$ by rapidity at most $CM$ by §2. Conversion in $4+j$ slots costs at most another $e^{C_jM}$. The bounds are independent of the competitor, so taking the infimum proves (3). $\square$

## 6. Limitations and variants

An upper bound from **any** constructed competitor suffices. A high cost computed in one preferred coordinate system need not give a lower bound on (1). For instance in Minkowski space with a planar marking the infimum vanishes identically, while a pulsed time change can have arbitrarily high variation. Equation (2) only controls the relative size of a shadow and a duration. Neither factor separately has a bound in terms of the variation alone, as is already seen by translating the target in time in this example.

The use of a single spatial chart per history permits linear coordinate comparison, the projection construction (9), and the spatial primitive. It is important that the minimizing family can change from event to event, but all the comparisons **for that event** are made in one competitor. Pointwise infima of the density inside the integral would give a different problem.

See [moving histories](moving-histories.md) for the relation to compactness under perturbation, and [the exterior test](event-exterior.md) for an application using a separate optical input. No upper bound on (1) for the required large histories is assumed here or obtained from the vacuum constraints alone.
