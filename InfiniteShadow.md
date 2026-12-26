# A boundary ray of short lifetimes with unbounded initial time separation

**Paper theorem for audit.** We give an alternative in the actual asymptotically flat vacuum problem. If future null infinity is incomplete, either there is a continuous future metric extension in $W^{1,p}_{\rm loc}$ for any prescribed finite $p$, or a set of four to six directions positively spanning $\mathbb R^3$ must have the defects below. In each direction, failure of a signed electric decay bound can be replaced only by a configuration with all of the following features.

* A portion of the missing graph extends to infinity in the direction, with bounded limiting proper duration. It admits parametrization as a causal ray in the abstract observer metric completed to that graph.
* Near **every** point of this ray there are probes with bounded crossing labels and durations meeting observers from arbitrarily late labels. The time separation from the initial slice is unbounded in every such neighborhood on the open side.
* A residual set of individual observers in open patches of short lifetimes receives its own light after every sufficiently late emission, with the cumulative blueshift in ReturningLight.md.

In the first two features the decay threshold is strictly above $2/3$. For the third alone and for the simultaneous incomplete disks one only needs strictly above $1/2$. The first two features involve actual causal traffic between arbitrarily different radii. There is no presumption that the image of a bounded interval of labels and **available** heights is precompact.

## 1. Statements

Let $(M,\mathbf g)$ be the smooth maximal globally hyperbolic development of smooth complete vacuum data on $\mathbb R^3$ with
$$
       g-I=O_8(|x|^{-\lambda_0}),\qquad k=O_7(|x|^{-1-\lambda_0}),
                       \qquad\lambda_0>1/2
$$
using the extra inverse power per indicated derivative. Use the optical exterior of ObliqueExterior.md §1 with a fixed sufficiently large initial sphere and a margin. Thus $u=-w,\ v=w$ initially for area radius $w$, $C_0=\{u=-w_b\}$ is a complete outgoing boundary, $e_3=-2\nabla v,\ e_4=-2\Omega^2\nabla u,\ \mathbf g(e_3,e_4)=-2$, and $\Theta$ is the initial angular marking transported along $e_3$. Use
$$
 T_o=e_4+e_3/4,\quad
             F(h,q)=\exp_q(hT_o(q)),\quad
        q\in C_0,\quad 0\le h<L(q),\qquad \tau=h+v(q)/2 .
$$
If $U$ is an open subset of the direction sphere, take the following condition with parameters $D>0,\beta>2/3$ and constants $K,v_0$:
$$
     \left|\int_0^h\mathcal R_q(t)\,dt\right|\le K v(q)^{-\beta}
      \quad(\Theta(q)\in U,\ v(q)\ge v_0,\ 0\le h\le D,\ h<L(q)).
                                                                    \tag{1}
$$
This is the signed electric tidal matrix in a parallel rest frame, as in (1) of DirectionalObstruction.md. No existence through $D$ is assumed.

For a direction $n$ define
$$
    d(n)=\lim_{\delta\downarrow0}\inf\{
          L(q):v(q)>\delta^{-1},\ \operatorname{dist}(\Theta(q),n)<\delta\}.
$$
Use $b_c(n)$ for the supremum of the cutoff heights $D$ for which an estimate of form (1) holds with **some** $\beta>c$ on **some** neighborhood of $n$, for $c=1/2$ or $2/3$. The neighborhood, exponent and all constants may depend on $D,n$. The proof of (7) in DirectionalObstruction.md gives a uniform positive lower bound for all three functions by choosing the exterior loss $\xi<1/10$. In particular there is a common $h_0>0$ such that all sufficiently late starts have $L>2h_0$. Write $\bar v=v(q)$ in the parameter space and $d_\Sigma(P)$ for the supremum of proper lengths of causal curves from the initial hypersurface to $P$.

**Theorem 1.** Suppose $M$ has no future extension with continuous metric in $W^{1,p}_{\rm loc}$ for some finite $p\ge1$, in the sense of ObserverExtension.md.

(a) At every $n$ with $d=d(n)<b_{1/2}(n)$ the incomplete disks of DirectionalObstruction.md (6) exist. Moreover on the open set of sufficiently late labels in any small enough neighborhood of $n$ with $L<D'$ for any fixed $d<D'<b_{1/2}(n)$, a residual set of observers has all the conclusions of ReturningLight.md. These open sets contain disks of radius $R^{1/4}$ on **every** sufficiently late $S_R=C_0\cap\{v=R\}$ with centers tending in marking to $n$. The residual assertion is in three-dimensional label space.

(b) Suppose $d=d(n)<b_{2/3}(n)$. Then for some $\tau_0$ there is a locally Lipschitz ray
$$
  X(\tau)=(h(\tau),q(\tau)),\qquad \tau_0\le\tau<\infty,\qquad
            \tau=h(\tau)+v(q(\tau))/2 ,
$$
in the missing graph $h=L(q)$, future causal for the continuous abstract metric up to the graph. For some $\epsilon>0$ it satisfies
$$
 \begin{gathered}
           \Theta(q(\tau))\to n,\qquad h(\tau)\to d,\qquad
                        h(\tau)\le d+C\tau^{-\epsilon},\\
          h(t)\ge h(s)-Cs^{-\epsilon}
                                \quad(\tau_0\le s\le t).
 \end{gathered}                                                       \tag{2}
$$
The metric on the graph here is the ambient four-dimensional metric with its continuous one-sided values. This ray is not a curve in $M$.

There is one sequence $x_j:[\tau_0,T_j]\to\{0<h<L(q)\}$ of timelike paths converging to $X$ locally uniformly, $T_j\to\infty$, with the following properties, writing $x_j(\tau)=(h_j(\tau),q_j(\tau))$:
$$
 \begin{aligned}
      F(x_j(\tau))&=F(k_j(\tau),r_j),\qquad
              R_j=v(r_j)\to\infty,\qquad \Theta(r_j)\to n,\\
      \sup_\tau |k_j(\tau)-d|&\to0,\qquad
                 k_j(T_j)-k_j(\tau_0)\to0,\qquad k_j'>0,\\
      \inf_\tau d_\Sigma(F(x_j(\tau)))&\ge c_0 R_j .
 \end{aligned}                                                       \tag{3}
$$
The boost between these two representations tends uniformly to infinity. Thus the approximating paths themselves are timelike geodesics up to parametrization. For every sufficiently large fixed $R$ there is a point of this graph ray at $\bar v=R$ with an approximating subsequence of (3) **exactly at that label radius**. In particular the unbounded time separation need not be tested over a band of radii.

**Theorem 2.** If in addition future null infinity fails the affine test of [Christodoulou A26](https://www.math.tecnico.ulisboa.pt/~jnatar/nonarxivpapers/Christodoulou.pdf), there are $4\le m\le6$ directions $n_i$ with zero in the three-dimensional interior of their convex hull, such that in each direction either

* there is a finite $D$ and a sequence $\Theta(q_j)\to n_i$, $v_j=v(q_j)\to\infty$, $0\le h_j\le D$, $h_j<L(q_j)$, with
$$
               v_j^{2/3+1/j}\left|\int_0^{h_j}\mathcal R_{q_j}(t)\,dt\right|
                                                        \to\infty ,
                                                                    \tag{4}
$$
* or all the conclusions of Theorem 1(a),(b) hold.

With the weaker exponent $1/2+1/j$ in (4) one gets the version with (a) alone. Failure even just of the exhausting version of A26 for this $C_0$ suffices.

In particular, under the stated future inextendibility, the following local hypotheses on **one open hemisphere** give the full A26 conclusion with nested smooth exhausting domains.

1. At each direction there $b_{2/3}=\infty$.
2. For every finite $D$ and each such direction, on some angular neighborhood in the hemisphere, for arbitrarily large single radii $R$ the values $d_\Sigma(F(h,q))$ are bounded on $\bar v=R$, $0\le h<D$, $h<L(q)$. No uniformity in $R$ is needed. It even suffices to bound, in place of $d_\Sigma$, just the labels $v(r)$ of coincident representations $F(k,r)=F(h,q)$ with $0\le k<D$, $k<L(r)$ and marking $\Theta(r)$ in that neighborhood.

Alternatively it suffices to have $b_{1/2}=\infty$ in the hemisphere and, on the late portions there, future timelike one-connectedness of the spacetime or the individual exclusion criteria of ReturningLight.md on nonmeagre subsets of each nonempty open set of short observers. There is no use of the opposite hemisphere for these hypotheses.

## 2. Past lifting on the open domain

Use the abstract pullback estimates (2)–(4) of OpenDelay.md. Fix $D'<D_1<D_2<D$ and angular compact neighborhoods of $\overline U'$ strictly inside $U$ with room between them. For large $\tau$ there are two uniform facts about any future causal arc with $0\le h\le D_2$ in the larger angular region, in the abstract domain.

1. On the part with $D'\le h\le D_1$, the net backward gain in $h$ on a connected arc has size at most $C\tau_0^{-\epsilon}$ for lower time bound $\tau_0$. This is OpenDelay.md (1).
2. On any such arc with $0\le h\le D_2$ the total variation of $\Theta$ is $o(1)$ uniformly as the lower time bound tends to infinity.

For the second fact split into dyadic intervals $\tau\asymp R$. In transported physical labels on subintervals of length at most a small multiple of $R^\lambda$, with $2/3<\lambda<\min(\beta,1-\xi)$, use OpenDelay.md (4). Its positive terms control the square of the physical angular speed along $C_0$, namely the norm of the projection of the label velocity to the angular space along $e_4$. The comparisons are uniform on every subinterval. Thus on the dyadic interval the integral of this square is at most $C(1+R^{1-\lambda})$, by summing and telescoping the height differences. Using $|d_S\Theta|\le C/R$ and $|e_4\Theta|\le C R^{-1-\nu}$ from ObliqueExterior.md (5), Cauchy–Schwarz bounds the marked variation by $C(R^{-\lambda/2}+R^{-\nu})$. The dyadic sum proves the assertion. These two facts also apply up to a first attempted exit.

Lift an ambient future causal path backwards from its specified final parameters with $h\le D'$, high label and angles in $U'$. By the two facts, if its lower time edge $\tau_0$ is fixed sufficiently high it can reach neither height $D_1$ nor the outer angular edge before hitting $\tau_0$ or $h=0$. It cannot reach a lower label edge above $\tau_0$ by the definition of $\tau$. Here is the continuation check.

At a putative earlier end of the lift in these bounded ranges, the parameter values converge. Indeed $\tau$ is temporal and the other coordinate speeds in it are bounded by (3) of OpenDelay.md on compact label ranges, in finitely many charts. The endpoint cannot be missing. The observer segments to the lifted events lie in the compact causal diamond from the compact set of their starts on $C_0$ to the ambient final point. Smooth temporal splitting on a neighborhood of this compact slab gives bounded boosts and continuation of the segments through the limit, as in FreeFall.md §2. Thus the limiting parameters exist and local invertibility continues the lift.


We also record a stronger length comparison when a bottom is known to have bounded shadow. Suppose for one sufficiently high $R_*$ the set
$$
 \{v(r): r\in C_0,\ r\in J^-(F(h,q)),\
       \bar v=R_*,\ 0\le h\le D_1,\ h<L(q),\ \Theta(q)\in U_1\}       \tag{5}
$$
is bounded, where $U_1$ contains a compact angular neighborhood of $\overline U'$ inside $U$. Lift from sufficiently late starts in $U'$ as above, choosing $\tau_0$ high enough for the two estimates and $R_*>2\tau_0$. Any competing ambient causal curve from $r\in C_0$ with $v(r)$ above the bound in (5) must lift back to $h=0$ before $\tau_0$, since it cannot cross the intervening section $\bar v=R_*$. If the crossing of $h=0$ occurs before the backward traversal reaches $r$, the remaining portion lies on $C_0$ by achronality and the known optical past as in FreeFall.md §3. It has a lift at $h=0$ with nondecreasing $v$ to the future. The crossing lies at a sufficiently late label, and the remaining interface portion stays in the angular range by the marked generator estimate. Since $-T^\flat=d\tau$ throughout the lift, we obtain, with some fixed sufficiently large $v_*$,
$$
     h+\bar v/2=\sup\{v(r)/2+\operatorname{length}(\gamma):
                 v(r)\ge v_*,\ r\in C_0,\
                          \gamma\text{ future causal to }F(h,q)\}.  \tag{6}
$$
The observer realizes equality and is the unique maximizing path with its start, by the reverse Lorentz Cauchy inequality and strictness for any nontrivial interface portion. Applying the comparison in both directions to a pair of observer representations proves injectivity and hence embedding on the open late region with $h<D'$. This assertion needs (5), or a substitute excluding the bottom for all competitors. In particular bounded separation from $\Sigma$ on that section implies (5) by the estimate below, but bounded coincident labels alone have not been used to infer (6).

## 3. From an unbounded return to a long lift

For (a) take $D'<D<b_{1/2}(n)$ with $D'>d$ and a neighborhood with the signed estimates through $D$. Existence of these estimates follows by restriction from the defining supremum. The open family satisfies (1) of ObserverExtension.md by FreeFall.md §2 with any exponent strictly between $1/2$ and the smaller of the signed exponent and $1-\xi$. Thus each finite endpoint below $D'$ has an open neighborhood of finite endpoints by the Lipschitz assertion there. The residual conclusion follows by ReturningLight.md and a countable cover. For the disks use DirectionalObstruction.md (6) with $U=T_o$ in its timelike assertion, hence $p(q,U)=1$, and take $d+\epsilon<D'$. The markings on the whole disk tend to $n$ by the physical comparison.

Now take $d<D'<D_1<D_2<D<b_{2/3}(n)$ and the neighborhoods and constants in §§1–2. By the definition of $d$ we have labels $r_j$ with $v(r_j)=R_j\to\infty$, $\Theta(r_j)\to n$, $L(r_j)\to d$. We may **choose** them with the individual return property (3) of ObserverExtension.md. Indeed the original labels eventually have finite durations below $D'$, a condition which holds on open neighborhoods with arbitrarily small variation of $L$, and the residual set there is dense. For each $j$ take a return from this line
$$
           F(k_j^+,r_j)=F(h_j^+,q_j^+),\qquad
             T_j=h_j^++v(q_j^+)/2 .
$$
Choose both parameters so close to $(L(r_j),r_j)$ that their heights are between $h_0$ and $D'$ and tend to $d$, their label radii differ by $o(1)$ and their angular markings both tend to $n$. We can make the relative boost exceed any prescribed finite number depending on $R_j$.

Lift the first geodesic backwards starting at the second representation, using time $\tau$ on the lifted side. Set $x_j(\tau)$ equal to this lift, $k_j(\tau)$ the proper-time parameter on the original line. At the upper end $x_j(T_j)=(h_j^+,q_j^+)$, $k_j(T_j)=k_j^+$. Use $E(\tau)$ for the energy of the unit tangent against the lifted $T$. On the allowed ranges
$$
          k_j'(\tau)=1/E(\tau),\qquad
          |d\log E/d\tau|\le C\bar v^{-\lambda}\le C_* .
$$
Indeed $d\tau$ is minus the metric covector of $T$ and its covariant derivative has the bound from OpenDelay.md (2). Choose final boosts exceeding
$$
                         (1+R_j)^3\exp(2C_*(1+R_j))
$$
since $T_j<R_j$ eventually. Then $E(\tau)\ge (1+R_j)^3$ throughout and only $o(1)$ proper time of the original geodesic is used. This selection is for convenience, not a lower bound on the rate of blowup at a specified distance from the end.

Section 2 gives continuation down to the common $\tau_0$ or $h=0$. The latter is impossible since $k_j$ remains positive and the projected curve stays in the chronological future of the achronal $C_0$. There is also ample original proper time to continue backwards. Hence the entire $x_j$ in (3) exists.

There is a uniform $c_0>0$ with $d_\Sigma(r)\ge c_0 v(r)$ for all sufficiently late $r\in C_0$. In fact go back along the unit timelike $T_o$ in the known exterior there. We have $T_o(v)=1$ and $T_o(u)=1/(4\Omega^2)$ bounded above and below by positive constants by ExteriorDelay.md (6). Thus for a sufficiently small fixed multiple of $v(r)$ in proper time, $v+u$ stays positive, $u\le-w_b$, and ordinary continuation in the compact optical triangle applies. The preceding point has a past timelike curve to $\Sigma$ by the Cauchy property. This proves the bound and therefore the last line of (3). It also gives (5) under the bounded time separation stated after (6).

## 4. Passage to a ray

On any compact interval in $[\tau_0,\infty)$ the original parameters $x_j(\tau)$ range over a compact set if missing parameters are included. They have bounded speed there by the pullback metric comparison. Pass diagonally to a locally uniform limit $X$. Every point of the limit is missing, since at an existing parameter its images would converge in $M$ while $d_\Sigma$ tends to infinity by (3). The distance to the initial slice is bounded on compact subsets in its future by the Cauchy property, compact diamonds and a smooth temporal function. Thus $h(\tau)=L(q(\tau))\ge 2h_0$ and $h(\tau)\le D_1<D$. On the bounded coordinates used here the pullback metric extends continuously to the graph even before changing charts. Indeed the label components have bounded derivative in $h$ by $\mathcal L_T g=2\operatorname{sym}\nabla T^\flat$ and uniform comparison. All other components are determined by $d\tau$. Vertical limits are continuous in both variables by comparison at a height just below the Lipschitz top. The limiting metric is nondegenerate by (1) of ObserverExtension.md. The closed cone argument of §6 there proves future causality of $X$, which is nonconstant with the given time parametrization. No affine parametrization of this limiting curve is claimed.

The angular estimate of §2 on $[\tau,T_j]$ gives
$$
        \operatorname{dist}(\Theta(q(\tau)),n)
                      \le C(\tau^{-\lambda/2}+\tau^{-\nu}) .
$$
Apply OpenDelay.md (1) first on any fixed compact subinterval on which the approximating arcs eventually stay above $h_0$. They do by convergence. For its comparison extending to $T_j$, start at any fixed $s\ge \tau_0$ and stop first at height $h_0$ if necessary. The height starts above $3h_0/2$ for large $j$, and the loss is less than $h_0/4$ by increasing $\tau_0$. Hence there is no such stop. The same estimate all the way to $T_j$ gives
$$
                  h(s)\le d+Cs^{-\epsilon}.
$$
The lower limit as $s\to\infty$ is at least $d$ by the marking convergence and definition. This proves (2).

For any fixed $R>2\tau_0$ the continuous function $\bar v(x_j(\tau))=2(\tau-h_j(\tau))$ starts below $R$ and ends above it for all large $j$. Choose any crossing. Its time lies in $[R/2,R/2+D_1]$, so a subsequence converges to a time on $X$ with that label radius. The corresponding points satisfy (3) and the stated boost conclusion. In particular there are genuine short-label observers arbitrarily near this missing point meeting observers from unbounded initial radii. This statement does not transfer the unbounded separation to the one fixed line at the limiting label.

## 5. Directions

If $\min(d,b_{2/3})$ is infinite throughout one open hemisphere, then so is $\min(d,b_{1/2})$, and the exhausting conclusion follows by DirectionalObstruction.md §3. Thus under failure the finite directions of the former minimum meet every open hemisphere. The finite positive-spanning argument of §6 there gives four to six as asserted. At a direction with finite $b_{2/3}$ use the failure through $D>b_{2/3}$ for neighborhood radius $1/j$, lower radius $j$, constant $j$ and exponent $2/3+1/j$ to obtain (4). Otherwise Theorem 1 applies in full. The proof with $1/2$ is identical using only (a). Under the first two local hypotheses after Theorem 2 any direction of finite $d$ in the hemisphere would contradict (3) on every sufficiently late fixed section in the proposed neighborhood, using $D>d$ and the marking convergence. This gives the asserted sufficient test. The last version follows from (a).

**Scope.** A possible pathology left by this proof involves incomplete probes of small signed tidal primitives which receive signals from unbounded radii near their endpoints. Neither an assumption on the spatial topology alone nor compactness of individual diamonds eliminates that possibility. The theorem also gives no genericity of the required decay. The four to six directions are necessary for failure of A26 in a spacetime that is future inextendible as in Theorem 1.
