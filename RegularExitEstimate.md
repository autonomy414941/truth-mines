# Comparing homogeneous vacuum metrics with a regular but possibly twisted exit

**Paper proof.** The main distinction from ConeLinearEstimate.md is that the homothety is allowed to be spacelike on the exit. A double-null chart need not stay regular even when the affine chart is regular. We put the exit at a fixed face by a translation of an affine parameter, cut off near the entrance. Nullity of the graph gives an invertible first-order scalar equation for the unknown translation. This replaces the resonant double-null lapse equation. The first, degenerating Bianchi row now has a nonzero angular transport at the exit. Both changes matter for comparison of arbitrarily close data.

## 1. Gauge and passage to a closed wedge

Use $u<0<v$, $r=v-u$, $y=v/r\in[0,1]$, $a\in S^2$, omitting the vertex. As in ConeLinearEstimate.md use Cartesian coordinates $(u+v,ra)$, flat metric $m$, and $C^k$ norms of Cartesian components and their ordinary derivatives on $r=1$. We reinstate $u=0$ or $v=0$ when discussing the faces. A homogeneous metric has Cartesian components of degree zero, and $K=u\partial_u+v\partial_v$. The letter $r$ here denotes the wedge radius and not the local affine coordinate of AffineConeExit.md.

Fix a smooth scalar function $\chi$ of $y$, identically zero near the first third and identically one near the last third, and put
$$
          d(u,v)=v\chi(y).
$$
For a small angular function $\mu$ consider the gauge
$$
 \begin{aligned}
  g&=-4Q\,du\,dv+4C\,dv^2+
               \gamma_{AB}(d\theta^A-B^A dv)(d\theta^B-B^B dv),\\
  Q&=1+\mu\partial_u d,\qquad
  l=Q^{-1}\partial_u,\qquad
  n=\partial_v+B+b\partial_u,\qquad b=C/Q .
 \end{aligned}                                                       \tag{1}
$$
Here $C$ is a scalar. Both displayed vectors are null with $g(l,n)=-2$, and $l$ is affine. For this note we impose
$$
     C=B=0\ \text{at }v=0,\qquad C=0\ \text{at }u=0 .                \tag{2}
$$
There is no vanishing assumption on $B$ at the exit. The null graph condition is
$$
             \mathcal C(g)=g_{vv}-g_{vA}\gamma^{AB}g_{Bv}=0
                               \quad\text{at }u=0 .                 \tag{3}
$$

Here is how (1) arises for a small incoming FG solution in the regular alternative of AffineConeExit.md. First work throughout the open wedge in the $dv$-shift double-null gauge denoted by $(w,v,a)$ with lapse squared $q$ and incoming angular marking. This is obtained as in OutgoingTwist.md §4. The transport of the original angles is regular at the entrance by that note's §3 applied there only. The new angles agree with the future angles after a small relabeling independent of the optical variables. No regularity of this double-null system at the exit is presumed. At $v=0$ one has $q=1$ and $\partial_v q=0$, also in the new angles since $q$ is constant on the face and the optical variables are unchanged.

Introduce an affine coordinate and its terminal translation
$$
     \widehat u=w+\int_{-\infty}^w(q(z,v,a)-1)\,dz,\qquad
     v\mu(a)=\widehat u(0,v,a).
$$
The integral at $-\infty$ converges with angular derivatives by the two entrance jets and homogeneity. Concretely its correction to $w$ is $v\int_0^{v/(v-w)} (q(y',a)-1)\,dy'/(y')^2$ with the unit-wedge notation. The upper endpoint also converges by AffineConeExit.md §2, with any fixed required finite number of angular derivatives, giving a small $\mu$ in these norms. Near the exit
$$
       v\mu-\widehat u=\int_w^0 q(z,v,a)\,dz
$$
is exactly the positive transverse affine distance of that note, after exchanging and reversing the old optical variables. Set $\widehat u=u+\mu d(u,v)$. With small $\mu$ this is an increasing change from $(-\infty,0)$ to $(-\infty,v\mu)$ at each $v,a$. Near the exit $-u$ is the transverse affine distance. In the middle the changes of variables are regular with uniform bounds, and near the entrance $\widehat u=u$. The metric therefore has the form (1) with (2), and is close to flat on the whole closed wedge in any prescribed finite order by the affine regularity result. At the entrance the vanishing of $B,C$ follows also from the $O(v^2/|w|)$ affine correction with vanishing first jet.

Every prescribed finite list of entrance jets is a smooth finite-order differential expression in the incoming FG data. Indeed the original $du$-shift jets and the transport of angles are computed in FiniteTwist.md §2. Integration at the lower limit for $\widehat u$ simply divides each Taylor coefficient of order $j\ge2$ by $j-1$ in the formula above. Invert the change with derivative one at the face and pull back. No dependence on $\mu$ occurs near that face. In particular the metric of the entrance and its angular unit-slice trace-free first transverse derivative are unchanged by this last change.

## 2. Linear estimate

Let $g$ be homogeneous vacuum satisfying (1), (2) and close to flat through sufficiently many finite orders. For a homogeneous variation $h$ assume
$$
 h_{uu}=h_{uA}=0,\qquad h_{uv}=-2\dot\mu\,\partial_u d,\qquad
                    h_{vv}=h_{vA}=0\quad\text{at }v=0,               \tag{4}
$$
where the first three conditions hold throughout and $\dot\mu$ depends on angle alone. Define
$$
       S=D\operatorname{Ric}_g h,\qquad
       \Xi=D\mathcal C_g h|_{u=0}=h(n,n)|_{u=0},
$$
and use the incoming jet norm $I_N$ of ConeLinearEstimate.md §1. At $u=0$ take $v=1$ in the scalar norm. No linearized equation is assumed.

**Theorem.** For each $k\ge2$ there are $N>k$, a smallness threshold and a constant independent of the background and variation in those bounds such that
$$
       \|h\|_{C^k}+\|\dot\mu\|_{C^{k+1}}
        \le C_k\big(I_N(h)+\|S\|_{C^N}+\|\Xi\|_{C^N}\big).           \tag{5}
$$
The background closeness is in $C^N$, with $g,h$ individually of class at least $C^{N+6}$. The right side involves the scalar gauge error only at the exit and the prescribed entrance jets, besides the linearized Ricci source.

Put $X=f\partial_u$ with $Q f=d\,\dot\mu$. Then $h'=h-\mathcal L_Xg$ satisfies
$$
               h'_{u\alpha}=0,\qquad D\operatorname{Ric}_g h'=S .
$$
This follows by direct differentiation, since $(\mathcal L_Xg)_{uv}=-2\partial_u(Qf)$, and naturality of Ricci in vacuum. The variation is unchanged near the entrance. We show first that
$$
               \|h'\|_{C^{k+5}}\le C(I_N(h)+\|S\|_{C^N}).            \tag{6}
$$

## 3. The variable-background evolution

We use the coframe, connection and Weyl variation construction of ConeLinearEstimate.md §§2–4. We detail the needed changes to its principal part and end estimates. The frame at the background is now $l,n$ from (1) and an angular orthonormal pair. With the auxiliary metrics $g+\varepsilon h'$ the first vector stays affine since its metric dual is fixed at $-2dv$. The frame connection on that vector is prescribed unchanged by transport from the entrance. The proof of regular initialization in §2 there applies verbatim to (1) because $Q=1$ near $v=0$ and the $vv,vA$ slots of both metrics vanish along $v=0$. In Cartesian components the connection matrices along $l$ vanish there. The transported frame variations have all the stated entrance jet bounds. The Cartan transport equations for $D$ (the coframe and connection variations) are unchanged in form. In particular the coefficient of $\partial_y$ is $y$ after regular multiplication.

For the five self-dual Weyl variation components $\omega_j$ of that note the paired principal operators are again $n,\ l$ on the diagonal and the same conjugate angular pair off the diagonal. There is no derivative of a variation of the frame in these Weyl rows. In the unit-slice variable $y$, the coefficient for $n$ is now
$$
                    a=1-y+yb .
$$
It is positive for $y<1$, since $b$ vanishes at $1$ and is small in $C^1$. The time matrix thus has diagonal $(a,a+y/Q,a+y/Q,a+y/Q,y/Q)$. The angular matrices remain Hermitian, since the angular advection of $n$ is real. All these formulas act on fixed-degree Cartesian or frame components with ordinary zeroth-order corrections for the degrees.

The proof of (12), (13) in ConeLinearEstimate.md on $0<y\le1/2$ now applies with the identical degeneracy at zero. Explicitly fix an angular order $m_*$, for instance $4k+80$. Angular commutators on a vanishing time coefficient have the same factor $y$. The energy derivative is bounded above by $C_*E/y+C_*\|F\|_{H^{m_*}}^2$ for the system with right side $F$. Choose a Taylor order $L>C_*+m_*+10$ after fixing this bound at $m_*+O(1)$ background orders. Subtract the entrance Taylor polynomial through order $L$ in $D,\omega$. Its coefficients are given by the linearized frame equation and the entrance jets, and the remaining source vanishes through order $L-1$ with controlled $L$th derivative. Thus multiplication by $y^{-C_*}$ and integration from zero gives the estimate through the middle and a bound on all components at $y=1/2$ in angular $H^{m_*}$ by
$$
                         C\mathcal B,\qquad
                  \mathcal B=I_N(h)+\|S\|_{C^N}.
$$
Here one can choose $N>2L+2m_*+80$. The bound through the first half includes the required mixed derivatives by differentiating the system as there. Only this half uses Taylor subtraction.

## 4. Angular drift at the upper face

At $v=1$ use $x=-u/v$. As in ConeLinearEstimate.md §3, on degree $-2$ components
$$
             n=-(x+b)\partial_x-2+B^A\partial_A,\qquad
             l=-Q^{-1}\partial_x .
$$
The first row, with $\alpha=\omega_0$ and $U=(\omega_1,\ldots,\omega_4,D)$, now reads
$$
       xA\partial_x\alpha+(1+c_0)\alpha
           =B^A\partial_A\alpha+P^A\partial_A U+P_0 U+F_0,\qquad
                        A=1+b/x .                                   \tag{7}
$$
The scalar $A$ is real positive and $A-1=O(\delta)$ in all used norms for background radius $\delta$, by division at zero. The real sphere velocity $B=O(\delta)$, not necessarily $O(x)$. The possible complex coefficient $c_0$ and its angular derivatives satisfy $O(x)+O(\delta)$. These facts follow by smooth dependence on the metric and frame jets and the flat computation of the first-row coefficient in ConeLinearEstimate.md §3. Namely at flat space $-2$ from homogeneity plus $1$ from the angular connection gives $-1$ before reversing signs. This computation is used only at the flat metric, so no parallelism on the nonflat exit is needed.

The $U$ rows have a uniformly positive, smooth time matrix, with no $\partial_x\alpha$. The full principal angular matrices are Hermitian as before. All coefficients and required derivatives are bounded, and $F_0$ and the analogous sources are bounded by $C\mathcal B$. The implicit constants below are uniform for sufficiently small $\delta$ with the given finite orders. Write $\|\cdot\|_j$ for angular $H^j$. The angular energy obeys
$$
 \begin{split}
  E&= x\sum_{i\le m_*}\int A|\not\nabla^i\alpha|^2+E_U,\qquad
                           E_U\asymp\|U\|_{m_*}^2,\\
 E'&\ge -(1+C\delta)E/x-Cx^{-1/2}(E+\mathcal B^2).                   \tag{8}
 \end{split}
$$
Use a fixed bundle connection and sphere measure or the fixed partition convention of ConeLinearEstimate.md. In the first line the integral for $\alpha$ denotes contraction in that fixed norm. Differentiating $xA$ contributes $(1+O(\delta))\|\alpha\|_{m_*}^2$ and the second term of (7) contributes $-2\|\alpha\|_{m_*}^2$ up to $C(x+\delta)\|\alpha\|_{m_*}^2$. Angular transport from $\alpha$ to itself contributes $O(\delta)\|\alpha\|_{m_*}^2$ after integration by parts and commutation. The new time commutators in this row contain an angular derivative of $xA$, bounded by $C x\delta$. By (7),
$$
       x\|\partial_x\alpha\|_{m_*-1}
               \le C(\|\alpha\|_{m_*}+\|U\|_{m_*}+\mathcal B).
$$
Thus these commutators also cost at most $C\delta\|\alpha\|_{m_*}^2$ in pure $\alpha$ terms. The remaining terms are bounded by $C x^{-1/2}(E+\mathcal B^2)$ as in (14) there, using the nondegenerate rows for $U_x$ and the Hermitian cancellation of the mixed leading terms. The comparisons in the $\alpha$ norm use $A=1+O(\delta)$. This proves (8).

Take the smallness so that $C\delta<1/8$. Integrating backwards gives $E\le C\mathcal B^2 x^{-1-1/8}$ and in particular
$$
                    \|U\|_{m_*}\le C\mathcal B x^{-9/16}.
$$
For clarity we can lose the sharper power and use $x^{-5/8}$. Divide (7) by $A$ and put $w=x\alpha$. Its equation after division by $x$ has transport velocity of size $C\delta/x$ in angular norms, zeroth order coefficient at most $C\delta/x+C$, and source bounded in $H^{m_*-1}$ by $C(\|U\|_{m_*}+\mathcal B)$. The same bounds apply on fixed bundle patches with rotations using a fixed connection. Angular transport from $s$ to $x$ for this homogeneous equation has operator norm at most $C(x/s)^{C\delta}$, for $0<s<x$, by differentiating the angular norm, integrating the real advection by parts and commuting angular derivatives. Choose $C\delta<1/8$ at all needed orders. The term from $s$ vanishes as $s\to0$ since $w(s)=O(s)$ for the individual smooth variation. Its individual bound need not be uniform. Hence
$$
        \|w(x)\|_{m_*-1}\le C\mathcal B
                  \int_0^x (x/s)^{1/8}s^{-5/8}\,ds
             \le C\mathcal B x^{3/8}.
$$
This bounds $\alpha$ by an integrable power. Integrating $U_x$ from $1$ to $x$ in $H^{m_*-2}$ now gives a uniform $C\mathcal B$ bound on $U$. Repeat the estimate for $w$ with a bounded source in $H^{m_*-3}$ to obtain $w=O(\mathcal B x)$, hence a uniform bound for $\alpha$.

Time derivatives follow by induction. First control $\partial_x^j U$ by the regular time rows, using lower time derivatives and one angular derivative. For the other row write (7) after division by $A$ in the form
$$
      x\partial_x\alpha+(1+c_1)\alpha
                =V^A\partial_A\alpha+\widetilde P^A\partial_A U
                                +\widetilde P_0 U+\widetilde F_0 ,
$$
where $c_1=O(\delta+x)$ and $V=O(\delta)$ with angular derivatives. After $j$ differentiations use $w_j=x^{j+1}\partial_x^j\alpha$. Its homogeneous evolution has the same bound as for $w$ and the source has an additional factor $x^j$, using the just estimated derivatives of $U$ and the lower time derivatives through one angular derivative. Again $w_j(s)=O(s^{j+1})$ individually. The integral gives $w_j=O(\mathcal B x^{j+1})$. This costs at most two angular orders at each stage, within $m_*$. Together with the entrance estimates, the varied coframe gives (6).

## 5. Recovery of the translation

At the exit $Q=1$ and $f=v\dot\mu$. Using $g(n,n)=0$,
$$
     (\mathcal L_Xg)(n,n)=4Q(f\partial_u b-n f).
$$
Indeed $[f\partial_u,n]=f\partial_u B+(f\partial_u b-n f)\partial_u$, the first term angular and perpendicular to $n$. Thus at $v=1,u=0$
$$
       (1-\partial_u b+B^A\partial_A)\dot\mu
                            =\tfrac14(h'(n,n)-\Xi).                  \tag{9}
$$
The operator on the left has a coercive angular $H^{k+3}$ estimate for sufficiently small background radius. Pair with $\dot\mu$ in this Sobolev inner product, integrate the transport by parts and bound its commutators by $C_k\delta\|\dot\mu\|_{H^{k+3}}^2$. The same bound holds for the multiplication by $\partial_u b$. Absorb both and use (6) and angular Sobolev embedding. This bounds $\dot\mu$ through $C^{k+1}$ and hence the metric Lie derivative through $C^k$. It proves (5). This is an a priori estimate, so we do not require onto solvability on a fixed angular function space.

## 6. Flat uniqueness using only the physical first input

We record a useful consequence at $g=m$. If a sufficiently regular homogeneous variation $F$ obeys (4), $D\operatorname{Ric}_m F=0$, $\Xi=0$ and
$$
             F|_{y=0}=0,\qquad
            (\partial_y F_{AB})^{\rm tf}|_{y=0}=0                    \tag{10}
$$
in round unit angular slots, then $F=0$. This permits identification of the first variation without computing every entrance jet.

Near $v=0$ restore the double-null condition to first order. Set
$$
       \psi(u,v,a)=-\tfrac14\int_0^v F_{vv}(u,z,a)\,dz,\qquad
       \widetilde F=F-\mathcal L_{\psi\partial_u}m .
$$
This vector is homogeneous of degree one in components. On a neighborhood of the entrance $\widetilde F_{++}=\widetilde F_{--}=\widetilde F_{-A}=0$ in the notation of CurvatureObstruction.md §2. Condition (10) is unchanged since $\psi$ vanishes with its first jet on that face. The local entrance calculation (5)–(6) there applies and gives zero first jet and zero linearized Riemann tensor on the entrance. Linearized Riemann at flat space is gauge invariant. Hence the global homogeneous curvature of $F$ vanishes by the spectral estimate (2) of CurvatureObstruction.md §1, with zero source and zero entrance curvature. That estimate does not require any exit normality or any gauge.

On the same small entrance neighborhood the three recovery equations (8) of that note apply to $\widetilde F$ with zero curvature. They give $\widetilde F=0$ there by integration from zero, using the zero first jet. In particular the first equation has zero integration constant by regularity at zero, and so does the equation for $y^3(B_A/y)'$. But $F_{uv}=0$ there by (4), so $\partial_u\psi=0$ there, and homogeneity and $\partial_v\psi|_{v=0}=0$ give $\psi=0$. Thus $F$ vanishes near the entrance and all its needed jets vanish. Estimate (5) now gives the result, taking sufficient finite orders throughout. One may choose the order needed in this paragraph at the beginning of the comparison argument. We used no restoration of a smooth double-null coordinate at the exit.
