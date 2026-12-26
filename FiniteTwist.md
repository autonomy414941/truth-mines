# Finite data with two untwisted cones are thin on every axial line

**Main paper theorem for audit.** We give a negative answer to [Shlapentokh-Rothman, *Twisted Self-Similarity and the Einstein Vacuum Equations*, Question 1, §1.3](https://arxiv.org/abs/2205.11715), strengthened to an open dense subset of a neighborhood of the flat incoming Fefferman–Graham datum. The new point here is a statement about **actual finite data**, not only limiting directions at the origin. We prove the same three-point bound on each affine line at finite amplitudes. This requires uniform comparison of four solutions whose differences can be much smaller than their distances to the origin.

This theorem concerns self-similar vacuum exterior geometry in $3+1$ dimensions. The given homothety is fixed. It makes no assertion that the data extend to an interior vacuum filling, that a smooth asymptotically flat Cauchy development has such a self-similar limit, or that future null infinity of generic such Cauchy data is complete.

### Reading order and provenance

The proof uses the genuine vacuum evolution of HomogeneousEntrance.md and HomogeneousEnergy.md with the endpoint regularity of OutgoingTwist.md §§1–4, the variable-background theorem of ConeLinearEstimate.md, and the flat-gauge inverse and rational adjoints in CurvatureObstruction.md §§1–2 and 4. The last note gives the finite coefficient calculation, also checked by AxialCheck.py. We credit the axial mode and the two specific adjoint functionals to [closed Truth Mines PR #787](https://github.com/tomato414941/truth-mines/pull/787). We do not need its machine-checked small-wedge nonexistence or persistence theorem as an input. GenericTwist.md gives an alternative argument with fewer PDE estimates for the assertion on limiting directions alone. No formal verification of the new paper argument is asserted.

## 1. The finite statement

On the unit round sphere $(S^2,\sigma)$ use smooth data in a small ball centered at zero in
$$
   \mathcal D=H^N(S^2;\operatorname{Sym}^2T^*S^2)
                    \oplus H^N(S^2;\operatorname{Sym}_0^2T^*S^2),
$$
for a sufficiently large **fixed finite** $N$. In the second space take the trace with respect to $\sigma$. With $p=(a,c)$ use the characteristic coordinates
$$
 \gamma_0=\sigma+a,\qquad
  (\partial_v\gamma)^{\rm tf_{\gamma_0}}|_{(-1,0)}
             = c-\frac{\operatorname{tr}_{\gamma_0}c}
                              {\operatorname{tr}_{\gamma_0}\sigma}\sigma ,
                                                                     \tag{1}
$$
in the incoming normalization $q=\Omega^2=1$, shift zero on $v=0$. Thus the second coordinate is the round trace-free part of the prescribed Neumann tensor. In the notation using $\widehat\chi$ the Neumann tensor in (1) is $2\widehat\chi$. For each unit $\xi\in\mathbb R^3$ define on unit labels $A\in S^2$
$$
   z(A)=\xi\cdot A,\quad R(A)=\xi\times A,\qquad
   d_\xi=(0,6(dz\otimes R^\flat+R^\flat\otimes dz)).
$$
The flat sign uses $\sigma$.

Call a smooth small datum exceptional if $K$ is null on the **whole** outgoing cone of the small self-similar exterior. This includes all solutions with outgoing FG geometry. Let $\mathcal E$ be the resulting subset of the ball.

**Theorem 1.** For a sufficiently small ball $\mathcal B\subset\mathcal D$, the relative $H^N$ closure of $\mathcal E$ in $\mathcal B$ satisfies
$$
      \#\{\lambda\in\mathbb R:\ p+\lambda d_\xi
                      \in\overline{\mathcal E}^{\,\mathcal B}\}\le3    \tag{2}
$$
for every $p\in\mathcal D$ and every unit $\xi$. In particular an open dense subset of the smooth data in $\mathcal B$ produces $K$ spacelike on a nonempty open portion of the exit. This holds for both the indicated Sobolev relative topology and the smooth topology. One can perturb along **any** of the stated directions, leaving the incoming sphere metric fixed, and every sufficiently small nonzero perturbation on that line then produces twist (the threshold may depend on the starting point and the axis). At the origin the conclusion holds for all sufficiently small nonzero purely axial amplitudes.

The last consequences are immediate from the closed-set bound and positivity of the limiting angular metric. Indeed in the outgoing gauge the cone value of $g(K,K)$ at $v=1$ is the squared length of the shift trace, as in OutgoingTwist.md §1. A finite set on a line has no other points arbitrarily close to any given point. Adding $\lambda d_\xi$ is small in every fixed smooth norm when $\lambda$ is small. The use of a closure in (2) obviates any assertion of continuity of the nonlinear scattering map at a twisted geometry.

## 2. The class of closed-wedge representatives

**Lemma 2 (uniform passage to an actual closed wedge).** Fix any sufficiently large finite $P$ and any sufficiently small $\delta>0$. After taking the input order high enough and the radius small enough, uniformly for **both** varying data in (1), every exceptional solution has on the full wedge a representative $g$ in the gauge and with the two face conditions of ConeLinearEstimate.md (1)–(2), satisfying
$$
                            \|g-m\|_{C^{P+1}}\le\delta              \tag{3}
$$
in the Cartesian-component convention of those notes.

Here are the uniformity and order details. The original exterior results to compare are [Rodnianski–Shlapentokh-Rothman, Theorem 1.3](https://arxiv.org/abs/1705.09674) and [Shlapentokh-Rothman, Theorem 6.3 and Corollary 6.1](https://arxiv.org/abs/2205.11715v2). To avoid inferring a uniform order prescription from the latter, use the direct proofs in HomogeneousEntrance.md and HomogeneousEnergy.md as in the revised OutgoingTwist.md §2. These are independent of the closed-wedge inverse estimate. Set
$$
     \lambda=1,\qquad m_0=P+8,\qquad N_0=5m_0+40 .
$$
Use the angular order $N_0+20$ for (10) of OutgoingTwist.md at a fixed sufficiently small loss $0<d<1/10$. HomogeneousEnergy.md (3) on the reversed half with loss below $d/4$ controls $q^{\pm1}-1$ directly, and hence $|\Omega-1|\le |q-1|$ separately from the estimate on $\log\Omega$. Also $A=qJ$ and the conormal error in $A$ is controlled there. The incoming smooth collar is supplied by HomogeneousEntrance.md for exactly $\sigma+a$ and the trace projection in (1), a smooth map on the small Sobolev ball. No roundness of the input metric is required.

More explicitly, let $k_E$ be any sufficient finite input order for that energy estimate. Choose $k_B\ge N_0+30+k_E$ for a compact positive-ratio band and the choice of the two angular transports at the middle section. The extra orders cover the initial differentiated frame and at least two ordinary transverse derivatives. Use the small smooth incoming collar with enough regular Cauchy orders for the band and order $m_0$ on the collar, increasing the input Sobolev degree for these **before** shrinking the ball. The order cost for a band in the two original optical functions can equivalently be taken from regular spacelike Cauchy stability at order $k_B+20$ on compact annuli followed by solving two smooth eikonal equations and transporting angles. The common lower positive ratio for the band can be fixed after this order has been selected by HomogeneousEntrance.md. The smallness constants for the band and the energy may depend on that fixed ratio. A finite number of compact subintervals needs only one Cauchy order, by propagating the regular wave solution on the full flat comparison band first and recovering the optical chart there. The induced metric at $v=-u$ is $4q\,du^2$ plus the positive angular square. For the alternative homothetic coordinate in SR, the flat angular factor is $u^2(1+\rho)^2\sigma$ by $\rho=-v/u$, agreeing with (84),(97). Thus the middle-band comparison does not require the discrepant factor printed in (95).

For exceptional data both shift traces vanish. Lemma 2 of OutgoingTwist.md gives ordinary $C^{m_0}$ estimates at both ends. The incoming angular transport (13) there loses at most one order and its metric pullback one further order. The angular relabeling relating this chart to the outgoing one on the middle section extends independently of $u,v$, so it takes the outgoing shift to its pushforward and preserves its zero trace. It preserves $l,n$ geometrically and hence all three covariant identities at the exit checked below. These operations have a fixed margin above $P+1$. Choosing the smallness constants in reverse order as in OutgoingTwist.md §2 gives (3). This is a fixed bound. Its dependence on the amplitude of an individual solution is not being used. The following proof in fact applies to any closed-wedge metrics satisfying the stated smallness and entrance conditions, without needing uniqueness for them.

**Entrance coefficients.** Every specified finite list of jets at $y=v/(v-u)=0$ in this last gauge is a smooth differential expression of finite angular order in (1). More precisely the assertion holds for all jets used below if we leave sufficiently many spare orders in (3). To verify it, start **before** angular transport, in the $du$-shift notation of OutgoingTwist.md equations (4)–(9). Write primes temporarily for $\partial_v$ at $u=-1$. At the entrance we have
$$
    f=0,\quad b=0,\quad \eta=\bar\eta=0,\quad\psi=0,\quad
    b'=0,\quad C=-I,\quad C'=A .
$$
Here $f=\log\Omega$. These facts follow from the normalization and the zero-trace argument in that note. Equation (9) there forces $\mathcal K=0$. The Gauss equation then fixes $\operatorname{tr}A=2K_{\gamma_0}$, and the trace-free part of $\gamma_0 A$ is half the tensor in (1). Equation (6) gives $\psi'=0$ and hence $f'=0$ by $\psi=vf'+b(f)$. In particular $q'=0$.

To recover higher jets, suppose all fields $\gamma,b,\eta,\psi,f,J$ are known through order $j$, where $J=q^{-1}A$. Use (6) there for the derivatives of $\gamma,b,\eta,\psi$ of order $j+1$. Each quotient of a vanishing field by $v$ is then known through order $j$ by Taylor's formula. Substitute in the equations for $f'$ and $J'$ as at the end of that note's §3. This determines the next two derivatives. The division uses only fixed nonzero integer denominators. At most two angular orders are needed in the first group, including for $K_\gamma$. At most two further orders suffice in the divided group, which uses $E/v$ and an angular derivative of $\eta/v$. Thus a loss of four angular orders per step suffices. Apply the same recursion to the transport $\partial_v\vartheta=-(b/v)(\vartheta)$ for the new labels. The angular map equals the identity with zero first $v$ derivative at zero, and every jet of the map, inverse and pulled-back metric is determined. There may be a fixed finite loss for computing a metric jet from a map jet. Homogeneity restores ordinary Cartesian and $y$ derivatives. In particular at the entrance, in the final $dv$-shift gauge, $q=1$, $\partial_v q=0$ and the shift vanishes. Only $\gamma_0$ contributes a nonflat zero-order slot.

At the exit apply the same endpoint calculation with $u'=-v,\ v'=-u$. The value of $f$ may now depend on angle. However $\eta=0,\ \psi=0,\ C=-I$ in the reversed unit normalization still hold, independently of that value. With $l=q^{-1}\partial_u,\ n=\partial_v+b$ in the final gauge this gives $\nabla_n l=0,\ \nabla_n n=0,\ \nabla_E n=E/v$ by the connection formulas in OutgoingTwist.md §3. Thus all hypotheses (2) in ConeLinearEstimate.md are satisfied, and differences of any number of representatives obey the linear gauge restrictions (3) there.

We can use representatives also for data in the relative closure. For a convergent sequence of exceptional data, take a subsequence of the representatives converging through order $P$ on the compact slice by (3). The limits give actual metrics with the same regularity through that order on compact annuli, vacuum, gauge, homogeneity and normality at the faces. All required entrance jets agree with the differential expressions just obtained by Sobolev convergence at sufficiently high $N$. They satisfy the fixed bound at order $P$. This use of compactness does not require that the solution associated to the limiting datum by any other construction agree with the limit.

## 3. Divided differences on possibly disconnected sets

Take up to four distinct data on one line in (2), in increasing order along the line. By rotation use the third axis. Write the points as $p_0+t_i d_\xi$, with $0=t_0<\cdots<t_j$ and $j\le3$. Choose one of the above representatives $g_i$ for each. No assumption is made on the intermediate points of the line. For quantities defined just at the nodes write
$$
  [i]F=F_i,\qquad
  [i,\ldots,j]F=
     \frac{[i+1,\ldots,j]F-[i,\ldots,j-1]F}{t_j-t_i}.
$$
We also use ordered subsets of nodes, with intermediate indices omitted. The order of a divided difference is one less than its number of nodes. We shall prove
$$
                     \|[0,\ldots,j]g\|_{C^{r_j}}\le C_j,\qquad
                              j=1,2,3,                              \tag{4}
$$
and similarly for every ordered subset of the corresponding size. The constants are independent of all the gaps. The order $r_3$ can be prescribed in advance, say $r_3=12$. The earlier $r_j$ will be chosen higher.

Some bounds follow directly from the data. Every finite-order entrance jet of any divided difference up to order three is bounded, when the input order and the available metric order permit its computation as in §2. Indeed restrict the smooth finite-jet expressions to the whole line segment of **input** data. They have bounded first three derivatives there by smoothness and the Sobolev bounds. The ordinary divided-difference estimate follows by the integral formula over the simplex, also for Banach-valued expressions by duality. This uses no solutions off the selected nodes.

Let $\mathcal L_g=D\operatorname{Ric}_g$ and
$$
            \mathcal C(g)=g_{vv}-g_{vA}(g_{\rm ang}^{-1})^{AB}g_{Bv}.
$$
Then $\mathcal C(g_i)=0$ and $D\mathcal C_g H=H(n,n)$ in (1) of ConeLinearEstimate.md. Both the Ricci and this gauge equation are finite products, sums, derivatives through at most order two, and matrix inversions with bounded inverse on our compact slice in regular charts. All norms below can be taken on a slightly enlarged fixed radial annulus using homogeneity.

### First differences

Let $M_j$ be the order $N$ of the estimate in ConeLinearEstimate.md for output order $r_j$. Starting at $j=3$, choose $r_{j-1}\ge M_j+10$ successively for $j=3,2$, also taking $r_1\ge40$. Put $H=g_b-g_a$ for two selected representatives and $\Delta=t_b-t_a>0$. Taylor's formula at $g_a$ in the two equations gives
$$
   \|\mathcal L_{g_a} H\|_{C^{M_1}}
           +\|D\mathcal C_{g_a}H\|_{C^{M_1}}
                        \le C\|H\|_{C^{M_1+2}}^2 .
$$
The bound on the entrance data is $I_{M_1}(H)\le C\Delta$. Thus
$$
         Y:=\|H\|_{C^{r_1}}
                       \le C\big(\Delta+\|H\|_{C^{M_1+2}}^2\big).
$$
Fix $P>2(M_1+2)+10$ also above all other required metric orders, and require a small fixed bound (3). Interpolation as in GenericTwist.md §2 gives
$$
   \|H\|_{C^{M_1+2}}\le C Y^\theta\|H\|_{C^P}^{1-\theta},
          \qquad \theta=\frac{P-M_1-2}{P-r_1}>1/2.
$$
Choose the fixed small bound so the superlinear error absorbs into $Y/2$. This gives (4) for $j=1$.

### Second and third differences

Suppose (4) holds at all earlier orders, with the chosen higher differentiability. For any ordered list of $j+1$ nodes, relabel them $0,\ldots,j$ and put $H=[0,\ldots,j]g$, $\Delta=t_j-t_0$. The recursion itself gives
$$
                             \Delta\|H\|_{C^{r_{j-1}}}\le 2 C_{j-1}. \tag{5}
$$
This costs the total width only. Use the exact product rule
$$
             [0,\ldots,j](AB)
                     =\sum_{i=0}^j [0,\ldots,i]A\ [i,\ldots,j]B ,
$$
valid in order also for matrices. For inverses use it on $G G^{-1}=I$. The only top-order term of the inverse is $-G_0^{-1}([0,\ldots,j]G)G_j^{-1}$ and all remaining terms are products of lower-order differences and undifferenced factors. Differentiation in space commutes with the divided differences.

Apply this to the equations $\operatorname{Ric}(g_i)=0$ and $\mathcal C(g_i)=0$. Terms involving only lower differences are bounded in $C^{M_j}$ by induction. In each term involving $H$ or its first two derivatives there is only one such factor. The other factors are evaluated at endpoint data, and replacing all of them by their values at the first node gives exactly $\mathcal L_{g_0}H$ or $D\mathcal C_{g_0}H$. The replacement errors in the coefficients are bounded by $C\Delta$ in $C^{M_j}$ by the first difference estimate, including the necessary spatial derivatives. Thus the errors after multiplication are bounded by a constant by (5). We obtain
$$
      \|\mathcal L_{g_0}H\|_{C^{M_j}}
        +\|D\mathcal C_{g_0}H\|_{C^{M_j}} + I_{M_j}(H)\le C .
$$
The variable-background theorem proves (4) at order $j$. The estimates for subsets use precisely the same reasoning. This proves all the required bounds.

For clarity about the choices of orders, first choose $(r_j,M_j)$ in reverse order as above, independently of the input Sobolev order. Next choose $P$ above the indicated interpolation and regularity thresholds, also leaving room to compute the entrance jets through $\max_j M_j$ by the finite recursions. Fix the small control of the background at these orders. Only now take $N$ sufficiently large for the angular data expressions, Sobolev embeddings, and the finite exterior losses in OutgoingTwist.md. Then choose the data radius sufficiently small. For example the following choices with slack suffice. Write $N_{\rm ent}(k)$ for a sufficient input Sobolev degree of the direct incoming germ theorem with output order $k$ and no parameter derivatives. With the band orders of Lemma 2 take
$$
 \begin{aligned}
 r_3&=12,\qquad r_2=M_3+10,\qquad r_1=\max(40,M_2+10),\\
 J_*&=\max_j M_j,\qquad P=10(J_*+12)+100,\\
 N&\ge\max\{N_{\rm ent}(k_B+40),\, 6(J_*+5)+20\}.
 \end{aligned}
$$
For entrance order $J_*$ allow two angular derivatives initially, four per transverse step as above, one more per step for the transport and composition, two additional steps for the metric pullback, $J_*$ angular derivatives of the final jets and two for Sobolev embedding. The choice of $P$ also permits these operations on the individual representatives before taking limits. The last flow in §4 needs at most three spatial orders for time differences and at least six remaining orders. Increasing the auxiliary output order prescribed in (3) does not require repeating the choices of the three linear estimates.

## 4. Four exceptional nodes tending to flat data

Suppose no ball as in (2) exists. Fix the data order just chosen and take shrinking balls. From each take four distinct data of the relative exceptional closure on one permitted line. We can rotate to the same axis throughout. Use representatives from §2, all with a common sufficiently small fixed high bound. If desired take representatives of higher finite order throughout. In fact they converge to $m$ in $C^{r_1}$. To see this, compare each one with $m$ by the first-difference argument, replacing $\Delta$ by its data norm. The entrance jets differ by that amount by §2, and the other steps are unchanged. Here the line to zero need not be axial. The widths of the four-node sets tend to zero, since $d_\xi$ has fixed positive norm. Label the four nodes afresh with parameter $0=t_0<t_1<t_2<t_3$ relative to the first.

The first divided differences on every pair converge to the same linearized solution $h_{\rm v}$ specified in GenericTwist.md §3. We repeat the verification. Pass to any subsequential limit using (4) and compactness in $C^{r_1-1}$. At flat space it satisfies $Lh=0$ and $h_{--}=h_{-A}=h_{++}=0$, by the product rule and convergence of all the backgrounds to $m$. Here $L=D\operatorname{Ric}_m$ and $L_\pm=(1,\pm A)$. The entrance value vanishes because the incoming metric is constant along the data line and all nonangular slots are fixed there. The round trace-free entrance derivative in $y$ is the second component of $d_\xi$. Indeed in angular slots the derivative of $r^{-2}\gamma$ at the entrance is $\partial_v\gamma-2\gamma_0$, whose round trace-free projection equals
$$
   c+\left(\tfrac12\operatorname{tr}_{\gamma_0}\partial_v\gamma-2\right)
                                                       a^{\rm tf_\sigma}.
$$
The trace factor is fixed on this line by the entrance Gauss relation in §2. The limit is unique by Lemma 2 of CurvatureObstruction.md, with output order zero.

For $z=A_3$, $R_x=(0,-x_2,x_1,0)$ in Cartesian components and $h_0$ as in (11) of CurvatureObstruction.md, the solution is
$$
     h_{\rm v}=h_0+\mathcal L_Zm,\qquad
         Z=\tfrac12(1+s)(5-2s-s^2)z\,R_x .
$$
Indeed the linearized vacuum equation follows from (13) there and naturality. In the $-$ screen slot the two contributions cancel by
$$
   \tfrac32(s^3+3s^2+s-1)
       +(1+s)\partial_s\big[(1+s)(5-2s-s^2)/2\big]=0 .
$$
The two double-null diagonal entries vanish since all terms are paired with the rotation one-form. At $s=-1$ the $+$ screen contributions are $-6z$ and $6z$ times that one-form in unit slots. The angular restriction there vanishes and its $y$ derivative is the prescribed tensor since the scalar multiplying $R_x$ has $y$ derivative $6z$. This proves the identification.

For each node now pull the metric back by the flow of $Z$ for time $-t_i$, and denote the resulting metrics by $\widetilde g_i$. The homogeneous diffeomorphism preserves the wedge and the cones. All divided differences through order three remain uniformly bounded at least in $C^8$. Indeed the pullback operator as a function of the time parameter has derivatives given by iterated Lie derivatives, with at most one loss of a spatial derivative per time derivative. Apply the operator-valued product rule to the pullback acting on the values $g_i$. For the bounds on the differences of operators one can apply the usual integral formula to each fixed input metric separately. Thus the first differences all converge to $h_0$ and the metrics converge to $m$. Pass to subsequences for all second and third differences to converge through $C^6$.

The two successive second differences on $0,1,2$ and $1,2,3$ have a common limit $J$ because their difference equals $(t_3-t_0)$ times the bounded third difference. Denote the third limit by $D$. All are symmetric and degree zero in Cartesian components. Taking limits of the exact second and third divided differences of the vacuum equation gives, in the Taylor normalization of CurvatureObstruction.md,
$$
               LJ+Q(h_0,h_0)=0,\qquad
          LD+2Q(h_0,J)+T(h_0,h_0,h_0)=0.                           \tag{6}
$$
For detail, expand Ricci in the difference from $m$ through cubic order with the finite geometric series for the inverse matrix, leaving a remainder consisting of products with at least four difference factors (or their derivatives), times smooth bounded rational coefficients. Through order three the divided differences of those coefficients are bounded by the product and inverse rules. Every term in the remainder after division still has an undifferenced factor tending to zero. At order two only the consecutive first differences survive in the quadratic part. At order three there are the two splits $1+2,2+1$ and one cubic term with orders $1+1+1$. These statements are uniform even when one gap shrinks arbitrarily faster than another.

Apply $\Lambda$ of CurvatureObstruction.md §4 to the last equation of (6) and use both adjoint identities:
$$
 0=\mathcal M LJ+\Lambda T(h_0,h_0,h_0)
    =-\mathcal M Q(h_0,h_0)+\Lambda T(h_0,h_0,h_0)=16/33 .
$$
This proves Theorem 1.

## 5. Failure checks

* The number three comes from the third divided difference. The proof does not assert the existence of three exceptional data on any particular line or classify all two-cone geometries.
* Comparing only the first perturbation to its linearization at flat data would allow four exceptional points to cluster at separations much smaller than their distances from the origin. The comparison about the actual variable backgrounds in §3 addresses precisely this case.
* The linearized estimate is applied to differences of genuine regular metrics. One cannot apply it on a general twisted exit and infer bounded transverse curvature there. The argument imposes the upper-end regularity only on putative exceptional points via the analytic lemma following from zero outgoing shift.
* We only use asymptotic directions in the angular data space in the alternative GenericTwist.md argument. That separate result controls the tangent cone, which does not follow from the mere fact that a closed set has few points on each individual line.
* The geometric content is generation of a nonzero tangential component of $K$ at the exit. No assertion of a particular regularity threshold in a different spacetime chart is included.
