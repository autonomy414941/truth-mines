# A nearly quadratic bound for null action in four-dimensional vacuum

**Paper theorem for audit.** We prove an estimate for the action along a null generator of a regular hypersurface and its perturbations. The estimates are uniform without pointwise control of the connection or curvature. The application is the causal past bound in ExteriorDelay.md with **any gain strictly below one**, in place of a gain below $1/7$. See SquareRootCollar.md for the resulting criterion for Christodoulou A26.

Here is the idea. To bound a longitudinal sectional curvature along a generator, four-dimensional vacuum lets us use a spacelike sectional curvature. The angular components of the Ricci equation, viewed as a symmetric two-tensor equation, recover that curvature through the projection which kills symmetric gradients on a plane. In a moving chart on a smoothed null hypersurface there is only one coefficient of second derivatives which cannot be integrated by parts in those equations. It is the inverse metric in the conormal direction, small **throughout** the transverse disk because the hypersurface is null. This gives the Hessian of an integrated action at smoothing radius $\rho$, with a loss linear in the ratio of translation distance to $\rho$. Integrating in the smoothing radius and then allowing variable translations avoids any hypothesis on derivatives of the causal path beyond its velocity.

## 1. Local setting and statement

Work in an interior subball of a fixed coordinate ball of a smooth four-dimensional vacuum spacetime. Use signature $(-+++)$. Let
$$
     0<e<10^{-4},\qquad \gamma=1-e,\qquad p=4/e.
$$
Assume uniform bounds on $g,g^{-1}$ and $\|\partial g\|_{L^p}$ in these coordinates. Thus $g$ has a uniform $C^{0,\gamma}$ bound in the interior. Take a fixed graph patch of a smooth null hypersurface $\mathcal N$ of uniformly bounded $C^{1,\gamma}$ norm. A generator $\Gamma:[0,l_0]\to\mathcal N$ is affinely parametrized, with
$$
      V=\dot\Gamma,\qquad |V|\ge c_0>0,\qquad
                      \|V\|_{C^{0,\gamma}}\le C_0.                 \tag{1}
$$
Here $|\cdot|$ in coordinates denotes Euclidean size. Assume a uniform interior margin in the ball and graph. We can and do take $l_0$ sufficiently small, depending only on the uniform bounds and margins. Constants in the following estimates can depend on these and on $e$. Smoothness is used to identify a derivative in the limit, with no uniform estimates on higher smooth norms.

For $0\le l\le l_0$ put
$$
      I_l(Z)=\int_0^l g_{\Gamma(v)+Z}(V(v),V(v))\,dv,               \tag{2}
$$
where $Z$ is a constant small coordinate translation in **any** of the four directions. Write $g^\rho$ for the ordinary Euclidean heat smoothing at time $\rho^2$, after localizing the components by a cutoff equal to one with a fixed margin. An upper index $\rho$ on $I$ denotes the same integral with that metric. Use $D$ for ordinary derivatives in $Z$.

**Theorem 1.** Uniformly for $l$ as above and $|Z|,\rho>0$ sufficiently small, and also for $Z=0$, we have
$$
 \begin{split}
     |D^2 I_l^\rho(Z)| &\le C \rho^{-10e}(1+|Z|/\rho),              \tag{3}\\
     |I_l(Z)-I_l(0)-D I_l(0)Z| &\le C |Z|^{2-10e},                 \tag{4}\\
     |D I_l^\rho(Z)-D I_l(0)| &\le C \rho^{-10e}(\rho+|Z|).          \tag{5}
 \end{split}
$$
In particular, if $Y(v)$ is an absolutely continuous translation on $[0,l]$ staying in this small ball, and $S=\sup|Y|+\int_0^l |Y'|$, then
$$
 \left|\int_0^l \big(g_{\Gamma+Y}-g_\Gamma-\partial_Yg_\Gamma\big)
                          (V,V)\,dv\right|
      \le C\big(l\rho^\gamma +\rho^{-10e}(\rho+S)S\big).             \tag{6}
$$
The linear term is the derivative of the original smooth metric in the direction $Y(v)$ at each point. It will be combined with a velocity term by the affine geodesic equation. Bounds (3)–(6) themselves do not use that equation.

**Theorem 2.** In the observer and graph setting of AffineDelay.md §1, use the delay $H$ of (2) there. For any $0<\delta<1$, take $0<\kappa<1-\delta$ and $e$ so small that
$$
           100e<\min(\kappa,1-\delta-\kappa).
$$
With $h=H(P_0)>0$ small, use the time parametrization of AffineDelay.md §4. On every causal step from $P_0$ of length $0\le l\le d=h^\kappa$ in that parameter,
$$
           H(P(l))\ \ge\ h-C h^{2-40e}
                         \ \ge\ h-C d h^{1+\delta}.                 \tag{7}
$$
One can use any fixed multiple of $d$ as the upper bound, changing the constant. The dependence on $h$ here is in the units of the coordinate ball. All constants are independent of the particular causal path.

## 2. The smoothed Ricci equation

For $\rho$ small use $\bar g=g^\rho$. Gaussian bounds give
$$
 |g-\bar g|\le C\rho^\gamma,\qquad
        |\partial^j\bar g|\le C\rho^{1-j-e}\quad(1\le j\le3).
$$
Write $R$ for the linear second-derivative part of all-lower curvature formed in the **original** coordinates using $\bar g$, with the signs
$$
 R_{i a j b}=\tfrac12\big(
 \partial_i\partial_b\bar g_{aj}+\partial_a\partial_j\bar g_{ib}
    -\partial_i\partial_j\bar g_{ab}-\partial_a\partial_b\bar g_{ij}\big).
                                                                    \tag{8}
$$
Evaluate it on any indicated vectors by multilinear contraction. It has the algebraic curvature symmetries. The contraction at any interior point $z$ satisfies
$$
                  |g^{ij}(z)R_{i a j b}(z)|\le C\rho^{-2e}.         \tag{9}
$$
Indeed convolve the vacuum equation in the original coordinates. Products of first derivatives cost $C\rho^{-2e}$ by Hölder. In the difference of contractions, integrate one derivative by parts in terms of the form
$$
        \int (g^{-1}(z)-g^{-1}(y))\,\partial^2 g(y)
                                    \,\eta_\rho(z-y)\,dy .
$$
A derivative on the inverse gives the same product bound. A derivative on the heat kernel costs $C\rho^{-1}$ times a larger Gaussian, accompanied by $|z-y|^\gamma$, and the remaining first derivative costs $C\rho^{-e}$. This gives (9). To localize, insert the same fixed cutoff on the unsmoothed equation. All terms involving derivatives of the cutoff are exponentially small by the fixed margin and the bounds through one derivative. In particular this argument does not estimate a norm of the original second derivatives.

## 3. A moving angular disk

We first estimate (3) on $(U,U)$ where $U$ is a constant spacelike vector, with $g(U,U)$ and $-g(U,V)$ bounded below by fixed positive constants along $\Gamma$, and $|U|$ bounded. Such directions contain a uniform open set for a short enough segment. We may restrict to a smaller open set and a smaller fixed patch about the start.

For every $v$ choose two vectors $E_A(v)$, $A=1,2$, spacelike orthonormal for $g(\Gamma(v))$ in the common orthogonal plane of $V(v),U$. The plane is positive definite since the plane spanned by $V,U$ has determinant $-g(V,U)^2$. We can choose the vectors uniformly $C^{0,\gamma}$ by projecting a fixed starting basis and orthonormalizing. They are tangent to $\mathcal N$ at $\Gamma(v)$.

Let $\Phi$ denote a defining function for the graph, for instance the graph coordinate minus its graph value. Then $|\partial_U\Phi|$ has a uniform positive lower bound on a fixed patch by (1), transversality and the graph formula for its conormal. Let $\Phi_\rho$ be its smoothing with an even compactly supported mollifier at scale $\rho$ on the patch. Its value error is $O(\rho^{1+\gamma})$, its gradient error $O(\rho^\gamma)$, and $|\partial^2 D_\rho|\le C\rho^{-e}$. Make a smooth parametrization of a disk in $\{\Phi_\rho=0\}$ for every $v$,
$$
 F(v,x)=\Gamma_\rho(v)+x^A E_A^{\,s(x)}(v)+\varphi(v,x)U,\qquad
                    s(x)=\sqrt{\rho^2+|x|^2},                     \tag{10}
$$
where $\Gamma_\rho$ and $E_A^{\,s}$ are even one-dimensional smoothings at the indicated scales in $v$. Use extensions with the same uniform regularity through the endpoints (extend $V$ constantly and integrate, and extend the $E_A$ constantly). Determine $\varphi$ from $\Phi_\rho(F)=0$ using the implicit function theorem. Use the disk $|x|\le 2r_*$ with $r_*=\rho^{2e}$. We record the uniform bounds
$$
 \begin{gathered}
 |F(v,0)-\Gamma(v)|\le C\rho^{1+\gamma},\qquad
 |F_v(v,0)-V(v)|+\sum_A |F_A(v,0)-E_A(v)|\le C\rho^\gamma,\\
        |\partial F|\le C,\qquad |\partial^2 F|\le C\rho^{-e}.
                                                                    \tag{11}
 \end{gathered}
$$
Here $F_A=\partial_{x^A}F$. To see them, derivatives of order one or two in $v,s$ on $E_A^s$ cost $C s^{\gamma-1}$ or $C s^{\gamma-2}$, since differentiated kernels have integral zero. Derivatives on $s$ cost $C$ or $C/s$. Thus the second derivatives of $x^A E_A^{s(x)}$ are bounded by $C\rho^{-e}$, crucially also the two $v$ derivatives. The same bound holds for $\Gamma_\rho''$. Differentiation of the scalar graph equation then gives the last two estimates in (11). At the center use tangency of $V,E_A$ to the original graph and the stated errors of mollification. Uniform existence of the root follows from monotonicity along $U$ and the fixed patch margin. In particular the first derivatives on the disk differ from those at its center by $O(r_*\rho^{-e})=o(1)$.

Use the vector basis $D_v=F_v,\ D_A=F_A,\ D_u=U$ at each $(v,x)$. It and its inverse are uniformly bounded. We evaluate (8) and (9) at
$$
                         z=F(v,x)+Z
$$
in this basis, always by contraction. Denote by $m^{ij}$ the inverse of the matrix $g_z(D_i,D_j)$ in that basis. At $x=0,Z=0$ its angular block is the identity up to $O(\rho^\gamma)$ and its $uA$ components are $O(\rho^\gamma)$. More importantly,
$$
                  |m^{uu}|\le C(\rho^\gamma+|Z|^\gamma)
                     \quad\text{on the whole disk}.                \tag{12}
$$
The dual covector of $U$ in this basis is $d\Phi_\rho(F)/\partial_U\Phi_\rho(F)$. The point $F$ is within $C\rho^{1+\gamma}$ of the original null graph. Compare with its conormal there and then compare the inverse metrics at that point and $z$. This proves (12). Freezing just the tangent hyperplane at the center would lose this estimate.


## 4. Projecting the angular Ricci equations

For the calculation put $L_\rho=1+|\log\rho|$. We can use coefficients $a^{ij}$ equal to the inverse matrix for $\bar g(F)$ in the moving basis. By (11)–(12),
$$
 \begin{aligned}
 |a|&\le C,\qquad |\partial_{v,x}a|\le C\rho^{-e},\\
 |a-(m^{ij})|+|a^{uu}|&\le C(\rho^\gamma+|Z|^\gamma),\\
 |a^{AB}-\delta^{AB}|+|a^{uA}|&\le C(\rho^\gamma+|x|\rho^{-e}).
 \end{aligned}                                                       \tag{13}
$$
Here repeated angular indices in contractions are summed from 1 to 2. Thus (9) implies
$$
     \sum_{i,j} a^{ij} R_{i A j B}
           =O\big(\rho^{-2e}(1+|Z|/\rho)\big),                     \tag{14}
$$
where now the indices refer to the moving basis. We used $|Z|^\gamma\le \rho^\gamma(1+|Z|/\rho)$.

Choose a smooth nonnegative radial plane bump of unit integral supported in the unit disk. Write $\eta_r$ for its rescaling to radius $r$. Set $\epsilon=\rho^3$ and
$$
     f=\eta_\epsilon-\eta_{r_*},\qquad
     Q_{AB}=\delta_{AB} f-\partial_A\partial_B\Delta_x^{-1} f .
$$
Then $Q$ is symmetric and smooth, $\partial_A Q_{AB}=0$, and
$$
     \operatorname{tr}Q=f,\qquad
      \operatorname{supp}Q\subset\{|x|\le r_*\},\qquad
      \int (|Q|+|x|\,|\partial Q|)\,dx\le C L_\rho.                 \tag{15}
$$
Indeed the radial potential has radial derivative $(2\pi r)^{-1}\int_{|x|\le r} f$, zero outside the disk. Its derivatives of order $j=2,3$ are bounded by $C_j(\epsilon+r)^{-j}$ by scaling on the central disk and this formula elsewhere. The trace uses dimension two.

For any weight $w(v)$ with $|w|\le C$ and $|w'|\le C\rho^{-e}$, we claim
$$
       \left|\int_0^l w(v) R_{1212}(v,0)\,dv\right|
                  \le C\rho^{-6e}(1+|Z|/\rho).                     \tag{16}
$$
To prove it, pair (14) with $w Q_{AB}$ in $v,x$. We give details of the integrations by parts, since an uncontrolled derivative of the conormal here would change the estimate. For indices $i,j,k,t$ let $H_{i,jk}$ denote the coordinate derivative of $\bar g$ at $z$ contracted with $D_i$ in the derivative slot and $D_j,D_k$ in the other slots. Then $|H|\le C\rho^{-e}$. If $t=v,1,2$, every second derivative contraction with derivative directions $D_t,D_i$ and tensor directions $D_j,D_k$ equals
$$
                  \partial_t H_{i,jk}+O(\rho^{-2e}) .              \tag{17}
$$
This follows from the chain rule and (11). In using it, $Z$ is constant. For an expression with a $v$ derivative, integrate by parts in $v$. The endpoints cost $C\rho^{-e}L_\rho$ and the remaining terms cost $C\rho^{-2e}L_\rho$, by (13) and the weight derivative bound. A contraction with a derivative in $D_A$ or $D_B$, the free Ricci indices, can instead be integrated by parts in that variable whenever the other factors besides $Q_{AB}$ carry no copy of that free index. The derivative on $Q$ gives zero by (15). Derivatives on coefficients cost $C\rho^{-2e}L_\rho$ in the integral.

Here is the full decomposition.

* The $uu$ term costs $C L_\rho \rho^{-2e}(1+|Z|/\rho)$ by (13) and the pointwise bound on the second derivatives.
* For both contracted slots angular, the identity part of $a^{CD}$ gives $\sum_C R_{C A C B}=\delta_{AB} R_{1212}$. In the remaining part replace $a^{CD}-\delta^{CD}$ by its value at $x=0$ and the difference from that value. The central part costs $C L_\rho\rho^{-2e}$ by (13). The difference is $O(|x|\rho^{-e})$. Use any angular derivative in each term of (8) in (17) and integrate by parts once. This costs $C L_\rho\rho^{-2e}$ including a derivative on $Q$, by the weighted bound in (15). Exactly this argument handles $a^{uC} R_{u A C B}$ and its transposed term, since every second derivative there has an angular direction and $a^{uC}(v,0)=O(\rho^\gamma)$.
* For contracted slots $vv,vu,uv$, every term in (8) has a $v$ derivative or a derivative in the free slot $A$ or $B$. The latter has the free index only as a derivative direction, so the indicated divergence cancellation applies. For $vC,Cv$ every term has the same property. For instance in $R_{v A C B}$ the derivative pairs are $vB,AC,vC,AB$. This exhausts the contractions.

Consequently the integral of $w f R_{1212}$ has absolute value at most $C L_\rho\rho^{-2e}(1+|Z|/\rho)$. The contribution of $\eta_{r_*}$ is bounded by $C(\rho^{-e}/r_*+\rho^{-2e})$ by one angular integration by parts in (17). Replacing the $\eta_\epsilon$ average by the central value costs at most $C\epsilon(\rho^{-2-e}+\rho^{-1-2e})$ by (11) and the third derivative bound. This proves (16).

## 5. Returning to the Hessian in translation variables

At $x=0$ the metric in the moving basis differs by $O(\rho^\gamma+|Z|^\gamma)$ from the matrix of $g_{\Gamma(v)}$ in the basis $V,U,E_A$. For that reference metric, write $b=-g_{\Gamma(v)}(V,U)$. The algebraic identity for a tensor with curvature symmetries is
$$
        R_{uvuv}=-b^2 R_{1212}+O(|\operatorname{Ric}_{\rm ref} R|).
                                                                    \tag{18}
$$
Indeed choose an orthonormal pair, one timelike, spanning the plane of $V,U$. The determinant of the change in the two-dimensional area element has absolute value $b$. The time-space sectional component in this plane is minus the complementary spatial component modulo Ricci, by taking the four diagonal contractions. This is the second trace in AffineDelay.md (8). In (18) apply it to the array in the moving basis. By (9) and the comparison just noted, the error is at most $C\rho^{-2e}(1+|Z|/\rho)$. For the weight $b^2$ take its one-dimensional smoothing at scale $\rho$, whose derivative costs $C\rho^{-e}$ and whose value error costs $C\rho^\gamma$. The latter error times $R_{1212}$ is $O(\rho^{-2e})$. Thus (16) controls the integral of $R_{uvuv}(v,0)$.

In (8) for $R_{uvuv}$ every term other than the one with derivative pair $uu$ integrates to $O(\rho^{-2e})$ in $v$ by (17), at $x=0$. Hence
$$
 \left|\int_0^l (\partial_U^2\bar g)_{F(v,0)+Z}
                         (F_v(v,0),F_v(v,0))\,dv\right|
              \le C\rho^{-6e}(1+|Z|/\rho).                         \tag{19}
$$
Use (11) to return to $\Gamma,V$. The two errors are bounded by $C(\rho^{1+\gamma}\rho^{-2-e}+\rho^\gamma\rho^{-1-e})$. This proves (3) in direction $U$. To pass to the whole Hessian, take ten directions in the open spacelike transverse set whose symmetric squares are a basis. Indeed a quadratic form vanishing on that open set is zero. The constants can be taken uniform by choosing the directions in a normalized frame at the start, with $V$ a bounded positive multiple, bounded away from zero, of the standard future null vector. Such frames have uniformly bounded norms and inverses by the original bounds on the metric and $V$. On a short fixed segment (1) preserves the spacelike and transverse margins for these finitely many directions. Note that the **disk changes with $U$**. Taking all directions in a single fixed disk would not justify (18).

## 6. Integration in scale and the first variation

Continue to use $D$ for translation derivatives. The cutoff for heat smoothing is fixed in the original chart. As a function of translation, $I_l^\rho$ is the ordinary heat smoothing of (2) with those cutoff components extended by zero. Hence
$$
      \partial_\rho I_l^\rho=2\rho\Delta_Z I_l^\rho,\qquad
      |\partial_\rho D I_l^\rho(Z)|
                     \le C\rho^{-10e}(1+|Z|/\rho).                 \tag{20}
$$
For the second bound use the heat semigroup to write the third derivatives as the convolution of $D^2 I_l^{\rho/\sqrt2}$ with a first derivative of the heat kernel at time $\rho^2/2$. Its absolute integral is $O(1/\rho)$ and first absolute moment $O(1)$. Apply (3). Outside a slightly larger fixed translation ball the Gaussian tail absorbs the elementary polynomial bound from the bounded cutoff components.

For $t=|Z|>0$, integrate the first formula in (20) from zero to $t$ at $Z$ and at zero. The error in replacing either value of $I_l$ by $I_l^t$ is at most
$$
      C\int_0^t s^{1-10e}(1+t/s)\,ds\le C t^{2-10e}.
$$
At zero the second formula gives $|D I_l^t(0)-D I_l(0)|\le C t^{1-10e}$. These limits are the ordinary values by smoothness. Taylor's formula for $I_l^t$ using (3) on the segment to $Z$ proves (4).

For (5), if $|Z|\le\rho$ use the centered derivative estimate and (3) directly. Otherwise use the estimate already obtained at $\rho=t$ and integrate the second inequality of (20) from $\rho$ to $t$. The cost is bounded by $C t\rho^{-10e}$. The constants need not be uniform as $e$ tends to zero.

To handle $Y(v)$ set
$$
       J_l^\rho(Z)=I_l^\rho(Z)-I_l^\rho(0)-D I_l(0) Z .
$$
At each $l$ the derivative with respect to translation is bounded by (5), and $J_l^\rho(0)=0$. For $l$ variable, the derivative at fixed $Z$ is the corresponding integrand at the upper endpoint. Apply the ordinary chain rule to $J_v^\rho(Y(v))$, integrate and move the term $D J_v^\rho(Y(v))Y'(v)$ to the other side. By (5) the endpoint value and this last integral together cost at most $C\rho^{-10e}(\rho+S)S$. Replacing the two undifferentiated smoothed metric values by the originals costs at most $C l\rho^\gamma$. This gives (6) and proves Theorem 1.


## 7. Causal paths

We supply the argument for (7). The observer $T$ and its norm $G=g+2T^\flat\otimes T^\flat$ satisfy the comparisons of AffineDelay.md §1. The future unit timelike field $T$ has bounded $C^{0,\gamma}$ norm and the affine generator field $V$ on the graph has that same bound with $-g(T,V)$ bounded above and away from zero. Write $Q(P)$ for the crossing of the $T$ line through $P$ and $h_T$ for proper time from the crossing. Thus $H(P)=h_T[-g(T,V)](Q(P))$. For a nearby graph point $q$,
$$
          H(P)=-g_q(V(q),P-q)+O(|P-q|^{1+\gamma}).                 \tag{21}
$$
In fact the crossing distance and $|h_T|$ are $O(|P-q|)$ by uniform transversality. Integrating $T$ from the crossing and using the tangency estimate for a $C^{1,\gamma}$ graph proves (21).

At $q_0=Q(P_0)$ take the time axis $T(q_0)$ and a spatial orthonormal basis at $q_0$ with one vector $U$ such that $V(q_0)$ is a positive multiple of $T(q_0)-U$. Use these constant coordinate directions. Since $U$ is transverse to the graph, projection along it gives a graph point $\Gamma(0)$ such that $P_0=\Gamma(0)+aU$ with $a\asymp h$ positive by (21). Follow the affine generator from there. Parametrize the causal path by $v$ so its coordinate time equals the time of $\Gamma(v)$. This parametrization has uniformly bounded velocity and $G$ length comparable to the increment of $v$, by the timelike margin and (1). A short fixed time stays in the chart by first exit. Write
$$
          P(v)=\Gamma(v)+Y(v),\qquad
          J=\int_0^l |Y'|^2\,dv,\qquad
          S\le C(h+\sqrt{dJ}),\qquad 0\le l\le d=h^\kappa .
$$
Here $Y$ is purely spatial and $S$ has the meaning of (6). The time slices are uniformly spacelike. Integrate $g_P(P',P')\le0$ and use (6) with $\rho=h^3$. Replacing $g_P$ in the term linear in $Y'$ by $g_\Gamma$ costs at most $C S^\gamma\sqrt{dJ}$. The spatial quadratic term controls $cJ$ from below. Since $g_\Gamma(V,V)=0$, we get
$$
 \begin{split}
   -\int_0^l\big((\partial_Y g)_\Gamma(V,V)+2g_\Gamma(V,Y')\big)\,dv
   \ \ge\ cJ-C\left(d h^{3\gamma}
              +h^{-30e}(h^3+S)S+S^\gamma\sqrt{dJ}\right).
 \end{split}                                                        \tag{22}
$$
The left hand side is exactly $-2[g_\Gamma(V,Y)]_0^l$ by the affine equation in covariant momentum. By (21) it equals $2(H(P(l))-h)$ up to an error $C S^{1+\gamma}$.

To absorb the errors, $h^{-30e}(h^3+S)S\le C h^{-30e}(h^2+dJ)$ with $h^{-30e}d=o(1)$. Also $S^\gamma\sqrt{dJ}+S^{1+\gamma}\le C(h^{2-e}+(dJ)^{1-e/2})$. By Young's inequality the last term costs at most an arbitrarily small multiple of $J$ plus $C d^{(2-e)/e}$, smaller than $C h^2$ by the choice of $\kappa$. This proves (7).

**Checks and scope.** The spatial and conormal directions in the disk argument are auxiliary. The translation in the Hessian estimate is a constant vector in the original chart. Replacing $\Gamma$ or $V$ by an approximation before taking the final derivative at zero could lose the affine momentum identity. The projection in §4 uses a disk whose transverse tangents are orthogonal to $U$ only up to the center errors of (11), and does not require integrability of the two-dimensional orthogonal distribution. The coefficient in (12) and the first-variation cancellation in (22) serve different purposes. A bound on $\partial g$ in $L^p$ in the absence of vacuum would not give (14). The proof does not claim the endpoint $e=0$ or uniqueness of geodesics for a limiting rough metric.
