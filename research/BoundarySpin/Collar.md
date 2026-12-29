# Two coordinate changes and control in a collar

We use [the gauge equations](Gauge.md). The notation $o(1)$ means a bound tending uniformly to zero with the given Hölder distance. All domains and collars below are fixed. Trim the original $D$ a little along an invariant collar disjoint from $K$ to a domain $D_*$, retaining all the hypotheses. This can be done by normal flow in an invariant spatial Riemannian metric. All diffeomorphisms will be stationary.

## 1. A preliminary coordinate change

First apply (8) to an annular neighborhood of $\partial D_*$ with compact closure inside $D\setminus K$. The solution is equivariant there. Cut its displacement off smoothly near both edges, leaving it unchanged near $\partial D_*$. Apply this diffeomorphism to $g$ by pullback and continue to denote the result by $g$. It is still $C^{0,\beta}$ close, vacuum and invariant on the collar. In a fixed smaller open neighborhood of $\partial D_*$ it is now $C^m$ close for every fixed $m$. We give the elliptic argument for the last claim.

Use $\Delta_S=D_iD_i$ at principal order. The reference linearized formulas for a tensor $b$ in the components of (5) are, modulo order one,
$$
\begin{aligned}
  2\operatorname{Ein}'_{00} b &=D_i d_i-\Delta_S z,\\
  2\operatorname{Ric}'_{0j} b &=D_0 d_j-\Delta_S v_j
                                  -D_j(D_i v_i)-2D_j s,\\
  2\operatorname{Ric}'_{00} b &=-2 D_0 s-\Delta_S u,\\
  2\operatorname{Ric}'_{ij} b &=(D_0^2-\Delta_S)q_{ij}
                -D_0(D_i v_j+D_j v_i)+D_i d_j+D_j d_i
                                     +D_iD_j(u-z).
                                                               \tag{9}
\end{aligned}
$$
These follow from the usual flat principal part
$2\operatorname{Ric}'_{ab}=-D^cD_c b_{ab}+D_aD^c b_{cb}+D_bD^c b_{ca}-D_aD_b\operatorname{tr} b$ with Lorentzian contraction. For the invariant difference $b=g-g_0$ the $D_0$ derivatives cost one fewer order, $s,d$ are smooth terms $-C b$, and $D_i v_i=\frac12 D_0 z-s$. Thus in order $z,v,u,q$ we have scalar elliptic principal operators on components, with second derivatives of $u,z$ allowed in the equation for $q$. The Lorentzian time derivative of invariant frame components always has this order reduction even in frames not preserved by the action, by the Lie derivative equation on the tensor.

Writing the nonlinear remainders with respect to these fixed linear operators gives smooth coefficients multiplying
$$
                b\,D^2 b,\quad (D b)^2,\quad b\,D b,\quad b^2 .
                                                               \tag{10}
$$
The linear terms of order at most one have fixed smooth coefficients. Apply the fixed interior $C^{2,\beta}$ estimates successively to (9) in the indicated order. For detail on absorption, on balls of radius $r$ use scaled norms, with derivatives weighted by $r$ per order and Hölder seminorms also by $r^\beta$. Multiply equation norms by $r^2$. The principal triangular system satisfies the same interior estimate as a scalar operator, using nested balls for the diagonal equations. Fixed linear first-order terms are controlled by interpolation with an arbitrary small coefficient of the higher norm. The product in $(D b)^2$ is bounded in scaled $C^{0,\beta}$ after weighting by
$$
                 C\|b\|_{0,\beta;r}\|b\|_{2,\beta;r}
$$
by first-derivative interpolation. One can also use the product seminorm bound and the difference-quotient interpolation of $D b$ between $b$ and $D^2b$ in Hölder norm. The same bound holds for all (10) with the weights. To absorb without losing the collar, take a slightly larger relatively compact open set and the supremum of scaled interior norms at radii a small fixed fraction of the distance to its boundary, capped in the finite coordinate atlas. Enlarging each such ball by a fixed factor in the interior estimate costs a fixed multiple of that supremum by a bounded covering with comparable radii. The supremum is finite for each smooth metric. The small coefficients can now be absorbed, proving convergence to zero in $C^{2,\beta}$ on smaller interiors. The finite-rank terms tend to zero in every norm. Differentiating this system and using ordinary interior estimates gives the higher bounds. This preliminary step uses vacuum **on the collar** and ellipticity there, not control of the input derivatives.

## 2. The full gauge and the displacement

Now apply (8) on $D_*$, letting $F$ be the inverse coordinate map there. Write
$$
         g_1=F^*g=g_0+a+r,\qquad a=P(g_1-g_0),\qquad Pr=0,
          \qquad L=\|r\|_2,\quad E=\|r\|_{H^1}.                  \tag{11}
$$
Use an invariant positive norm and density. Both $a,r$ are $o(1)$ in $C^{0,\beta}$. Near $\partial D_*$, including the boundary, the displacement $V$ of $F$ is $o(1)$ in $C^m$ for each fixed $m$, on successively smaller fixed collars. Indeed in this region the forward map of Gauge §2 has smooth input converging in every norm by §1 and zero boundary displacement. Its quasilinear elliptic equations, written in nondivergence form, have $C^{0,\beta}$ coefficients close to the fixed ones and lower data tending to zero in that norm. The finite-rank pairings are $o(1)$ there too. Boundary and interior estimates and iteration suffice, followed by inversion.

Use an equivariant exponential chart for $V$, including a time translation component. On a fixed invariant collar reaching the boundary let $w=(1-P)V$, with zero boundary values on $\partial D_*$. We claim
$$
                     \|w\|_{H^1}\le C L,\qquad
             \|w\|_{H^2}+\|r\|_{H^1}\le C L                     \tag{12}
$$
on a slightly smaller such collar. To see the first bound, the pullback by the displacement $PV$ is invariant since the input is invariant. Taylor subtraction between $V$ and $PV$ and application of $1-P$ gives
$$
           \|r-\mathcal L_w g_0\|_2\le o(1)\|w\|_{H^1}
$$
on the collar, by the smooth bounds of §1 and this section. Use the stationary Korn estimate from [local charges](../LocalCharges/Gauge.md#2-the-buffer). It follows from the spatial Korn estimate on the spatial covector components and the mixed strains for the remaining derivative, followed by compactness and exclusion of a Killing field vanishing on the outer boundary.

For the second bound apply $\mathcal D$ in the same subtraction, using $(\mathcal D+C)r=0$. The resulting error in $\mathcal D\mathcal L_w g_0$ is bounded in $L^2$ by
$$
              C L+C\|w\|_{H^1}+o(1)\|w\|_{H^2}.
$$
Indeed the finite-rank term is $O(L)$, and the remainder uses smooth coefficients of the displacements, their first derivatives and the smooth collar metric, linear in second derivatives of the displacements. To apply the fixed Dirichlet estimate for (6), multiply by an invariant cutoff vanishing near the inner edge, equal to one on a smaller collar. It commutes with $P$, and replacing cutoff times second derivatives by second derivatives of the cutoff product costs only $C\|w\|_{H^1}$. Absorb the small term for the cutoff product. The metric estimate follows by differentiating the same pullback subtraction. This proves (12).

## 3. Compact gauge

In a still smaller collar cut **all** of $V$ smoothly to zero toward $\partial D_*$ with an invariant cutoff, obtaining a map extended by the identity outside $D_*$. Combine it with the preliminary change to give $\Psi$ on the original domain. Denote
$$
       \Psi^*g_{\rm original}=b+h,\qquad b=P\Psi^*g_{\rm original},
                            \qquad Ph=0 .
$$
On $D_*$ the map equals $F$ in the preliminary coordinates away from the last collar, and $h$ vanishes near and outside $\partial D_*$. Applying (12) to the cutoff displacement by the same subtraction gives
$$
       \|h-r\|_{H^1(D_*)}\le C L,\quad
       \|h\|_2\le C L,\quad
       \|h\|_{C^0}+\|b-g_0\|_{C^0}=o(1).                         \tag{13}
$$
The difference $b-g_0$ is $o(1)$ in $C^m$ throughout the changed collar for every fixed $m$. In particular estimates on the complementary sector in the full gauge can be used on the compact one with a controlled $H^1$ error. The flux (2) of the original metric is the flux of $b$ at $\partial D_*$ by §1 and the momentum constraint on the symmetric region between the two boundaries.
