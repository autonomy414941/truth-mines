# Formal Killing fields from one side of a nondegenerate Killing horizon

**Local result.** Let $\Sigma$ be a null hypersurface and suppose a smooth vacuum metric on one side, smooth up to it, has a Killing field $Y$ on that side normal to $\Sigma$, nonvanishing there, with nonzero constant surface gravity $\kappa$. Every formally Killing field along an open patch of $\Sigma$ is realized on that side near each point of the patch. In particular the boundary data of any Killing field on the other side of a smooth metric are realized on this side. This direction matters. There is no hypothesis about a symmetry or a field equation on the other side for the formal result.

We use a local version of the boost coordinate change of [Rácz–Wald](https://arxiv.org/abs/gr-qc/9507055) and the corner estimate in [Corners §2](Corners.md). Compare the compact-horizon theorem of [Petersen](https://arxiv.org/abs/1903.09135) and the one-sided obstructions of [Ionescu–Klainerman](https://arxiv.org/abs/1108.3575). The Killing generator is given here. The assertion concerns the other fields, which need not commute with it.

Use Gaussian null coordinates on a small patch, $Y=\partial_u$, with $\Sigma$ given by $r=0$. Killing invariance and surface gravity give
$$
 g=2du\,dr+(-2\kappa r+r^2 f)\,du^2+2r b_i\,du\,dx^i+\gamma_{ij}dx^i dx^j ,
$$
all coefficients independent of $u$. Use the finite formal system of [Realization §1](Realization.md), with bracket matrix $B$. Extend the formal fields $Z_j$ by $\pi_j(\partial_r,\cdot)=0$ for $\pi_j=\mathcal L_{Z_j} g$. In components
$$
 \partial_r Z^u=0,\quad
 \gamma_{ij}\partial_r Z^j=-\partial_i Z^u,\quad
 \partial_r Z^r=-\partial_u Z^u-r b_i\partial_r Z^i .
$$
All jets match. The constant bracket relations persist by invariance of the equations. Thus
$$
 \partial_u Z=B Z,\qquad \pi(u,r,x)=e^{uB}\pi(0,r,x)
$$
in the column of field labels, taking $u=0$ in the given patch. The second factor is flat in $r$. Extend the coordinate formulas formally to all real $u$ by invariance of $g$ and the matrix exponential for $Z$, with $r,x$ in their small one-sided ranges. This is only an auxiliary product, so it requires no complete flow.

Set $V=e^{\kappa u}$ and $U=r/V$. Then
$$
 g=\frac{2}{\kappa}\,dU\,dV+
       \frac{U^2 f}{\kappa^2}\,dV^2+
       \frac{2U b_i}{\kappa}\,dV\,dx^i+\gamma_{ij}dx^i dx^j ,
$$
with arguments $UV,x$. This is smooth and nondegenerate at the corner $U=V=0$, after any smooth extension of $f,b,\gamma$ to the missing sign, and $\partial_U$ is affine null. Work first in the quadrant $V>0$, $\operatorname{sign}(r) U>0$. Each fixed derivative of the matrix exponential in $V$ has at most polynomial growth in $V^{-1}$ by the matrix exponential norm bound and $u=(\log V)/\kappa$. The coordinate changes for $\pi$ and their derivatives have only finite powers of $V$ in denominators. All derivatives of $\pi(0,r,x)$ vanish to arbitrary order in $r=UV$. It follows by the product rule that the tensor $\pi$ in these coordinates extends by zero smoothly outside the quadrant, flat on both sheets. This conclusion is needed only for $\pi$, not for the coordinate components of $Z$.

The variation $\operatorname{Ric}'_g(\pi)$ vanishes inside the quadrant by naturality and vacuum. Use the frame transport system of [Interface §3](../StationaryLimit/Interface.md) with $L=\partial_U$. The same derivation works for a null member of a frame with constant nonsingular Gram matrix. Start with a smooth null frame containing $L$ on $U=0$, fixed for $g+s\pi$, and transport along $L$. The field $L$ remains geodesic for these metrics since their covariant $U$ row is unchanged and constant. The transport identities use $[L,e_A]=-\Gamma_{AL}^D e_D$ without division by $g(L,L)$, and the scalar wave operator uses the inverse constant frame metric in the trace. The variations $W,Q$ vanish outside the quadrant by the support of $\pi$ and the choice of initial sheet. The inequalities hold inside by vacuum and the vanishing linearized Ricci tensor. They hold elsewhere by vanishing of the variations, so no field equation across the auxiliary sheets is needed.

At the corner apply [Corners §2](Corners.md) with $a=\operatorname{sign}(r) U$, $b=V$. The weight there also has $L\phi\ne0$ with this choice of transport field. Hence $W,Q$ vanish on a smaller neighborhood of the corner, implying $\pi=0$. Fix a sufficiently small positive $V$ there. Varying $U$ obtains a whole small interval of $r$ up to the given patch. Invertibility of $e^{uB}$ now yields $\pi(0,r,x)=0$ and then $\pi(u,r,x)=0$ in the original coordinates. This proves realization.

The change of variables used here requires $\kappa\ne0$. A nonzero order-two term in place of the first-order term in $g_{uu}$ does not give the same argument.
