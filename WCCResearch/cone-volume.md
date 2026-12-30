# The volume gradient and the largest cuts of the past light cone

**Research proof for audit, 30 December 2026.** We work with genuine spacetime events, including ones far beyond a compact initial part of a vacuum development. In four dimensions there is a sharp numerical bound on the temporal gradient of past volume using **all** available cuts of a light cone. A second estimate uses spatial reception times. These do not require any curvature derivative, symmetry, spacetime completeness, or absence of cut points.

## 1. Volume speed

Let $(M,\mathbf g)$ be smooth globally hyperbolic, of dimension four, satisfying the null convergence condition. Let $\Sigma$ be a smooth spacelike Cauchy surface with future unit normal $T$. At $p\in I^+(\Sigma)$ put
$$
             V(p)=\operatorname{vol}_4(I^-(p)\cap I^+(\Sigma)).
$$
Use unit-sphere directions $\omega$ in the rest space of a future unit timelike $Z$ at $p$. Start a past null geodesic with velocity $-Z+\omega$. Follow it to first cut or to $\Sigma$, whichever comes first, writing $c(\omega)$ for the affine duration. Write $j(\lambda,\omega)$ for its point area Jacobian per unit solid angle. Define
$$
         \mathfrak A(p)=\int_{\mathbb S^2}
             \max_{0\le\lambda\le c(\omega)}j(\lambda,\omega)\,d\omega.
$$
This is independent of $Z$. Under renormalization the screen area at a given point on a ruling is unchanged when written as a density on the space of rays. Moving the cut along a ray changes the tangent lift by a multiple of its null tangent, which has no effect on that area. The maximum is measurable by continuous geodesic flow and the closed pre-cut condition, or by taking the supremum over rational interior parameters. At zero use $j=0$.

**Theorem 1.** The volume is $C^1$ on $I^+(\Sigma)$ and
$$
     dV_p(Z)\ \ge\ \sqrt{-\mathbf g(\nabla V,\nabla V)}(p)
                \ \ge\ \frac{\mathfrak A(p)^{3/2}}{6\sqrt\pi}.       \tag{1}
$$
Every smooth spacelike cut of the cone above $\Sigma$, meeting each ruling at most once, has area at most $\mathfrak A(p)$, with the standard multiplicity interpretation at cut. This includes the induced perimeter of the shadow $B_p=I^-(p)\cap\Sigma$. In particular, if $I_\Sigma$ is the isoperimetric constant for bounded domains on $\Sigma$,
$$
          \sqrt{-\mathbf g(\nabla V,\nabla V)}(p)
             \ge \frac{I_\Sigma^{3/2}}{6\sqrt\pi}|B_p|.             \tag{2}
$$
Here $|\cdot|$ is intrinsic slice volume. In Euclidean-slice Minkowski space $V=\pi t^4/3$, $\mathfrak A=4\pi t^2$, $|B_p|=4\pi t^3/3$. Both bounds are equalities for $Z=\partial_t$.

*Proof.* The first-variation result is [García-Heveling, Lemma 3.3](https://arxiv.org/abs/2512.11626v2), using [Chruściel–Grant–Minguzzi, §3](https://arxiv.org/abs/1301.2909v2). In the present normalization it reads
$$
             dV_p(Z)=\int_{\mathbb S^2}\int_0^{c(\omega)}
                                j(\lambda,\omega)\,d\lambda\,d\omega .   \tag{3}
$$
Indeed the Jacobi field differentiating the vertex pairs to one with the past tangent, initially and hence along its whole length. The cut locus is discarded for this volume formula. The causal slab from $\Sigma$ to $p$ is compact by global hyperbolicity and the Cauchy property. No extension beyond that slab is needed.

The null Raychaudhuri equation gives concavity of $j^{1/2}$ with initial value zero and derivative one. For $0<l\le c$, suppressing the direction,
$$
          \int_0^l j(\lambda)\,d\lambda\ge l\,j(l)/3
                                               \ge j(l)^{3/2}/3 .
$$
Use the maximum, then Hölder with sky area $4\pi$. The inequality holds for every $Z$, so minimize over future unit timelike directions. This proves (1). If on each ray there is a nonzero screen tide somewhere in every initial interval in vacuum, the second inequality in (1) is strict. Indeed equality in $j(l)^{1/2}\le l$ would force shear identically zero up to $l$, and hence the trace-free tidal matrix zero by the matrix equation.

For the shadow cut, every point of $\partial_\Sigma B_p$ lies on a generator by causal simplicity, push-up and the existence of timelike predecessors arbitrarily close on the slice to a null contact. The full geodesics from $p$ meet $\Sigma$ transversely on an open neighborhood in the sky of each connecting label. Apply the area formula for this endpoint map on the set of connecting labels. Its Jacobian is the screen area at contact. Nonunique contacts may be counted more than once, and critical images cost zero area. This proves the area bound and gives finite perimeter by the rectifiable covering, hence (2). The same area argument applies at any smooth spacelike cut by transversality. $\square$

### A deficit and a tail statement

At a maximizing $l=l(\omega)$ put $b=j(l)/l^2$ and $a=j(l)$. In particular $0<b\le1$. For the normalization $Z$ we have
$$
           3\,dV_p(Z)\ge\int a^{3/2} b^{-1/2}\,d\omega .
$$
The integral of $a^{3/2}(b^{-1/2}-1)$ is thus bounded by the excess $3\,dV_p(Z)-\mathfrak A^{3/2}/\sqrt{4\pi}$. On the regular segment the exact identity is
$$
    -\log b=\int_0^l\lambda(1-\lambda/l)
       \left( |B-\lambda^{-1}{\rm Id}|^2+
                    \operatorname{Ric}(\dot\gamma,\dot\gamma)\right)d\lambda ,
                                                                 \tag{4}
$$
where $B$ is the screen shape from $p$. Subtract $2/\lambda$ from the expansion equation, multiply by $\lambda^2$, and integrate twice to obtain (4). The same calculation with $3/\lambda$ works for a point timelike Jacobian.

For a future unit speed timelike path $y(s)$ above $\Sigma$, integrated (1) gives
$$
  \int_{s_1}^{s_2}\mathfrak A(y(s))^{3/2}\,ds
               \le 6\sqrt\pi\, (V(y(s_2))-V(y(s_1))).              \tag{5}
$$
We can replace $\Sigma$ by **any later spacelike Cauchy slice** $Y$ below the path, on both sides. Only the volume swept above $Y$ is then charged. For example if the path lies in a past $P$ above $Y$ and the volume of that past above $Y$ is $v$, any such interval on which past cuts above $Y$ have area at least $A$ has length at most $6\sqrt\pi\,v/A^{3/2}$.

## 2. Spatial reception times and an affine integral

Fix a smooth future unit speed timelike arc $y:[0,L]\to I^+(\Sigma)$. Use $S(x)\in[0,L]$ for reception time on $\Sigma$. Give it value zero on $J^-(y(0))$, $L$ outside $I^-(y(L))$, and otherwise the unique $s$ with $x\in\partial I^-(y(s))$. Write $D=\{0<S<L\}$ and $W=V(y(L))-V(y(0))$. For almost every $x\in D$ there is one regular connecting ray. Orient it from $x$ with initial energy one against $T$, write $\ell(x)$ for the affine length to reception, and write
$$
              \alpha(x)=\det A_x(\ell(x)),\qquad b(x)=\alpha(x)/\ell(x)^2
$$
for the **point** screen Jacobian and its flat-normalized value. Thus $0<b\le1$ on the regular set. Both start and end events are fixed in taking this determinant. Explicitly $A_x$ solves the screen Jacobi equation with $A_x(0)=0$, $A'_x(0)={\rm Id}$.

**Theorem 2.** With the initial metric for norms and integrals,
$$
  \int_D \ell\,d\mu\le3W,\qquad
  \int_D \frac{|DS|^3}{b\ell^2}\,d\mu\le4\pi L.                    \tag{6}
$$
Consequently every measurable $F\subset D$ satisfies
$$
 \int_F |DS|\,d\mu
        \le(4\pi L)^{1/3}
               \left(\int_F\ell\sqrt b\,d\mu\right)^{2/3}.           \tag{7}
$$
In particular $\int_D |DS|\le(4\pi L)^{1/3}(3W)^{2/3}$. The constants in (6) are sharp, with equality for a straight vertical segment above a flat slice in Minkowski space. For such a segment $S$ varies linearly in radial distance on the active shell.

*Proof.* Reception is continuous and locally Lipschitz on the slice. One way to see the latter is to vary the initial point a small amount, using a short first segment in a convex neighborhood and compensating at the receiver by an advance bounded by a constant times the change. In detail the null branch from the **receiver** has a final short segment in a convex chart. Varying its starting direction or moving the reception slightly forward gives smooth first-arrival supports using a fixed intermediate point and local spacelike screens, or one can use the following direct deformation. Cover the compact causal slab by a smooth temporal coordinate and spatial flow lines. Along a connector parametrized by temporal time, transport a spatial shift of the initial point to zero by a smooth taper on a fixed short initial interval. Increase its temporal coordinate by $\eta(e^{C t}-1)$ with $\eta$ equal to the spatial displacement, where time starts at the slice. Bounded metric derivatives and causal speeds on the compact slab and uniform timelikeness of the time lines make this deformed curve causal for $C$ sufficiently large, as the increase in speed dominates the position and taper errors. The displaced endpoint is reached from the old endpoint by a timelike time line of length in coordinates $O(\eta)$. Advancing on the timelike receiver by $O(\eta)$ suffices by the local cone condition. Use a short extension of the receiver at both ends, then clip. Constants here may depend on the individual arc.

Every active point has a connector. Its unit spatial direction is $-D^\Sigma S/|DS|$ at differentiability points, and
$$
                      E=-\mathbf g(K_{\rm end},\dot y),\qquad
                                  |DS|=1/E .                       \tag{8}
$$
Indeed vary the null path with an arbitrary spatial initial displacement $v$ and advance the receiver by $s'$ with $E s'+\mathbf g(K_{\rm start},v)>0$ in the sense of the resulting first-order increase in timelike length squared. More explicitly, the criterion from first variation is
$$
        \mathbf g(K_{\rm end},\dot y)s'
                       -\mathbf g(K_{\rm start},v)<0 .
$$
Choose a smooth variation field with prescribed endpoints for which the tangential pairing decreases linearly in affine parameter. This makes the varied path timelike for small positive variation, even at a cut. Let $s'$ decrease to the threshold and apply the same argument to $-v$. It follows that $DS(v)=-\mathbf g(K_{\rm start},v)/E$ and gives (8). Thus the connector is unique at differentiability points.

Use past directions at $y(s)$ in its own rest frame and take their intersections with $\Sigma$ on the pre-cut set. In these parameters write $\lambda_x$ for the past affine length and $j$ for area. By reciprocity of the Jacobi equation,
$$
                  \lambda_x=E\ell,\qquad j(\lambda_x)=E^2\alpha .
$$
Indeed the past ray starts with tangent $-K_{\rm end}/E$ and the reversed point matrix at equal normalization is the transpose of the forward one, by the Wronskian. The volume Jacobian of $(s,\omega)\mapsto x$ is $E j(\lambda_x)$. The angular directions span the screen, and the reception variation has pairing one with the past tangent, giving normal speed $E$ on the initial slice. Critical pairs have zero image volume by Sard. This proves the regularity assertion. Changing variables, $|DS|^3/\alpha$ times the Jacobian is one. We use at most the full sphere at each $s$, proving the second inequality of (6).

For the first inequality, in (3) retain only these connecting rays. Use $\int_0^{\lambda_x}j\ge\lambda_x j(\lambda_x)/3$ and change variables as above. The ratio $\lambda_x/E$ is exactly $\ell$. This proves the first inequality. Equivalently the swept volume has disjoint null coordinates given by reception time, ray and past affine parameter, up to measure zero. Over any measurable subset of starting points, the **last fraction** $h\in[0,1]$ of their affine intervals, measured from $x$ toward the receiver, sweeps volume at least
$$
                         \frac{h^3}{3}\int_F\ell\,d\mu .             \tag{9}
$$
Indeed use the same chord inequality just for $0<\lambda<h\lambda_x$. Distinct reception values have disjoint fronts since the receiver is timelike. Finally (7) is Hölder. $\square$

The [terminal application](escaping-clocks.md) uses (9) at finite spacetime height, with $h$ **fixed** before passing to a limit, and (7) on the initial slice. None of these inequalities assumes a smooth terminal cut.
