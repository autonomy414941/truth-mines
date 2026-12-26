# Coordinates up to a one-sided boundary from the first derivative of a timelike field

**Paper theorem for audit.** A timelike observer in a four-dimensional vacuum solution gives uniform first-derivative charts up to the top of a flow box. Neither curvature nor a derivative of the metric in the given coordinates needs a bound. The top need not be spacelike. The result will be used to estimate causal paths at distances from this top tending to zero in the units of the box.

## 1. Statement and tools

Use the coordinates $(t,z)\in (0,2)\times B^3_2$ in a smooth four-dimensional vacuum spacetime. The field $T=-\partial_t$ is future unit timelike, so $t$ measures depth from the future end. Put $G=g+2T^\flat\otimes T^\flat$ with spacetime metric $g$ of signature $(-+++)$. Assume
$$
         c^{-1} I\le G\le c I,\qquad |\nabla T|_G\le a .             \tag{1}
$$
Use the Lorentz connection $\nabla$ unless indicated otherwise. We may work up to $t=0$ for data smooth up to it. In the absence of a trace, all conclusions hold on the open side.

**Theorem.** For fixed $p>8$ there are $a_*>0$, $r>0$ and $C<\infty$ depending only on $p,c$ such that if $a\le a_*$ the following hold on $(0,r)\times B^3_r$.

1. There is an orthonormal frame $E=(T,E_1,E_2,E_3)$ with $\|\nabla E\|_{L^p(G)}\le Ca$.
2. There are coordinates $x$ with the map and its inverse uniformly Lipschitz in the original coordinates, with
$$
  \|g\|_\infty+\|g^{-1}\|_\infty\le C,\qquad
      \|\partial g\|_p+\|\partial T\|_p\le Ca                         \tag{2}
$$
in the new coordinates. One can choose them with $dx$ uniformly within $Ca$ of the components of the coframe dual to $E$ in the original coordinates.

The coordinates are $C^1$ and locally $W^{2,p}$ in the original coordinates, and the frame is continuous and locally $W^{1,p}$. If the original data are smooth in a neighborhood of the closed box and $a>0$, all the conclusions can be obtained with smooth fields and coordinates, decreasing $r$ by a fixed factor. In that case the estimates are valid up to the top, with no loss depending on a distance to it. The assumption of small $a$ is arranged for any fixed bound by working on a smaller box and rescaling space and time. Use ordinary coordinate measure or $G$ volume interchangeably by (1).

We use two inputs.

* The interior harmonic chart argument of OpticalShear.md §2.1 applies in a ball after rescaling lengths by its radius, with any fixed $p>8$. It gives a controlled harmonic chart for $G$ on a definite fraction with $W^{1,p}$ coefficients and uniform bounds on the differential and inverse differential. Its curvature input is the identity in §2 there
$$
      \mathrm{Rm}(g)=\nabla\mathcal U+\mathcal Q,\qquad
      |\mathcal U|_G\le C a,\qquad |\mathcal Q|_G\le C a^2             \tag{3}
$$
with contractions, and the same version for $G$ with its own connection. Indeed the contraction of vacuum curvature with $T$ is a curl of $\nabla T$ and determines all remaining components in dimension four. The connection difference is algebraic in $\nabla T$, bounded by $Ca$. This input does not assume a curvature supremum.
* On a domain starlike with respect to a ball, write $K$ for the regularized Poincaré operators of [Costabel–McIntosh, arXiv:0808.2614, §3, in particular (3.12), Theorem 3.2, Corollary 3.4 and Remark 3.5](https://arxiv.org/abs/0808.2614). The degree is implicit. We use
$$
      dK+Kd=I\quad\text{in positive degrees},\qquad
      K:W^{j,p}\longrightarrow W^{j+1,p}\quad(j=-1,0,1) .           \tag{4}
$$
For $j=-1$ one may use restriction from the whole space and $W^{-1,p}$ in the Bessel potential convention. For the upper bound on the norm of a coordinate divergence of $L^p$ fields simply extend those fields by zero before taking the divergence. All applications are on balls, fixed cylinders, or bounded cylinders cut by a graph with a fixed Lipschitz bound and a fixed interior ball of starlikeness. The bounds needed from $L^p$ are uniform since the same smoothing bump on the interior ball and the same ambient bounded set can be used, extending the input by zero. The higher-order assertions in a domain with variable graph will only require finiteness for the individual smooth data. We also use the ordinary Sobolev product, Morrey and extension estimates.

The first step is to make the interior frame estimate **proportional** to $a$ even on arbitrarily small balls. We then join those frames by maps between nearby observer fibers. Solving a coordinate equation directly in the original flow gauge using its Christoffel symbols could involve arbitrarily large coefficients.

## 2. An interior frame with a scale-independent averaged bound

On each interior coordinate ball of radius $b\le1$ there is a frame as in part 1 on the concentric ball of radius $\sigma b$ for a fixed $\sigma>0$, with
$$
             \|\nabla E\|_{L^p}\le C a b^{4/p}.                     \tag{5}
$$
Here the volume is in the original units. To show this, divide lengths by $b$ and use the interior harmonic chart just described. In those units the observer derivative is at most $a b$. Both the Lorentz metric and its inverse are bounded and the connection matrix $A$ of the Lorentz connection in the harmonic chart has bounded $L^p$ norm by the metric comparison and connection difference. Pass to a fixed sufficiently small concentric harmonic ball, and rescale that ball to unit size once more. The connection $L^p$ norm becomes as small as desired by the factor radius to the power $1-4/p$. The upper bound on the observer derivative in these last units is still at most $a b$.

Take the matrix $P$ solving
$$
              P=I-K(A P),\qquad q=dP+A P .
$$
This is a contraction for $P-I$ in $W^{1,p}$ on the unit ball by (4) and embedding into continuous functions. In particular $P-I$ is small in that norm and in supremum norm. If $F=dA+A\wedge A$ is the curvature matrix, then
$$
              q=K d(A P)=K(FP-A\wedge q).                           \tag{6}
$$
By (3), $FP$ is a sum of coordinate derivatives of terms bounded by $C a b$ and terms of $L^p$ norm at most $C a b$, moving the derivative past $P$ and the coordinate identifications. Products of $L^p$ functions have $W^{-1,p}$ norm bounded by their $L^{p/2}$ estimate. Thus (4), (6) and smallness of $\|A\|_p$ give
$$
                  \|q\|_p\le C a b .
$$
Choose three fixed linear combinations of the columns with projections well conditioned in $T^\perp$ at the center. On a smaller fixed ball they stay well conditioned by Morrey and the uniform $W^{1,p}$ bounds on the metric, $T$ and $P$. Project and orthonormalize with $T$ first. The derivative cost is bounded by $C(|q|+|\nabla T|)$ by metric compatibility. Returning to the original units and the original chart gives (5). The frames can be taken positively oriented with a common choice on the flow box.

## 3. Joining the frames to the top

Let $D$ be the Levi-Civita connection of $G$, which differs from $\nabla$ by at most $Ca$. Use $D$ for the estimates of linear maps between fibers so that composition with $G$-isometries has operator norm one. In particular (5) holds with $D$. Bounds below are measured in the original comparison chart and in the fiber metric $G$.

Work on a small cylinder $U=(0,r_0)\times B^3_{r_0}$ to be fixed. Put $b_j=2^{-j}$ for $j=0,1,\ldots$ and define
$$
    F_j(t,z)=(t+b_j\chi(t/b_j),z)
$$
where $\chi$ is smooth nonincreasing, equal to one through 1, zero from 5 onwards, and $-1/2\le\chi'\le0$. All these maps and linear interpolations between consecutive ones are uniformly bi-Lipschitz onto their images. Their time derivative lies between $1/2$ and 1. The image depths for the interpolation from $F_j$ to $F_{j+1}$ are at least $b_j/2$. The maps agree with the identity for $t\ge5 b_j$. Take $r_0$ sufficiently small so $F_0(U)$ lies in one interior frame patch of (5) centered at $(1,0)$ with a fixed radius. Pull back the frame there along $F_0$.

We construct a $G$-isometry from the fiber at $F_j(q)$ to that at $F_{j+1}(q)$ taking $T$ to $T$ and with covariant derivative in $q$ bounded in $L^p(U)$ by
$$
                            C a b_j^{1/p}.                          \tag{7}
$$
This means the derivative with the two pullback connections. Subdivide the interpolation into a fixed large number of equal steps. On one such step write $F_-,F_+$ for its ends and $b=b_j$. Their distance is at most $\delta b$ for an arbitrarily small fixed $\delta$ by choosing the subdivision, and they coincide on $t\ge5 b$. Use a smooth partition of unity $\psi_i$ in $q$ on a lattice of balls of radius $\delta b$, with bounded overlap and gradient bound $C/(\delta b)$. One may use slightly enlarged supports and then restrict from the whole space. Use centers in the nonempty pieces of $U$ for choosing the following frame patches. By (5) and the depth margin, for each piece there is a single frame $E^i$ on a ball containing both endpoint images, with a margin much larger than $\delta b$. Here $\delta$ is taken sufficiently small compared to $\sigma$ and the comparison constants. The maps on the piece
$$
         S_i(q)= E^i(F_+(q))\, E^i(F_-(q))^{-1}                    \tag{8}
$$
are isometries, viewing a frame as a map from $\mathbb R^4$ to a tangent space. Their covariant derivatives have $L^p$ norm at most $C a b^{4/p}$ there by composition, (5) and the change of variables.

On overlaps, $|S_i-S_k|\le C a b$. Indeed compare $(E^i)^{-1}E^k$ at the two endpoints. This matrix has ordinary derivative bounded in $L^p$ by $C a b^{4/p}$ on a common ball of radius comparable to $b$ containing the endpoints with margin. The two connection terms cancel in differentiating the relative matrix. Morrey gives the stated bound. The weighted sum $\sum_i\psi_i S_i$ is therefore uniformly close to an isometry. Its covariant derivative has the same local $L^p$ bound as (8), since $\sum_i d\psi_i=0$. Apply polar decomposition between the two positive fibers, which preserves the image of $T$ and has bounded derivative here by compatibility with $G$. The resulting isometry is exactly the identity where $F_-=F_+$, and has zero covariant derivative on the open region $t>5 b$. At most $C b^{-3}$ partition elements meet the active strip of thickness $5 b$, so the resulting $p$-th power bound is $C a^p b$. Composing the fixed number of substeps proves (7).

Compose the isometries for increasing $j$ starting with the pulled back frame at $F_0$. On every compact subset of $U$ this is a finite composition ending at the actual point. All its derivatives in $L^p$ are bounded at first order by the initial frame bound plus the sum of (7), by the product rule and the isometry property. The sum converges. The limiting frame is $G$-orthonormal with first vector $T$, thus Lorentz orthonormal as well. This proves part 1, including the covariant bound for $\nabla$. On a region of smooth original data up to the closed top the frame belongs to ordinary $W^{1,p}$ there, possibly with a large bound from the original Christoffel symbols. Only its covariant bound is used uniformly.


## 4. Preliminary coordinates

Let $\theta$ be the coframe of this frame, $\theta^0(T)=1$. Uniformly
$$
     |\theta|+|\theta^{-1}|\le C,\qquad
                     \|d\theta\|_{L^p}\le C a                       \tag{9}
$$
since exterior differentiation alternates the covariant derivative. This says nothing about the size of the individual ordinary first derivatives of the coframe. Take
$$
               y=K\theta,\qquad dy=\theta-Kd\theta
$$
on $U$. The latter error is bounded by $Ca$ in $W^{1,p}$ in the original coordinates, hence in supremum norm. Thus $y$ is $C^1$ with uniformly bounded differential and inverse differential. It is locally $W^{2,p}$ by (9) with local ordinary $W^{1,p}$ regularity of $\theta$ for the individual smooth metric.

We need a single branch and a domain of controlled shape for a second application of (4). Write $y'=(y^1,y^2,y^3)$. For fixed $t$ the spatial map $z\mapsto y'$ has uniformly bounded derivative and inverse derivative. Indeed the projection to $T^\perp$ of a unit coordinate variation $(0,Z)$ has a uniform lower bound in $G$ norm by (1) since $\partial_t=-T$. Also
$$
             |\partial_t y'|\le Ca,\qquad
                     |\partial_t y^0+1|\le Ca.                     \tag{10}
$$
Lift straight radial segments in $y'$ from $y'(t,0)$ to obtain an inverse branch in a fixed disk with uniform interior margin in the original coordinates. The local inverse theorem and uniqueness of lifts give this branch for $C^1$ maps, using the inverse differential bound to continue and compactness of the smaller closed spatial disk at each fixed time. It contains the inverse of the original map on a smaller fixed disk about $z=0$, by projecting the spatial radial paths in the original coordinates. It also varies $C^1$ with $t$ by local inversion with parameters and continuation of the lifts on compact segments.

By (10), after reducing $a_*$ a common disk in $y'$ is available for all $0<t<r_0/2$. Translate its center to zero. On this branch $|\partial_t z|_{y'}\le Ca$, and therefore $\partial_t y^0|_{y'}=-1+O(a)$. The image is between two graphs in $y^0$ with a fixed Lipschitz bound, separated by a fixed positive amount. Their limits at the open ends exist by the derivative bounds. Reduce the common spatial radius to a fixed $r_1>0$ sufficiently small compared to this separation and divided by one plus the Lipschitz bound. The resulting domain $\mathcal O$ is starlike with respect to a fixed ball between the two graphs. In fact take a small ball around the central mid-height whose vertical margins exceed $2r_1$ times the Lipschitz bound throughout the disk. The segment from any point of this ball to a point of the domain stays between the graphs by the Lipschitz inequalities based at the latter point. The inverse on $\mathcal O$ is uniformly Lipschitz, by the uniform derivative bound and uniform quasiconvexity, the latter also following from the bi-Lipschitz graph interpolation between the two heights. The domain contains the image of $(0,r)\times B^3_r$ for some fixed $r>0$ by the smaller-disk assertion and (10), making $a_*$ smaller after $r_1$ is fixed.

## 5. Correcting the coframe in these coordinates

On $\mathcal O$ we have
$$
          \|\theta-dy\|_\infty\le Ca,\qquad
          \|d\theta\|_p\le Ca.
$$
Here and below $dy$ is the standard vector of coordinate one-forms in this chart. The second estimate uses the change-of-variables rule for exterior derivatives, which follows by approximation for these locally $W^{2,p}$ coordinate changes. We seek a small matrix $B$ such that $(I-B)\theta$ is closed. Solve for the coefficients of $B$ in the equation
$$
          B\,dy=K\left(d\theta-dB\wedge(\theta-dy)-B\,d\theta\right).
                                                                    \tag{11}
$$
This is a contraction on $W^{1,p}(\mathcal O)$ for $a_*$ sufficiently small. Indeed the last two terms have $L^p$ bound at most $C a\|B\|_{W^{1,p}}$. The Sobolev constants are uniform by the graph cylinder comparison. The solution satisfies $\|B\|_{W^{1,p}}\le C a$. The two-form inside the parentheses is closed since it equals $d(\theta-B(\theta-dy))$. These product rules hold locally for the individual $W^{1,p}$ coefficients. Thus (4) gives $d(B\,dy)$ equal to that two-form. This proves $d((I-B)\theta)=0$.

Take $dx=(I-B)\theta$ by (4). The functions $x$ are $C^1$, locally $W^{2,p}$, and $|dx-dy|\le Ca$ in $y$ coordinates. Uniform quasiconvexity proves a global bi-Lipschitz bound relative to $y$ after the last reduction of $a_*$. This gives the asserted coordinate map on the original smaller cylinder. In the new coordinates the coframe has coefficient matrix $(I-B)^{-1}$ and the field $T$ has components $(I-B)e_0$ for the constant first basis vector $e_0$. Since the metric has constant Lorentz matrix in the coframe, (2) follows by differentiating these formulas. There is no use of smallness of the full derivative of $\theta$ in the original chart.

For original smooth data up to the top all the asserted individual local Sobolev regularities hold through that face on the smaller cylinder by the same formulas, using the ordinary $W^{1,p}$ regularity noted at the end of §3. Approximate the coordinates there by smooth functions in $W^{2,p}$ and $C^1$, and the frame in $W^{1,p}$ and $C^0$, projecting and orthonormalizing with the original $T$. The bi-Lipschitz bound persists by the $C^1$ approximation on a convex subcylinder. For fixed original data the coordinate metric derivative bound is stable under this approximation, by writing the pullback of the new components in terms of the inverse Jacobian and differentiating once. Choose the approximation sufficiently close for errors to cost at most $a$ in the estimates. This proves the smooth version.

**Why two coordinate steps?** Simply subtracting $Kd\theta$ in the original coordinates gives a correction with a small *ordinary* derivative there. Conversion to a covariant derivative would require a bound on the original Christoffel symbols. Equation (11) instead estimates the change of the coefficient matrix in the coframe. Likewise the frames in (8) are compared only through relative matrices and covariant derivatives, so there is no upper bound on rotation in the original coordinates anywhere in the proof.
