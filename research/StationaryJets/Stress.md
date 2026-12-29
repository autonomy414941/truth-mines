# The curvature energy identity and active quadratic forms

Use $h=h_\theta$ and $\nu$ of [Moments](Moments.md). All tests are smooth and stationary with compact support in the spatial interior. Their dependence on $\theta$ can be smooth up to the parameter boundary. Constants can depend on the tests and on fixed tensor degrees. The orders are those of [Bounds](Bounds.md).

## 1. The geodesic derivative

Let $W=D_{k-1}$, and form a symmetric bilinear pairing $B_k$ on these tensors by using a fixed smooth contravariant tensor $L^{I J}$ on the first $l$ derivative slots, symmetric between the two copies, and $h$ on the others, including all four curvature slots. Here $l$ stays fixed. Thus $B_k$ need not be a positive metric, but has uniformly bounded operator norm relative to the chosen tensor metric. Define
$$
      S_{ab}=B_k(\nabla_a W,\nabla_b W)
        -\tfrac12 g_{ab}g^{cd} B_k(\nabla_c W,\nabla_d W).
$$
Integrate $\nabla^a(S_{ab}X^b)$ for a fixed stationary vector field $X$, cancelling the time faces. We divide by $k U_k^2$. The contribution of $\nabla X$ tends to zero by the extra $k$ in the denominator. The divergence identity is
$$
\begin{aligned}
 \nabla^a S_{ab}={}& B_k(\Box W,\nabla_b W)
           + B_k(\nabla^a W,[\nabla_a,\nabla_b]W)\\
   &+(\nabla^a B_k)(\nabla_a W,\nabla_b W)
                 -\tfrac12 g^{cd}(\nabla_b B_k)(\nabla_c W,\nabla_d W).
\end{aligned} \tag{1}
$$
This follows from metric compatibility for $g$ and the symmetry of $B_k$. In the first line the normalized integrated costs are bounded by $C/A$ and $C U_{k-1}/U_k$, respectively, using (7) of Bounds and that the commutator of two derivatives costs $O(k)$ times the tensor. Both vanish.

When the derivative on the pairing falls on the fixed test or a curvature-slot factor the normalized cost is $O(1/k)$. There remain $k-1-l$ choices of a differentiated $h$ in a derivative slot. The derivative in the first term is raised with $g^{-1}$. Move the selected slot to just after the free ones in both copies, with an error going to zero uniformly as proved in Moments. Hence the limit of (1) paired with $X$ gives
$$
     \int L(p^{\otimes 2l})
       \left(p(X)(\nabla_{p^\sharp}h)(p,p)
                    -\tfrac12 g^{-1}(p,p)(\nabla_X h)(p,p)\right)
                 d\nu=0. \tag{2}
$$
Indeed these are contractions of the order $2(l+2)$ moment. The second term vanishes on the real null directions. The first derivative of $h$ is $G h$, since the covector is parallel along the geodesic. Take $X$ timelike around the support, using the time orientation of the exterior, or take local timelike fields and a partition of unity. For $l=2$ choose $L(p^{\otimes4})=p(X)G h$ times a cutoff equal to one over the region of interest. This is a smooth polynomial test. The resulting nonnegative integral forces
$$
                             G h_\theta=0\qquad \nu\text{-almost everywhere}. \tag{3}
$$

## 2. The simplex

Fix $i$. At each $\theta\in\Delta$ set $V_i=e_i-\theta$, tangent to the affine span, where $e_i$ is its $i$-th vertex. For any nonnegative smooth $f$ on $\Delta$,
$$
                \int_\Delta V_i f\,d\theta\le (m-1)\int_\Delta f\,d\theta. \tag{4}
$$
Indeed the divergence in the affine span is $-(m-1)$ and $V_i$ is tangent or inward at every face. For $m=1$ the conclusion of this section holds identically.

Use as $f(\theta)$ the spatial integral of
$$
 \zeta U_k^{-2}\,
          \left|L_0^{I}(D_k)_{I\,\cdot}\right|_{h_\theta}^2
$$
where $\zeta\ge0$ and $L_0$ is any smooth contravariant tensor on a fixed number $l$ of derivative slots. The $h_\theta$ norm is on the remaining slots. This integral stays bounded **after integration over the simplex**. Divide (4) by $k$. Terms differentiating $\zeta$, $L_0$ and the curvature-slot factors disappear. Each of the other $k-l$ terms inserts $h_i-h_\theta$ in a single derivative slot, so by the same uniform rearrangement estimate as above the limit gives
$$
                 \int \zeta L_0(p^{\otimes l})^2
                       (h_i(p,p)-h_\theta(p,p))\,d\nu\le0. \tag{5}
$$
On the bundle of these unit spheres, every continuous even function can be uniformly approximated by even polynomials with smooth base and parameter coefficients. This follows locally by polynomial approximation on fixed spheres, followed by partitions of unity. Combining degrees is legitimate in (5), by homogenizing with powers of $h_\theta(p,p)=1$. Taking the square root of the positive part of the last difference as the approximated function, and $\zeta$ equal to one over the support, proves
$$
                    h_i(p,p)\le h_\theta(p,p)
                                 \qquad \nu\text{-almost everywhere}.
$$
The finitely many inequalities imply equality for each $i$ with $\theta_i>0$, since $h_\theta$ is the convex combination. Therefore $h_\theta$ is an average of active forms at the measured direction, and (3) is the same convex combination of their geodesic derivatives with value zero. The probability $\nu$ proves (2) of the [finite family theorem](README.md). This also treats ties without differentiating a nonsmooth maximum.
