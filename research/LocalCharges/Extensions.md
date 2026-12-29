# Two extensions of the estimate

These extensions can be used separately or together. All support, stationary, pencil and boundary assumptions of the [theorem](README.md) are retained except as specified below.

## 1. Arbitrary reference mean curvature

The reference slices need not be maximal. Put $\kappa_0=\operatorname{tr}_{\gamma_0}k_0$. We specify a modified gauge to avoid assuming invertibility of a coupled system.

Let $\mathcal P$ take a stationary field $Z$, vanishing at the spatial boundary, to
$$
 \left(\kappa'(g_0)\mathcal L_Zg_0,\quad
                 \operatorname{div}_0(\mathcal L_Zg_0)_{\rm spatial}\right).
$$
The diagonal principal parts in the splitting $Z=fT+Z_{\rm sp}$ are the scalar operator of (4) up to sign and density, and $\operatorname{div}_0\mathcal L_{Z_{\rm sp}}\gamma_0$. The first component's dependence on $Z_{\rm sp}$ is just $Z_{\rm sp}\kappa_0$. The bottom left block can have order two. Thus the Dirichlet map from $H^2\cap H^1_0$ to $L^2$ is Fredholm of index zero. Indeed the triangular operator with just the two principal diagonal operators in their invertible divergence realizations and the full bottom left block is invertible by successive solution. The difference is compact. The kernel is smooth by the corresponding elliptic estimates.

Choose a basis $Z_i$ of the kernel orthonormal for the positive inner product of their strains $\mathcal L_{Z_i}g_0$ in any fixed positive $L^2$ metric on stationary spacetime tensors. It is nondegenerate by the boundary Korn argument. Choose smooth pairs $u_i$ spanning a complement of the range, possible by finite codimension and density. Then
$$
       C b=\sum_i u_i\,\langle \mathcal L_{Z_i}g_0,b\rangle_{L^2},
       \qquad
       Z\longmapsto\mathcal P Z+C(\mathcal L_Zg_0)                \tag{20}
$$
make the second map a Dirichlet isomorphism. Indeed projection to the complement fixes the kernel coordinates, after which one solves in the original range and adjusts the kernel component. Equivalently the perturbed operator has zero kernel and index zero. The same construction gives an inverse on $C^{0,\beta}$ divergence data plus $C^{0,\beta}$ terms, to $C^{1,\beta}$. To check this use the triangular inverse as in [Gauge §1](Gauge.md). The lower-order difference is compact after application of the triangular inverse by the usual $C^{2,\beta}$ estimate for $C^{0,\beta}$ right sides. A kernel solution is smooth by the same bootstrapping, hence excluded by (20).

In the target coordinates let $g_1=F^*g$ as in Gauge. Require
$$
      \big(\kappa(g_1)-\kappa_0,\ \mathcal D(\gamma_1)\big)
                      + C(g_1-g_0)=0,                            \tag{21}
$$
where $\mathcal D$ is the Euler expression of (5) in target coordinates, normalized by a constant and the reference volume so its linearization is $\operatorname{div}_0 q$. Specifically pair the first variation displayed in Gauge §1 with the target test field by the reference metric and volume, dividing the integral by four. Thus $\mathcal D(\gamma_0+q)-\operatorname{div}_0 q=O(|q|\,|Dq|)$.

Solve **simultaneously** for the forward map $(t+f,X)$, with zero displacement on the boundary. In the source the first equation is (4) with right side equal to the prescribed mean curvature in (21) composed with $X$ times the appropriate negative spacetime volume density. In the second equation use the weak variation (5) with arbitrary fields along $X$, writing the new forcing with the pulled-back reference volume. The spatial metric in the source is the metric induced on $\{t+f=\mathrm{const}\}$, algebraic in $g,df$. The finitely many integrals in $C$ can likewise be evaluated by changing variables to the source. They depend on the rough $g$ at the source point only, and smoothly on $X,dX,df$. All equations are divergence form with fluxes and zeroth-order terms of the same regularity as in Gauge. At the reference the equations vanish and the derivative is the isomorphism in (20) up to the inverse-map sign and fixed invertible density and frame changes. The implicit function theorem and triangular regularity therefore apply. The time equation has no derivatives of $X$ in its principal part. The spatial equation with $f$ fixed is a small perturbation of the elliptic Dirichlet equation from (5).

Use $\kappa-\kappa_0$ everywhere in the small-trace bounds of (9), (11) and (19), with the linearized gauge in (19) now given by (21). Both errors from the finite-rank terms are $O(L)$ even in fixed high norms in target coordinates. In the buffer estimate (7), the extra prescribed terms thus cost $O(L)$, and the pure spatial change of $\kappa_0$ costs only $O(|V|)$. In (11), replacing the trace metric also costs $O(L+\eta E)$ as before. In the subtraction leading to (16), integrate by parts only in $W\cdot d(\kappa-\kappa_0)$. The difference of the remaining coefficients multiplying $d\kappa_0$ costs $O(L)$ in $L^2$. All other computations of [Energy](Energy.md) allow general smooth $k_0$. In the normalized limit, a field in the diffeomorphism kernel now satisfies the homogeneous equation of (20) with zero Dirichlet values. It is zero. This proves (2) without maximality.

## 2. A compact spatial action instead of a product sweep

Replace $I\times M$ by an arbitrary smooth spatial manifold, keep the domain $D$ with connected boundary, and suppose the inclusion $\partial D\to\overline D$ is surjective on fundamental groups. In place of the $s$-coordinate and its timelike levels suppose the spatial projection of $Y$ generates a flow belonging to a smooth compact group of transformations of $\overline D$. No invariance of the new solution or its support under that group is required.

The reference is analytic in suitable coordinates locally near $\overline D$. This follows already from the timelike pencil condition. Freeze $\alpha$ at each point to get a Killing field timelike on a neighborhood and apply interior strict-stationarity analyticity there. For instance in stationary coordinates harmonic for the Lorentzian metric, the equation on the coefficients has positive spatial principal part since the stationary direction is timelike. Such coordinates are obtained by solving the scalar elliptic equations for invariant spatial coordinates and an invariant correction to time. The analytic structures are compatible by exponential maps.

It suffices to replace §1 of [Linear](Linear.md) for a stationary linearized vacuum tensor $b$ supported in the interior of $D$. Consider the open set of spatial points at which $b$ is locally a Lie derivative $\mathcal L_Z g_0$, allowing initially any distributional field on a spacetime neighborhood. This property is stationary. Any such field is locally $H^2$ by the prolonged system. For example the two first-order equations for the pair $(Z,A)$ give all first derivatives by a smooth matrix times the pair plus $L^2$ data. Starting with some local negative Sobolev order for the pair and using these derivatives improves the order one step at a time up to $H^1$, then $Z$ is $H^2$. Differences between solutions are analytic Killing fields.

Suppose the compact failure set is nonempty. Average a spatial Riemannian metric over the compact group. Take a shortest spatial segment from the boundary to the failure set in $\overline D$. It is interior except at its starting point. The projection of $Y$ is Killing for the averaged metric and tangent to the boundary, so its pairing with the minimizing velocity is zero all along. At contact take a short last segment. The small ball centered at its initial point and ending at contact is interior and has the local Lie derivative property throughout its open interior by minimality. Its lateral spacetime face at contact is timelike since it is tangent to $T$ and $Y$, hence to their timelike combination.

On a contractible piece of the inner side there is a **single** distributional field representing $b$. Indeed local representatives differ by Killing fields. On the locally analytic reference these form a local system by analytic Killing continuation (Nomizu, in the pseudo-Riemannian version). Thus the representatives are a torsor for a local system. Equivalently continue them by subtracting the unique continuations of their Killing differences on overlaps. On a simply connected patch there is no monodromy. The local Gaussian argument of Linear §1 across the timelike face now contradicts failure at contact. This proves local representability everywhere.

Continue the zero representative from the connected boundary collar. Every loop is homotopic into the collar, so the same continuation rule gives a global field which is zero on that collar. The time factor is contractible. Translation by time gives another representative with the same collar values and hence the same field. Thus it is stationary. This proves the required linear lemma. The rest of the proof is unchanged.

The topology assumption is useful here. For example on a product annulus between two invariant collars, a rotation by one constant on the first collar and a different constant on the second can be interpolated by a diffeomorphism. Even for an invariant reference this can give a compactly supported change for which no isometry to the reference is the identity on **both** collars. The composition would be a reference isometry equal to different rotations on open sets.
