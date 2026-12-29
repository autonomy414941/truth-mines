# One-sided realization of Killing data

Work locally along a smooth hypersurface $\Sigma$ in a smooth Lorentzian manifold. Call one half box the receiving side. A field smooth up to $\Sigma$ is formally Killing along $\Sigma$ if every derivative of its metric Lie derivative vanishes there. We use formal fields modulo equality to all orders on a connected open patch of $\Sigma$. A field already Killing in either open half box has such boundary data. Indeed its full Killing jet solves a regular linear transport equation along the transverse coordinate lines. Start on a fixed interior slice and solve smoothly up to and through the interface. The whole extension agrees on the original half, so the Killing equation holds there to all orders up to the interface.

## 1. The finite system on the boundary

For a Killing field write $A=\nabla Y$. Its two transport equations are
$$
 \nabla_V Y=AV,\qquad \nabla_V A=R(V,Y),
$$
where $R(V,Y)=[\nabla_V,\nabla_Y]-\nabla_{[V,Y]}$. The differential consequences hold for formal fields by the same differentiated Killing identity. In particular any formal field is determined by its jet $(Y,A)$ at one point. Indeed transport along the connected patch gives the entire first jet there, and differentiation gives all the other jets. The space of formal fields thus has dimension at most $d(d+1)/2$. It is a Lie algebra since the Lie derivative of the metric by a bracket is a difference of compositions.

Fix a Killing field $Y$ on the receiving side, extended smoothly to the boundary. For a basis $Z_i$ of formal fields on the patch we have constant real relations
$$
 [Y,Z_i]=\sum b_{ij} Z_j
$$
to infinite order on the patch. It suffices throughout to take any finite subspace invariant under this bracket which contains the data to be realized.

**Transverse case.** If $Y$ is transverse, solve these equations on the receiving side by ordinary transport along $Y$, with the specified boundary values. Transversality determines all transverse derivatives and hence the solutions agree to all orders with the data. For $\pi_i=\mathcal L_{Z_i}g$ this gives $\mathcal L_Y\pi_i=\sum b_{ij}\pi_j$, since $Y$ is Killing there. Their initial values vanish. Thus the $Z_i$ are Killing. No field equation or assumption on the causal type of $\Sigma$ is needed for this case.

## 2. Tangential case at a non-null interface

Assume vacuum. Suppose $Y$ is tangent to $\Sigma$ on the patch, and use signed Gaussian normal distance $\rho$ positive on the receiving side. Then $g=\epsilon_0 d\rho^2+h_{ab}dy^a dy^b$, $\epsilon_0=\pm1$, and $Y$ is the extension of its boundary restriction with $[\partial_\rho,Y]=0$. Indeed its local isometries preserve the boundary and its inward unit normals. Set $L=\partial_\rho$. Extend $Z_i$ by $\pi_i(L,\cdot)=0$, or
$$
 \partial_\rho Z_i^\rho=0,\qquad
 \partial_\rho Z_i^a=-\epsilon_0 h^{ab}\partial_b Z_i^\rho .
$$
The extensions agree with the given jets to all orders, and the constant bracket equations persist because $Y$ preserves this gauge. Explicitly the two sides of each bracket equation solve the same gauge equations and have the same initial data.

The following estimates are local. In adapted coordinates for a nonzero $Y$, use an initial $Y$-invariant orthonormal frame along the interface, with one member $L$, and parallel transport it along $L$ for $g+s\pi_i$. At $s=0$ write $W_i$ for the variation of the frame components of curvature, $Q_i$ for the frame and connection coefficient variations together with their first coordinate derivatives. As in [Interface §3](../StationaryLimit/Interface.md) they obey
$$
 |\Box_g W|+|LQ|\le C(|W|+|\partial W|+|Q|),\qquad
 |YW|\le C|W| .
$$
Here the arrays include the full finite system. The second inequality follows by differentiating the linearized construction, with zero initial variations, in the invariant coordinates. These arrays are flat at the interface. They can be extended by zero across it. All inequalities hold on the resulting box with the original smooth metric, even if $Y$ is only an arbitrary smooth extension off the receiving side. Only the arrays on the receiving side need to satisfy nontrivial equations. The wave inequality uses vacuum and $\operatorname{Ric}'_g(\mathcal L_{Z_i}g)=0$. Vanishing of the frame variation implies $\pi_i=0$ by the frame metric identity.

Here is the precise continuation test used with these inequalities. At the point take $\phi=-\rho+K\rho^2/2-\varepsilon |x|^2$ for centered smooth coordinates $x$, $\varepsilon$ small and $K$ large. Put $V=\nabla\phi$. It suffices to have
$$
 \nabla^2\phi+m g+M Y^\flat\otimes Y^\flat>0,\qquad
 \nabla^2\phi(V,V)-m g(V,V)>0 \tag{1}
$$
as a positive definite bilinear form and a strict scalar inequality, for constants $m$ and $M\ge0$. In fact $Y\phi=0$ at the point, so the proof of [Interface §1](../StationaryLimit/Interface.md) applies with $Y$ in the role of $T$ there. The cutoff is supported where $K\rho<1$ on the receiving side. With $M=0$ the second differential inequality and $Y$ are unnecessary. For an arbitrary non-null initial normal the same calculation works since $L\phi\ne0$ at the point.

For spacelike $\Sigma$, (1) holds with $M=0$. First add $m g$ with $m$ large positive on the tangent space, then $K\,d\rho\otimes d\rho$ to handle the normal complement and the second inequality. For a timelike interface and a timelike $Y$ at the point, first do the same on $Y^\perp$ and then take $M$ large. In both cases increasing $K$ adds a nonnegative form and leaves $V$ fixed at the point.

## 3. Simple null contact

Suppose now $\Sigma$ is timelike and $Y$ is tangent, nonzero null at the point. Write $X_Y=g(Y,Y)$. If $\partial_\rho X_Y<0$ there, then the Hessian of $-\rho$ on $Y,Y$ is positive. In fact $Y\rho=0$ along the interface and $\nabla_Y Y=-\tfrac12\nabla X_Y$ give
$$
 \nabla^2(-\rho)(Y,Y)=-\tfrac12\partial_\rho X_Y .
$$
The small quadratic localization keeps this positive. On $Y^\perp$ the Lorentz metric is positive semidefinite with radical $\mathbb R Y$. Adding $m g$ for sufficiently large $m$ now gives a positive definite form there. Choose $M$ and $K$ as before. This proves (1), hence realization. The sign is directional. No condition on the other half is used.

If at a point both one-sided full germ spaces admit realization of the opposite data on patches about that point, their dimensions are equal and each basis extends across the interface. To see equality, restriction and realization inject each space into the other by uniqueness of the jet. Gluing across the common jets gives smooth fields. When the dimensions are constant in each open half, this yields constant germ dimension on a smaller box, by restricting any new germ on the interface to a half box.

## 4. Integrable orthogonal complements

Let the receiving side have locally constant germ dimension. In a small simply connected half box take a basis of all fields. If some field is transverse on a patch, §1 applies. Suppose instead every field is tangent to a timelike interface throughout a patch. Then each is tangent to the parallel hypersurfaces in the Gaussian coordinates and independent of $\rho$ in them.

Suppose at some interior point of this patch's normal tube there is a local family with timelike span and integrable orthogonal complement. Choose independent generators $K_i$ spanning the same distribution on a neighborhood. Extend each as a constant combination of the basis on the half box. Its independence along the corresponding normal geodesic holds all the way to zero by the coordinate description. Let $G_{ij}=g(K_i,K_j)$, and let $b_a$ have entries $g(K_i,\partial_a)$ for the tangential coordinate fields. In the region with timelike span, integrability says in particular that
$$
 [\partial_\rho,\partial_a-(G^{-1}b_a)^i K_i]
$$
is orthogonal to all the $K_i$. It also belongs to their span. Thus $\partial_\rho(G^{-1} b_a)=0$.

This equation persists along the normal segment as long as the span is timelike. Indeed the component of the timelike-span locus containing the initial neighborhood is analytic by vacuum stationarity. The $K_i$ are analytic there by the Killing equation and exponential coordinates. Integrability is the vanishing of the Frobenius tensor of an analytic distribution, so it persists on the component. No analyticity of the initial hypersurface is needed.

At any first singular $G$ on that segment, including $\rho=0$, the identities $b_a=G C_a$ with constant vectors $C_a$ along the segment still hold by continuity. A nonzero null-space vector of $G$ then gives a nonzero combination of the $K_i$ orthogonal to all the $\partial_a$ and to $\partial_\rho$. This contradicts nondegeneracy of $g$. The timelike span persists to the interface, where §2 applies on an open patch. The argument uses neither commutativity of the chosen generators nor a free action elsewhere.

## 5. Applying the tests to a smooth piece of the defect set

Use the notation and hypotheses of [the theorem](README.md). If on a box $F$ coincides with the middle smooth hypersurface, each open half has locally constant germ dimension. A spacelike subpatch is impossible by §2. On a timelike subpatch inside $J$, for each side the points where one-sided realization holds on a neighborhood form a relatively open dense set. Indeed if some field is transverse use §1. On an open patch without transversality, use condition 1 and §4 in any smaller normal tube. For the alternative tests use §§2–3 directly after excluding transversality. The two open dense sets intersect. This contradicts membership in $F$.

The set $F$ misses $P$. It remains to check a putative timelike patch in $\partial P$. By [Screen §§5–6](../StationaryLimit/Screen.md) there is a smaller open patch where $dX$ is spacelike and nonzero. Across it fields from the $X>0$ side extend into $P$ by §3 with $Y=T$. For the reverse, transversality on the positive side again suffices. If all its fields are tangent throughout an open patch, suppose no timelike value is obtained on this patch. Then all values are orthogonal to the nonzero null $T$. Choose a point of maximal evaluation rank and shrink so that $T,V_1,\ldots,V_m$ among these fields span the values on the patch. The same is true along the normals since the fields are independent of $\rho$ in normal coordinates. For small positive $\rho$ into $J$, the Gram matrix $G$ of the $V_i$ stays positive definite, $b_i=g(T,V_i)=O(\rho)$ and $X=\rho u$ with $u$ bounded below by a positive constant. The Schur complement $X-b^{\mathsf t}G^{-1}b$ is positive. This precludes a timelike value on an open interior patch, contrary to density. Thus §2 applies somewhere for the reverse direction as well. This excludes every smooth non-null piece.
