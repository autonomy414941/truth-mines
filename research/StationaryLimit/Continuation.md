# From local symmetry in the ergoregion to a global circle

## Result and its limit

Consider a smooth, connected, $I^+$-regular, ordinary asymptotically flat stationary vacuum domain of outer communications $D$ in dimension $d\ge4$, with complete stationary field $T$. Use one end with the usual normalization $g(T,T)\to -1$, in stationary coordinates with $T=\partial_t$, $g\to\eta$ and the first two derivatives of $g$ tending to zero. Suppose the event horizon is smooth and rotating, so $\{X>0\}\ne\varnothing$ by continuity. Set
$$
 X=g(T,T),\qquad P=\{X<0\},\qquad J=\operatorname{int}\{X\ge0\},
 \qquad C=\partial P\cap\{|dX|_g^2=0\}.
$$
Call a point **locally stationary** if some local Killing field is timelike there. This is an open condition. The field can vary between neighborhoods and need not commute with $T$.

**Conditional theorem.** Assume both of the following.

1. On $J$ the dimension of the space of all Killing germs is locally constant.
2. Each point of $\partial P\setminus C$ is a limit of locally stationary points from $\{X>0\}$.

Then every Killing germ on $D$ extends uniquely to a global Killing field, and $D$ admits an effective isometric circle commuting with $T$.

In particular it suffices that each point of $J$ be locally stationary. More generally it suffices that the exceptions in $J$ be covered by countably many closed subsets of smooth hypersurface patches in $J$ and contain no open hypersurface patch. Both versions follow from §§1–2 below. There is no assumption on regularity or connectedness of the stationary limit, on the number of ergoregion components or on whether the horizon is degenerate. In hypothesis 1 the rank is the dimension of the space of **germs**, which can be computed by evaluation of their full Killing jets. The dimension of the space of field values can drop, for example on an axis.

These hypotheses have yet to be deduced for a general smooth exterior. Even a global circle need not by itself give a timelike span throughout $J$. The theorem isolates sufficient conditions for the global problem. They do not give a criterion for necessity.

We use the standard consequences of the global assumptions in [Chruściel–Costa, Corollary 2.4 and Theorem 4.5](https://arxiv.org/abs/0806.0016). The domain is simply connected and split by the free complete stationary flow, with a spatial section compact apart from the end and a compact horizon boundary. Take just the one given stationary symmetry in that splitting. [Screen.md](Screen.md) proves that $C$ is closed and covered by countably many closed subsets of smooth hypersurface patches and contains no open hypersurface patch.

## 1. Analyticity and the regular interface

A vacuum metric is locally real analytic wherever there is a local timelike Killing field. For the dimension-independent argument take adapted coordinates $(s,x)$ with that field $\partial_s$. The wave operator on $s$-independent functions is elliptic because the annihilator of a timelike vector is spacelike. Take local harmonic spatial coordinates for this operator (solve on a small ball with affine boundary values in rescaled coordinates), and replace $s$ by $s+f(x)$ with $\Box f=-\Box s$. The right side is independent of $s$. In these spacetime harmonic coordinates the vacuum equations on the stationary metric components form an analytic quasilinear elliptic system with common principal symbol $g^{ij}\xi_i\xi_j$ in the spatial variables. Interior analytic elliptic regularity applies. The analytic charts are compatible because a smooth local isometry between analytic metrics is analytic, by exponential coordinates. This is the strictly stationary regularity argument of Müller zum Hagen. On a simply connected analytic patch a germ of a Killing field extends over the patch by the pseudo-Riemannian Nomizu theorem, as stated in [Chruściel, Theorem 2.1](https://arxiv.org/abs/gr-qc/9610011). In particular the germ dimension is locally constant on $P$.

More generally, on any open set of locally constant germ dimension, a basis of the germs at a point is represented on one neighborhood by fields which give bases at all nearby points. Indeed the full jets stay independent by Killing transport and the dimensions agree. Thus the germs form a local system there, so any germ extends over a simply connected subdomain. No analyticity is needed for this inference.

Consider a small box at a regular point $p\in\partial P\setminus C$. The covector $dX$ is spacelike there since it annihilates the null vector $T$ and is non-null. On the simply connected half $X>0$ use hypothesis 1 to take a basis of all Killing fields $Y_1,\ldots,Y_l$, including $T$, giving the whole germ space at every point of this half. By [Interface.md](Interface.md) they extend over a smaller box as Killing fields. Their brackets are constant linear combinations of the same fields by uniqueness. At a point of the middle surface this is still the full germ space, by restriction to the positive side. In detail, restrict a new germ to a small connected half-neighborhood and compare there with the basis. Equality extends over its connected domain by uniqueness of Killing transport.

We claim that the locally stationary points are dense in this middle surface. Otherwise on an open patch $S$ the span of the field values contains the nonzero null vector $T$ and no timelike vector. It lies in $T^\perp$. Every field is tangent to $S$, since
$$
 Y_i X=2g([Y_i,T],T)=0 \quad\text{on }S.
$$
Their flows preserve the oriented normal geodesics of the patch as a family. Thus in signed Gaussian distance $\rho$, positive towards $X>0$, each $Y_i$ commutes with $\partial_\rho$. This follows by applying the flow to the initial point and unit normal of a geodesic. In particular the rank of the values is preserved on each such geodesic.

Take a point of maximal evaluation rank on $S$ and shrink to a smaller relatively compact patch with a fixed basis of the values consisting of $T$ and some $V_1,\ldots,V_m$ among the $Y_i$, independent on its closure. Use this selection along the normal geodesics. At $\rho=0$ the Gram matrix $G$ of the $V_i$ is positive definite and $b_i=g(T,V_i)=0$. Uniformly on a smaller patch, $X=\rho\,u$ with $u$ bounded below by a positive constant, $G$ stays positive definite with bounded inverse and $b=O(\rho)$. For small $\rho>0$ the Schur complement
$$
 X-b^{\mathsf t}G^{-1}b=\rho\,u+O(\rho^2)>0
$$
is positive, with just $X$ in the rank-one case. This makes the entire span positive definite in an open positive half-neighborhood of the patch, contradicting hypothesis 2.

It follows that at a dense relatively open subset of the regular interface a timelike field gives an analytic neighborhood and locally constant germ dimension.

## 2. Removing the exceptional set without a monodromy assumption

Here is a connection lemma. Let $M$ be a smooth second countable manifold, $E$ a real vector bundle with smooth connection and $F$ closed. Suppose $F$ is covered by countably many closed subsets of smooth hypersurface patches, and contains no open hypersurface patch. Suppose on $M\setminus F$ that the spaces of values of germs of parallel sections form a smooth parallel subbundle locally spanned by parallel sections. Its rank may initially be specified separately on each component. Then the same holds on all of $M$. This argument is local and also applies to an already specified locally parallel subbundle with flat induced connection. Compare [Kirschner, §5](https://arxiv.org/abs/1407.1727) for removability of sets for individual parallel sections.

To prove the lemma, consider the maximal open set where the specified bundle extends as a parallel subbundle with flat induced connection. Local extensions agree on overlaps by density of $M\setminus F$ and continuity in the Grassmannian, including equality of ranks. The residual closed set $F'$ is contained in $F$. If it is nonempty, Baire's theorem gives a nonempty relatively open part of $F'$ contained in one hypersurface patch. Shrink to a product box meeting $F'$ where $F'$ lies on the middle hyperplane. The two open half boxes have parallel subbundles. Extend each smoothly up to the middle by parallel transport on the transverse coordinate lines starting at a fixed height on that side. At points of the middle outside $F'$ the two limiting subspaces agree with the already extended bundle. Such points are dense in the middle. The two limiting ranks therefore agree and the limiting subspaces agree everywhere. Transporting this common smooth subbundle off the middle in both directions gives one smooth subbundle on the box. Parallelism and flatness hold by continuity. This contradicts maximality. In the case of the entire space of germs, any further parallel section near a formerly exceptional point lies in this bundle by density, and conversely each fiber value extends locally by flatness.

For the application take the Killing transport connection on $TD\oplus\mathfrak{so}(TD,g)$. With $R(U,V)=[\nabla_U,\nabla_V]-\nabla_{[U,V]}$ it acts by
$$
 \mathcal D_U(Y,A)=(\nabla_UY-AU,\ \nabla_U A-R(U,Y)).
$$
Parallel sections are exactly Killing fields paired with $A=\nabla Y$, by the Killing identity. Wherever germ dimension is locally constant, the local bases of §1 are parallel frames of the bundle of attainable jets. In particular the stated sufficient condition allowing exceptions in $J$ gives hypothesis 1 by application of the lemma in $J$, and hypothesis 2 by density.

Apply the lemma on $D$ with $F$ the closed subset of $\partial P$ where there is no local timelike Killing field. The countable cover is inherited from the entire zero set of $X$ by [Screen.md, §5](Screen.md). No open hypersurface piece can lie in $F$. Indeed such a piece cannot lie entirely in $C$, and any of its points outside $C$ would give an open piece of the regular interface in $F$, contrary to §1. The complement has locally constant germ dimension by hypothesis 1 and §1. Thus the lemma extends the bundle of attainable jets. This also handles monodromy of germs continued along loops in a component. Simple connectedness of $D$ trivializes the flat connection on the bundle, so each germ extends globally and uniquely.

There must be at least one regular interface point. Otherwise $C=\partial P$ and the lemma would extend the parallel subbundle of the trivial line which is the whole line over $P$ and zero over $J$, impossible on connected $D$ since both opens are nonempty. By hypothesis 2, at some $X>0$ point there is a timelike local Killing field. Its extension is independent of $T$.

## 3. Extracting a commuting field

Let $\mathfrak k$ be the finite dimensional algebra of global Killing fields, without requiring completeness. We have just proved $\dim\mathfrak k\ge2$. The endomorphism $\operatorname{ad}_T$ of $\mathfrak k$ is nilpotent. Indeed at each point in the asymptotic end the injection by Killing jets intertwines it with the following endomorphism on the full jet space, where $B=\nabla T$.
$$
 (Y,A)\longmapsto(AT-BY,\ [A,B]+R(T,Y)).
$$
This follows by differentiating the bracket and applying the Killing identity and first Bianchi identity. In frames tending to the stationary coordinate frame at infinity this matrix tends to $(Y,A)\mapsto(A\partial_t,0)$ since $B$ and the curvature tend to zero. Each eigenvalue of $\operatorname{ad}_T$ must be an eigenvalue of every such matrix, hence is zero. This proof needs no asymptotic expansion of an unknown Killing field.

Every global Killing field $Z$ with $[T,Z]=cT$ for a real constant $c$ is complete. Indeed fix a point $x$ on a complete timelike $T$-orbit in the asymptotic end. Write $F_t$ for the $T$-flow and $G_s$ for the local $Z$-flow. Since $(F_t)_*Z=Z-ctT$, the curves
$$
 s\longmapsto F_{e^{cs}t}(G_s x)
$$
have velocity $Z$ and start at $F_t x$. Thus $G_s$ has a common interval $(-2\delta,2\delta)$ everywhere on that orbit.

Any point of $D$ is on a piecewise timelike curve between two points of the orbit. This follows from the definition of the domain and the ability to traverse any compact spatial path in the timelike end sufficiently slowly. While $G_s$ exists along the entire curve for a common parameter in $[-\delta,\delta]$, its image lies in the causal diamond between the two compact endpoint flow segments. That diamond is compact by global hyperbolicity. The common time of existence along the curve therefore extends to the full interval, by uniform local ODE existence on the diamond. The same $\delta$ applies to every point, proving completeness. This adapts the argument in [Chruściel, §2](https://arxiv.org/abs/gr-qc/9610011), also used in [PC-3475, §7](https://github.com/bochencs/pc3475-degenerate-horizon-rotational-rigidity/blob/e28ff75d722f29d27e3a65f8922fe58a72f7214a/PROOF.md).

If the kernel of $\operatorname{ad}_T$ were only $\mathbb R T$, nilpotence and $\dim\mathfrak k\ge2$ would give a field $Z$ with $[T,Z]=T$. Then $ZX=-2X$ and $X(G_s x)=X(x)e^{-2s}$ for every $s$. But $X$ is bounded on $D$ by the end and compactness properties, a contradiction. Consequently there exists a global $Y$ independent of $T$ commuting with $T$. It is complete by the same argument with $c=0$.

## 4. Obtaining a circle without fixing an angular velocity

**Compactness modulo time.** Let $A$ be the closure in the isometry group of the connected abelian group generated by $T,Y$. The subgroup $\mathbb R_T$ is closed since its translation action is proper in the stationary splitting. Choose $-1<c<0$. The level $X=c$ is nonempty by connectedness and is compact modulo $T$. Indeed $X\to-1$ at infinity and $X\ge0$ on the compact horizon boundary, where $T$ is tangent to a null hypersurface. Pick a point $p$ on this level. Every element of $A$ preserves $T$ and hence $X$. Modulo time translation its value at $p$ lies in a fixed compact subset of $X=c$. Its differential sends $T(p)/\sqrt{-c}$ to the corresponding unit timelike vector. The images of any fixed orthonormal frame starting with this vector thus lie in a compact set of frames, since the spatial frame group is compact.

For clarity, the frame action used here is proper even for an incomplete Lorentzian metric. On a connected component of the orthonormal frame bundle use the Riemannian metric that is the sum of the Euclidean squares of the solder form and the Levi-Civita connection form in fixed bases. Lifts of the connected isometry group preserve both forms. By properness of the isometry action for a connected Riemannian manifold, convergence of the images of one frame gives a subsequence of lifts converging to an isometry, with inverses converging too. The limit preserves both forms and the vertical distribution. It descends to the base since all lifts send any two frames over the same point to frames over the same point, a closed condition. The component covers the connected base by path lifting, and local sections give smooth convergence on the base. The projected maps are inverse isometries and the solder form identifies the frame map with the derivative lift. This proves the needed compactness, using the standard Lie group structure of the isometry group. In particular $A/\mathbb R_T$ is compact.

**Period.** The connected abelian Lie group $A$ is a product of a vector group and a torus. Its vector group has dimension exactly one, because it contains the closed time line and the quotient by that line is compact. Independence of the generators makes the torus positive dimensional. A primitive circle of this torus acts effectively by isometries, commutes with $T$, and has common period $2\pi$ after normalization. It has trivial intersection with $\mathbb R_T$, which has no nontrivial compact subgroups. This is a global circle on the exterior. We have not asserted a classification of its fixed points or an expression for the horizon generator.
