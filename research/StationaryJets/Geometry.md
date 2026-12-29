# Norms, first integrals and the zero set of the derivative

Work on the spatial quotient of the stationary product. Fibers in these arguments are still the **full spacetime** cotangent fibers. Fix a compact spatial set $K$ containing the nonanalytic locus and a smooth auxiliary stationary positive metric for normalization. In applications we can assume $K$ interior to a slightly enlarged product. Tests only need hold over $K$. All smooth extensions below use cutoffs constant in stationary time.

## 1. From a convex norm to finitely many forms

Suppose $F$ is as in the [norm theorem](README.md). For a local smooth unit covector field $p_0(x)$ in an auxiliary trivialization, a supporting form for $F^2$ is
$$
             H(x,p)=(d_p F(x,p_0(x))\,p)^2 .
$$
It is dominated by $F^2$ by convexity and evenness, with equality at $p=p_0$ by homogeneity. At any nonzero covector of equality their full first derivatives on the bundle agree because the difference is nonnegative in a neighborhood. Use finitely many compactly supported smooth cutoffs within local trivializations, each between zero and one and with the sets where they equal one covering $K$. Multiply the supporting forms by these cutoffs and extend by zero. Use all constant unit covectors in each trivialization for $p_0$. This gives a compact parameter family with continuous joint first derivatives and pointwise maximum $F^2$ over $K$.

Take successively finer finite nets of the parameters and add a positive multiple tending to zero of the auxiliary quadratic form to every selected form. These are smooth positive metrics. Their maxima converge uniformly to $F^2$ on the normalized bundle over $K$. If active derivatives ever fail to agree in strict sign along a subsequence at normalized directions in (1), take a limit in the compact base, covector and parameter sets, retaining two active parameters witnessing a nonpositive and a nonnegative derivative. Each limiting form touches $F^2$ and hence both derivatives equal $G(F^2)$ there, contradicting $GF\ne0$. Therefore a finite family as required exists. The argument also applies to functions defined over an open neighborhood of $K$, using the global auxiliary form in the small positive addition.

## 2. A weak sign suffices under a condition on the equality directions

Use the geodesic field on future null directions (1), normalized to a fixed auxiliary unit cotangent sphere, and projected by stationary translations. Concretely this is the restriction of the smooth field $\mathcal X$ on the sphere obtained from the affine geodesic vector field at unit covectors by subtracting its radial component in the fibers to preserve the unit constraint. The flow has base velocity $p^\sharp$ there, up to projection. For any degree-zero function $f$, $\mathcal X f=G f$ at unit covectors. Even if the subset of interest in the sphere is singular, this ambient field is smooth. It preserves nullity and the zero of $p(T)$ by the geodesic equation and the Killing identity. Its full trajectories inside a spatially compact set correspond to maximal unparametrized geodesics staying there. In particular completeness of the affine parameter is unnecessary. To see the correspondence, lift the normalized equation to spacetime by integrating the missing time component and undo the radial subtraction by a positive rescaling solving the scalar linear equation for the momentum norm. On every bounded normalized time interval the rescaling stays finite and nonzero. Conversely a normalized curve confined to a compact projected set can be continued at every finite normalized endpoint, by this rescaling and the uniform bounds.

**Weak test.** Suppose $h$ is a smooth stationary positive form with $G h\ge0$ over $K$ on future null directions (1). Suppose its zero set there contains no complete normalized trajectory. Then the conclusion of the norm theorem holds. The same is true with the opposite sign.

Here is a proof. Let $Z$ be the compact set of normalized future equality directions. If empty, use the original metric. Otherwise there is a smooth function $f$ on a neighborhood of the ambient sphere over $K$ with $\mathcal X f>0$ on $Z$. Indeed if the linear space of restricted derivatives did not meet the open positive cone of $C(Z)$, separation and the representation theorem would give a probability $\mu$ on $Z$ annihilating all such derivatives. Extend the ambient field using a compact cutoff, identically one on a neighborhood of $Z$. If $\phi_t$ is its flow, differentiation of $\int u\circ\phi_t\,d\mu$ and the identity $\partial_t(u\circ\phi_t)=\mathcal X(u\circ\phi_t)$ on $Z$ give invariance. Every orbit of a support point stays in $Z$ in both directions, a contradiction. This argument uses only smooth test functions on the ambient space.

Make $f$ zero near the past equality set by a cutoff identically one near $Z$, then add the antipodal pullback to make the function even. Extend homogeneously of degree zero. For sufficiently small $\epsilon>0$ use
$$
                   F(p)=\sqrt{h(p,p)}\exp(\epsilon f(p)).
$$
It is strongly convex since its squared fiber Hessian is uniformly close on the unit sphere to that of $h$. The derivative of $\log F$ is positive near $Z$ on the tested future set and elsewhere by compactness for small $\epsilon$. Oddness of the derivative treats the past. This proves the weak test. In particular if $G h$ vanishes on all tested directions, the no-trajectory hypothesis is precisely the geometric hypothesis used in the nontrapping consequence.

## 3. Extending positivity from the cone

A stationary symmetric contravariant two-tensor $Q$ need only be positive on the nonzero directions (1) to supply a positive metric with the **same** values and geodesic derivatives there. At a fixed point first restrict the forms to the subspace $p(T)=0$. There is a scalar $\alpha$ making $Q+\alpha g^{-1}$ positive definite on this subspace.

For a direct proof use any Euclidean norm and write $q=g^{-1}$ there. If $q$ is semidefinite, take a sufficiently large multiple of the appropriate sign, using positivity on its kernel. Otherwise the least eigenvalue of $Q+\alpha q$ tends to minus infinity at both ends and attains a maximum. In the minimizing eigenspace at a maximizer there is a unit vector with $q=0$. Indeed if $q$ were positive definite there a small positive increase would improve the minimum, by compactness of the unit sphere and the positive gap away from that eigenspace. Negative definiteness gives the reverse improvement. A unit null vector in the eigenspace proves the maximum positive.

Now add a sufficiently large multiple of $T\otimes T$ to ensure positivity on the whole fiber, using the kernel of $p\mapsto p(T)$. These choices work on neighborhoods. A partition of unity gives smooth scalar choices near $K$, and the resulting positive metric extends to the rest of the product by convex combination with the auxiliary metric. Neither added term changes $G Q$ on (1), since $g^{-1}(p,p)$ and $p(T)$ are geodesic integrals. This proves the stated extension and permits using nonnegative derivatives on the cone before making the extension.

For instance, if $Q(p,p)=p(Y)^2$ with stationary $Y$, then on the cone
$$
          G Q=2p(Y)g(\nabla_{p^\sharp}Y,p^\sharp).
$$
The weak test applies when $Y$ is timelike and the last deformation has one weak sign with no full trajectory of equality. A timelike Killing field is not needed in the region of strict sign. More generally any symmetric tensor whose derivative has a multiple of $g^{-1}(p,p)$ or $p(T)$ as a factor gives a candidate first integral, subject to the positivity condition.
