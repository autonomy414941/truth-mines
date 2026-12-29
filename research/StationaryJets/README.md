# Analyticity from stationary high curvature derivatives

This is a global regularity criterion for smooth stationary vacuum metrics. It works on a compact spatial region with analytic collars. No coordinates for the reduced Einstein system or timelike Killing field in the interior are required. It gives a conditional route to rotational rigidity. Conservation of certain null geodesic energies, or an explicit condition on a norm, enters the sufficient conditions below. **This does not prove unconditional rigidity.**

## Geometric test

Let $g$ be a smooth stationary Lorentzian metric of dimension five with $\operatorname{Ric}=0$, on a stationary product about $\mathbb R\times B$ for a compact smooth spatial domain $B$, with $T=\partial_t$ Killing. Assume the metric is locally real analytic in suitable charts on a neighborhood of the spatial boundary, translated by stationarity. We integrate with the stationary spacetime volume density per unit of $t$. Write $\mathcal F\subset\operatorname{int}B$ for the closed set where there is **no** such locally analytic chart. For applications one may test on any closed set containing $\mathcal F$.

For a stationary function $f$ on nonzero spacetime covectors use the affinely parametrized geodesic derivative
$$
     G f(x,p)=\frac{d}{d\lambda} f(\gamma(\lambda),p(\lambda))\big|_0,
     \qquad \dot\gamma=p^\sharp,\quad \nabla_{\dot\gamma}p=0.
$$
Base time is suppressed because everything is stationary. Test only on
$$
             g^{-1}(p,p)=0,\qquad p(T)=0,\qquad p\ne0 . \tag{1}
$$
The characteristic directions at the stationary limit are included.

**Finite family theorem.** Let $h_1,\ldots,h_m$ be any finite family of smooth stationary positive definite quadratic forms on spacetime covectors. If $\mathcal F$ is nonempty there are a point of $\mathcal F$ and a covector satisfying (1) at which
$$
  0\in\operatorname{conv}\{G h_i(x,p)\ :\
                         h_i(x,p)=\max_j h_j(x,p)\}. \tag{2}
$$
Here $h_i(x,p)$ stands for $h_i(p,p)$. Thus if at every tested pair all the active derivatives have the same strict sign, the entire core is locally analytic. Even for one form, the derivative in the test is a cubic on the cone, with no requirement that the form come from the Hessian of a defining function.

**Norm theorem.** Let $F(x,\cdot)$ be a smooth stationary strongly convex norm on the cotangent fibers, symmetric under $p\mapsto-p$. Smoothness is required off zero. If $GF$ is nonzero on (1) over $\mathcal F$, then the metric is locally analytic everywhere in the core.

**Nontrapping consequence.** Suppose no maximal null geodesic satisfying (1) stays spatially in $\mathcal F$ in both directions, including when the affine parameter has a finite endpoint. Suppose also there is a smooth stationary positive definite quadratic form $h$ on spacetime covectors with $G h=0$ on (1) over $\mathcal F$. Then the metric is locally analytic on the core. It is enough to have a conserved quadratic form positive just on those directions, by the extension lemma in [Geometry](Geometry.md). This additional first integral is a hypothesis. It is not supplied by nontrapping alone.

In particular the last condition allows a field timelike on the tested set whose deformation tensor vanishes only on the tested null vectors, since its squared momentum can then be used. In fact a weak sign suffices as specified in Geometry. All tests can be made locally about the closed set, extending positive forms to the rest of $B$ with a cutoff.

## Rigidity consequence

Use the smooth five-dimensional stationary black-hole assumptions in [Flight](../Flight/README.md). Take a rotating nondegenerate component or one rotating component with a commuting generator on a collar. Assume the core can be bounded by stationary cuts in locally analytic neighborhoods of every inner end and in the asymptotically flat end, with the exterior of the core locally analytic as well. If any of the three tests above holds, all Killing germs extend globally and the exterior has an effective isometric circle commuting with stationarity.

Indeed analyticity of the core gives locally analytic charts throughout the open exterior. They are compatible by exponential coordinates. Simple connectedness and the pseudo-Riemannian Nomizu theorem give extension. The given commuting generator is independent of $T$ by rotation. Use the compact-diamond and compact-group argument in [Stationary limit, Continuation §§3–4](../StationaryLimit/Continuation.md#3-extracting-a-commuting-field) for a global circle. There is no use of the extra local continuation hypothesis (L) of Flight in this implication.

The analytic-end assumptions hold, in particular, when every horizon component has nonzero mean surface gravity in that setting. See [Flight, Horizons](../Flight/Horizons.md) for the smooth generator input. The generator is timelike on the adjacent exterior and strict stationarity gives local analyticity there. They also hold at any of the [strict joint torus](../Conic/README.md), [periodic critical](../Critical/README.md) and [dense critical](../Dense/README.md) collars, since $U-\epsilon K$ with fixed coefficient at $\rho=\epsilon$ is timelike at that level. At infinity use $T$. This argument needs no analyticity **through** the event horizon.

## Proof and what is checked

1. [Bounds](Bounds.md) passes from failure of analyticity to a sequence of derivative orders at which **both** the vacuum source and the errors in rearranging any fixed number of slots are small in precisely the norms required below.
2. [Moments](Moments.md) constructs positive real directional measures from these tensors. Integration by parts exchanges slots between the two copies in a square. This is essential to get real null covectors.
3. [Stress](Stress.md) proves the geodesic-derivative constraint by the divergence identity for differentiated curvature. An integration over a simplex of tensor norms singles out the largest forms at the measured directions, even for crossing branches.
4. [Geometry](Geometry.md) proves the norm and nontrapping consequences. [Tests](Tests.md) gives examples, obstructions and prior comparisons. These include the distinction between compact trapping and a criterion using only the absence of complete orbits of the normalized flow inside a chosen bad set.

[The Lean algebra](JetEnergy.lean) and [exact tests](check.py) verify portions of the calculation. The geometric, analytic and measure-theoretic arguments are paper proofs.
