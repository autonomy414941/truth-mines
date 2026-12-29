# Examples, limits and comparisons

## Stability on a fixed compact region

Let a smooth stationary reference on a neighborhood of a spatial compact set $K$ have a conserved quadratic form positive on the nonzero null covectors annihilating $T$, and no such geodesic remaining spatially in $K$ for its whole unparametrized lifetime. For instance the sum of squared momenta of finitely many stationary Killing fields suffices for the form when they and $T$ span a timelike direction pointwise. If the span is timelike, a null covector annihilating it has to vanish. The momentum of each field is constant by the Killing identity.

By [Geometry](Geometry.md) the reference has a smooth strongly convex norm with strictly increasing value on the future directions in the test. The reference itself need not be vacuum for this construction. The same norm works on $K$ for every sufficiently small stationary $C^1$ perturbation in a fixed stationary product with $T$ fixed. Indeed any sequence of counterexamples to the strict derivative inequality would have a convergent subsequence of normalized base and covector pairs on this compact set. The limiting covector would be a nonzero null covector annihilating $T$ for the reference, with nonpositive derivative. This is impossible by continuity of the geodesic derivative in the metric and its first derivatives. A norm given only on a neighborhood of $K$ can be used there as in Geometry §1.

Thus a smooth vacuum perturbation with analytic boundary collars and potential failure of analyticity confined to $K$ is locally analytic on the whole core. The perturbed metric need not have the reference Killing family or a conserved positive form. No statement about uniform widths of analytic collars for perturbations follows from closeness only on $K$.

## Two sides of the same slab

Use the elementary [vacuum Kasner product](../ResonantTransfer/README.md) on a stationary band with compact angular torus,
$$
  g=z^4(ds^2+dx^2+dy^2)-z^{-2}d\theta^2+(dt+2d\theta)^2,
       \qquad z=1+s>1/2,\qquad T=\partial_t .
$$
On $p(T)=0$ put $m=p_\theta$, $n=p_s^2+p_x^2+p_y^2$. The null condition is $n/z^4=z^2 m^2$, hence $m\ne0$ on the nonzero cone. The Hamiltonian is half the difference of these two expressions, giving
$$
         G p_s=2n/z^5+z m^2=3z m^2 .
$$
Take the timelike vector $\partial_\theta-2\partial_t$ future, so $m<0$ on future covectors in the test. On any compact band, $m^2-\epsilon m p_s$ is positive on that cone for all sufficiently small $\epsilon>0$, and has positive derivative there. Extend by [Geometry §3](Geometry.md#3-extending-positivity-from-the-cone). This computation exhibits directly the stability test for the band, even though for the direction of increasing $s$ the local timelike faces have the adverse sign. In particular an analytic collar on each boundary component is used for the regularity theorem. The calculation does not prove one-sided continuation across the adverse face from the smaller-$s$ side alone.

## Ring obstruction

For a compact spatially trapped zero-energy null geodesic with momentum bounded above and below in a fixed stationary norm for all affine times, the norm test **must fail** on the compact spatial closure of the trajectory. If the geodesic derivative were nonzero there on all tested directions, its sign along the continuous trajectory would be fixed and its absolute value bounded below by compactness and homogeneity. The norm itself is bounded. Integration gives a contradiction. The same argument works for a finite maximum under the active-derivative sign test, by absolute continuity on compact parameter intervals and local persistence of the strict sign of all active derivatives. The actual trapped [balanced ring rectangle](../TimelikeTubes/Rings.md) is such an obstruction. The nonzero conserved pair of angular momenta and timelike span on the compact closure give the two-sided momentum bound by compactness on the unit cone. Of course the actual metric there is analytic. A test over the whole trapping set is strictly more than necessary. One could try to exclude that set from $\mathcal F$ independently.

Two algebraic traps also matter. A real symmetric trace-free array, for instance $\operatorname{diag}(0,1,-1)$ with Lorentz form $\operatorname{diag}(-1,1,1)$, need not give a fourth moment after taking its square. The entries with indices $1122$ and $1212$ in zero-based indexing differ. This is why the exchange between the two factors in [Moments](Moments.md) needs proof. Also a tie of two forms with derivatives $1,-1$ need not have a nonzero mean derivative, even if neither individual derivative vanishes. The simplex argument keeps all active branches in (2).

## Comparisons

* [Laurent–Loyola](https://arxiv.org/abs/2407.02866), [their subsequent discussion](https://arxiv.org/abs/2602.11240) and the geometric control condition concern global propagation of analyticity for **semilinear** conservative problems. The argument here uses differentiated vacuum curvature with the full metric in the principal part. The measured limit comes from increasing orders of a single tensor on a fixed spacetime. There is no uniform observability assertion for the equations of a metric perturbation.
* Compare [Huneau–Luk](https://arxiv.org/abs/2403.03470) for null measures from high-frequency limits of vacuum metrics, [the review](https://arxiv.org/abs/2404.07659), and [the shifted correlation identities](../FlatDefect/README.md) for a different normalization. The measure here tests a geodesic derivative of the selected tensor norm. We do not infer the Vlasov equation for it.
* [Radu v3](https://arxiv.org/abs/2609.23872v3), Theorems 1.1–1.2, treats four-dimensional stationary vacuum black holes under nontrapping. Its extension argument uses the geometry in that dimension. Here the additional first integral for the nontrapping consequence and analytic collars in the regularity theorem are explicit. [Alexakis](https://arxiv.org/abs/2612.32747) uses projected convexity and extension of symmetries in four spacetime dimensions. The compact-region argument here does not construct a pseudoconvex exhaustion or a foliation by orbits of additional Killing fields.
* [The earlier curvature test](../Interfaces/Derivatives.md) uses pointwise information of prescribed derivative orders and a two-level maximum principle. This calculation instead derives a global obstruction on the stationary unit bundle. It requires no pointwise hypothesis on the high derivatives in the unknown region.

## Verification scope

[JetEnergy.lean](JetEnergy.lean) checks the convex-combination and strict-sign implications, null reduction in the stress pairing, a slot-count scaling and the slab sign. [check.py](check.py) tests (1) of Stress with arbitrary first and nonsymmetric second jets in normal frames and variable bundle pairings. It also checks the exact simplex flux on monomials, the factorial weight shifts, the normal momentum and the two algebraic traps above. Run with Python and SymPy. The estimates, weak limits and geometric conclusions rely on the paper proofs.
