# Scope and checks

## A trapped smooth vacuum example

The nontrapping assumption cannot simply be removed from this regularity theorem, even with analytic collars, temporal stationary splitting, Ricci flatness and a spacelike stationary field throughout the core. Use
$$
     g=-2\,du\,dv+A(u)^2 dx^2+B(u)^2dy^2+dz^2,\qquad
     T=\partial_v+\partial_z .
$$
Take $x,y,z$ periodic, $v\in\mathbb R$, and $u$ in a small compact interval about zero with room for a collar. Use time $t=v+u$ and spatial variables $u,x,y,z-v$ with the last coordinate taken modulo the $z$ period. Then $T=\partial_t$, $g(T,T)=1$ and $g^{-1}(dt,dt)=-2$. The affine null geodesics of $\partial_v$ have zero stationary momentum and project to circles. The only possibly nonzero Ricci component is
$$
                      R_{uu}=-A''/A-B''/B .
$$
Take $A=1+\epsilon f$ for a nonnegative smooth bump supported in the interior that for small $u>0$ is $\exp(-(\log u)^2)$ and is zero for $u\le0$. Smoothness and flatness at zero follow by differentiating. Solve $B''=-(A''/A) B$ with $B(0)=1$, $B'(0)=0$. It is positive on the prescribed interval and collars for sufficiently small $\epsilon>0$ by continuous dependence. At the ends $A$ is constant and $B$ affine, so the metric is analytic there.

There is no coordinate system near the zero cut in which the metric has any finite Gevrey order $s$. Indeed on an affine $\partial_u$ geodesic, $A^{-1}\partial_x$ is parallel and the corresponding null tidal component is $-A''/A$. In a Gevrey metric the geodesic and the parallel frame have that same regularity locally, by the Gevrey ODE and composition theorems, and hence so does this scalar. Equivalently these ODE bounds follow by the ordinary analytic majorant induction on derivatives, dividing order $j$ by $(j!)^{s-1}$ before applying the analytic bounds. For a composition partition $j_1+\cdots+j_k=j$, $j_i\ge1$, one uses $k!\prod j_i!\le j!$, and products use the binomial version. If $-A''/A$ were Gevrey, the scalar ODE for $A$ would give the same for $A$. But Taylor's remainder at the flat point would give
$$
                   |f(u)|\le C(Cu)^j(j!)^{s-1}
$$
for all $j$. For $s=1$ this forces vanishing. For $s>1$ choose $j$ of size $(2Cu)^{-1/(s-1)}$ rounded down, giving a bound exponentially small in $u^{-1/(s-1)}$, contrary to the chosen $f$. Thus the example really defeats coordinate-invariant Gevrey regularity. It is not an asymptotically flat black hole or a counterexample to rigidity.

For an example on the nontrapping side, the vacuum [Kasner band](../StationaryJets/Tests.md#two-sides-of-the-same-slab) has strictly growing radial momentum on the zero-energy cone and a nonzero conserved angular momentum there. Its radial momentum is bounded on any band for that fixed angular momentum by the null equation. Thus a full trajectory cannot stay there, despite the adverse sign at one face. In that example the additional first integral for the stronger analytic criterion is available.

## Relation to prior work

* The uses of Gaussian packets, analytic contour deformation and Gevrey Fourier decay are classical. Compare Guedes Bonthonneau–Jézéquel, [FBI Transform in Gevrey Classes and Anosov Flows](https://arxiv.org/abs/2001.03610v3), especially Chapters 1 and 2 for Gevrey and global FBI calculus. Here the inversion, changes of charts, products and maximum argument use local real centers and an explicit correction in the synthesis integral. There is no Anosov or spectral assumption.
* Compare Laurent–Loyola, [semilinear waves](https://arxiv.org/abs/2407.02866) and [survey](https://arxiv.org/abs/2602.11240) for global propagation of analyticity using observability and finite determining modes. The present conclusion has lower regularity. The propagated unknowns include the principal coefficients, and spatial geometry after reduction need not be globally hyperbolic. Contrast also [the earlier norm test and its comparisons](../StationaryJets/Tests.md#comparisons) for the four-dimensional black-hole results of [Radu](https://arxiv.org/abs/2609.23872v3) and [Alexakis](https://arxiv.org/abs/2612.32747).
* The interior analytic step in [Gauge](Gauge.md) uses C. B. Morrey Jr., *On the analyticity of the solutions of analytic non-linear elliptic systems of partial differential equations. I. Analyticity in the interior*, Amer. J. Math. 80 (1958), 198–218. The target uses the existence of compatible analytic structures and analytic embeddings, as in H. Grauert, *On Levi's problem and the imbedding of real-analytic manifolds*, Ann. of Math. (2) 68 (1958), 460–472, together with the classical real analytic structure theorem for smooth manifolds. Ellipticity is obtained by the temporal covector in (1), independent of the sign of $g(T,T)$.

## Verification scope

[Packet.lean](Packet.lean) checks the capped sign, high frequency cancellation inequality, real square completion, uniform Taylor lower bound, log-derivative algebra and a temporal calculation. [check.py](check.py) uses SymPy to check the exact synthesis derivative, center and frequency derivatives, determinants for one through six donors, the full principal gauge identity on spanning rank-one arrays, and the Ricci and tidal formulas above. The PDE estimates and coordinate construction rely on the proofs here.
