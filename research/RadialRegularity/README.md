# One transverse derivative direction at a smooth degenerate horizon

**Theorem.** Use the smooth rotating stationary vacuum horizon with compact connected orientable three-dimensional section, nonexpansion, stationary cuts, zero mean surface gravity and non-gradient affine horizon form in [Degenerate collar](../DegenerateCollar/README.md). Do **not** impose the angular twist inequality. Take its affine Gaussian null coordinates, reslicing as in [Intrinsic jets](../IntrinsicJets/Cut.md) for constant first trace. Use the positive transverse side for notation. Write
$$
 g=2du\,dr+r^2 Fdu^2+2r h_i\,du\,dx^i+\gamma_{ij}dx^i dx^j,
 \qquad T=\partial_u+S,\qquad \rho=r/\Gamma.
$$
Here $K^\flat=d\Gamma+\Gamma h_*$, with $K$ the intrinsic Killing field and $*$ denoting the cut. Use the compact torus generated jointly by $S,K$ on the cut, extended by keeping $u,r$ fixed, and let $\Pi$ be averaging for its action by pullback. This isometry assertion is initially on the cut only. At $u=0$ set
$$
   \mathcal T=(I-\Pi)\mathcal R,\qquad
           \mathcal R_{ij}=R_{\rho i\rho j}.
$$
In this expression $\partial_\rho$ is the affinely parametrized transverse null velocity and the angular slots are the Jacobi fields from varying its initial point with $\rho$ fixed. Thus the unprojected tensor is the null tidal tensor pulled back by the transverse geodesics. Adding multiples of $\partial_\rho$ in the two angular slots has no effect.

For a nondecreasing $A:[1,\infty)\longrightarrow[1,\infty)$ assume
$$
    \int_2^\infty\frac{dt}{t A(t)^{2/3}}=\infty,\qquad
    \|\partial_\rho^j\mathcal T\|_{L^2(d\rho\,d\mu_*)}
         \le C^{j+1}j!\, A(j)^j\quad(j\ge1) .                       \tag{1}
$$
The norm uses the fixed positive cut metric and a fixed small collar $0<\rho<\rho_0$. Then on a smaller collar $\partial_u$ is Killing and the **whole** joint torus acts by isometries, commuting with $T$. The same conclusion holds if the derivative bound in (1) is given instead for $b=(I-\Pi)\gamma$. One can treat a negative side separately, using $|\rho|$ as positive coordinate and reversing the sign of the singular time term.

For instance (1) includes
$$
       A(j)=\log(e+j)^{3/2}\log\log(e^e+j)^{3/2}.
$$
It allows smooth arrays flat at zero but nonzero arbitrarily close. There is no bound on repeated angular derivatives, on high derivatives of the invariant part of the metric or tidal tensor, or on a rate of radial decay beyond what follows from (1). No restriction on angular velocities or on how well their ratio is approximated by rationals is used. The test is on actual collar data. It is not asserted to follow from smoothness or formal stationarity.

## Proof

* [Cylinder](Cylinder.md) uses the averaged metric and the full radial constraints to get an estimate for the width of the angular metric difference in log-radius. An energy pairing returns the loss in the angular commutator to a **single transverse derivative**. This step does not require an elliptic stationary symbol.
* [Tidal](Tidal.md) estimates this derivative by a localized Fourier inequality. Only the noninvariant tidal data have to be differentiated at high orders. The unknown invariant part enters with bounded coefficients in a second-order radial equation. Localization must account both for the residual size after weighting and for the actual scale of the transverse radius.
* [Growth](Growth.md) gives the contradiction, retaining the small radial factor and the delay in the scale comparison. Abrupt increases in $A$ are allowed.
* [Checks](Checks.md) gives examples, verification details and comparisons.

For a global corollary with the **same** logarithmic endpoint at the horizon and throughout the exterior see [Application](Application.md).

In the case of an actual extremal ring the leading angular inequality can fail. This result gives a different sufficient condition on smooth unknowns from the [one-sided sector test](../RingCollar/README.md), with no ring reference. Under the separate timelike continuation assumption (L) of [Flight](../Flight/README.md), a single rotating component satisfying this result supplies an effective global circle in that exterior setting. Use a small constant-$\rho$ cylinder, which is timelike by $g^{-1}(d\rho,d\rho)=\rho^2(c/\Gamma+O(\rho))$ with $c>0$. The proof here is a local paper result and does not establish (L) for unrestricted smooth metrics.
