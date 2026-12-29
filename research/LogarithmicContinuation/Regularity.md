# A coordinate regularity criterion and a null counterexample

Write $\mathcal C_\beta$, $\beta\ge0$, for the local Roumieu class with derivative bounds on each compact subbox
$$
 \|D^j f\|\le C^{j+1}j!\log(e+j)^{\beta j},\qquad j\ge0. \tag{1}
$$
A metric of this class has such coefficients in some chart about each point. Coordinate changes between two such metric charts are automatically of this class, by the exponential map formula for an isometry. Charts need not be stationary charts.

## 1. Operations

We record the details for the use of (1) in changes of gauge. In the convention that the derivative sequence is $j!M_j$, take
$$
 M_j=\prod_{\ell=1}^j (\log(e+\ell)/\log(e+1))^\beta .
$$
Its quotients are increasing, $M_0=M_1=1$. This weight is equivalent to $\log(e+j)^{\beta j}$ up to factors exponential in $j$. Indeed $\log(e+\ell)\ge(\ell/j)\log(e+j)$ for $\ell\le j$ by concavity, and $j!/j^j\ge e^{-j}$. It is stable under a shift by one derivative, since $(j+1)M_{j+1}/M_j$ is bounded by a constant to the power $j+1$. By [Rainer–Schindl, Theorem 1 and Remark 4](https://arxiv.org/abs/1407.6673), this class is stable under composition, inversion of local diffeomorphisms and solution of ODEs, including dependence on parameters. In particular this applies to the geodesic and parallel transport ODEs.

Here is also a direct check of the parameter point. For positive $\alpha_i$ with sum $j$,
$$
 M_k\prod_{i=1}^k M_{\alpha_i}\le M_j .
$$
Move all increments in the $\alpha_i$ to a largest index by monotonicity of the quotients, then do the same to the pair $k,j-k+1$. Include parameters as constant components of the autonomous system, and time as a component if needed. To obtain the time-$t$ flow as a function of $t$ and initial data, use the time-one flow of $(t,X)'=(0,tF(X))$. Work along a compact segment in the domain of this flow, in local coordinates, subdividing if necessary. For its smooth solution map $Y(s,z)$ with initial value $z$, bound the norm of its $j$th derivative in $z$ divided by $j!M_j$ for $j\ge1$. In the integral form of the ODE the composed integrand is majorized at order $j$ by the coefficient of $q^j$ in
$$
 \sum_{k\ge1} C^{k+1} U^k ,
$$
where $U$ has those normalized norms as coefficients and zero constant coefficient. This follows by the ordinary ordered composition formula and the weight inequality. Initial data are bounded by $q$. The solution $U_*$ of the scalar analytic ODE with this right hand side and initial datum $q$ majorizes the coefficients at every order. Use induction on $j$ and scalar Gronwall for the term linear in the current coefficient. For sufficiently small $|q|$ this analytic solution stays in its disk of convergence up to time one, uniformly for the fixed compact data. Its coefficients grow at most exponentially. This gives (1), uniformly on smaller flow boxes.

Other operations used below are products, taking a fixed finite number of derivatives, inverting nonsingular matrices, taking square roots of positive functions, and dividing by a coordinate $r$ when a smooth function vanishes at $r=0$. The last follows by integrating $\partial_r f(\theta r,x)$ from $\theta=0$ to $1$. These arguments work up to a smooth flat-coordinate boundary with bounds to the boundary.

Every Killing field in a metric chart of this class satisfies (1) locally. Indeed its value and first covariant derivative obey the linear Killing transport system with coefficients built from the connection and curvature. Solve on straight coordinate segments from a fixed point. The same argument applies to the jet restricted to a submanifold of this class if the Killing transport equations hold on its tangent directions.

## 2. The timelike face

**Theorem.** In any smooth vacuum spacetime whose metric satisfies (1) locally for $\beta\le3/2$, every Killing field on the open side of a smooth timelike hypersurface extends as a Killing field through each contact point after shrinking. In particular this implies (L) of [Timelike deformations](../TimelikeTubes/Deformation.md). No stationary assumption is needed for the local statement.

Take the known side to be $f<0$. In a chart satisfying (1), at the point $x=0$ replace the face by the zero set of
$$
 F=df(0)x+C_1 |x|^2
$$
for large fixed $C_1$. This gives $F\ge f$ near zero. Its negative side is in the known region. The new face is timelike near zero and is analytic in the chart. Use signed normal Gaussian coordinates $\rho,y$ based on this face, with $\rho<0$ known. They and the metric in them satisfy (1) by §1. The incoming field on a fixed negative slice of a smaller box has data in the class by Killing transport. Extend by
$$
 \partial_\rho Z^\rho=0,\qquad \partial_\rho Z^a=-h^{ab}\partial_b Z^\rho,
 \qquad g=d\rho^2+h_{ab}dy^a dy^b.
$$
The variation $\pi=\mathcal L_Z g$ now satisfies (1) and $\pi(\partial_\rho,\cdot)=0$. It is zero throughout the negative half by uniqueness for these equations.

Apply the frame construction of [Interface §§2–3](../StationaryLimit/Interface.md) with $g+s\pi$. Choose an initial orthonormal frame of the class on the negative slice including the normal, e.g. by local signed Gram–Schmidt in a suitable basis. The parallel frame, its connection and curvature components are in the class including the parameter $s$ near zero. Thus $W$, the parameter derivative of the frame components of curvature, satisfies (1). The wave and transport inequalities there use only linearized vacuum and the normal gauge. They do not need stationarity for the part used here. Choose a linear change of tangential coordinates so one coordinate vector is timelike on the small box. Apply [the estimate](Estimate.md) with $f=\rho$ in that box. It gives zero curvature and frame variations near zero. Differentiating the frame metric then gives $\pi=0$. Agreement with the original field on the full original side after shrinking follows by connectedness and uniqueness of Killing transport. The bracket with any background Killing field with which it commuted is still zero by the same uniqueness.

This argument admits a directional version. It suffices that in any smooth normal construction as above the **curvature variation** have the one-coordinate derivative bound of the estimate, in any smooth chart with that coordinate vector timelike. No other derivatives of high order enter that hypothesis. The full class (1) is one way to ensure that property.

## 3. A genuine nonanalytic class and the role of the normal

For $\beta>1$ take independent uniform probability measures on $[0,d_j]$ with
$$
 d_j=\frac{1}{j\log(e+j)^\beta}\quad(j\ge1).
$$
The sum has compact support $[0,\sum d_j]$ by convergence, with positive mass arbitrarily close to zero. For example first make the tail small in support and then restrict the finite initial terms. Its density $a$ is smooth and satisfies (1). Differentiate the first $k$ convolution factors once each as measures and use the next factor in $L^\infty$, leaving a probability measure in the tail. This bounds the distributional $k$th derivative by
$$
 \frac{2^k}{d_1\cdots d_k d_{k+1}}\le C^{k+1} k!\log(e+k)^{\beta k}.
$$
The bounds one order higher give continuous representatives at each order. Thus $a$ is flat at zero, nonzero arbitrarily close on the positive side. Products, rescaling and convolution with indicators give cutoffs of the class with a plateau in any coordinate box.

For $1<\beta\le3/2$ consider the five-dimensional vacuum wave
$$
 g=2\,du\,dv+dx^2+dy^2+dz^2+a(u)(x^2-y^2)du^2 .
$$
Its only possible Ricci component is $-\tfrac12(\partial_x^2+\partial_y^2+\partial_z^2)(a(u)(x^2-y^2))$ in the $uu$ slot. The curvature components $R_{uiuj}$ are given up to curvature convention by half the corresponding transverse Hessian. Thus it is flat on $u<0$ and nonflat arbitrarily close to the origin on $u>0$. On the flat half the timelike translation $\partial_u-\partial_v$ cannot extend as a Killing field. If it did, its flow would be transverse at zero and local isometries would transport flatness to a whole neighborhood. The interface $u=0$ has **null** normal. Even the metric regularity in §2 allows this phenomenon. The additional commuting spacelike translation $\partial_z$ makes no difference. This is a local example with no asymptotically flat black-hole claim.

For comparison, [Hörmander, Theorem 1](https://doi.org/10.4310/MRL.2000.v7.n5.a7) constructs a complex scalar wave solution with potential and a flat front across a plane with **spacelike** normal. Both solution and potential satisfy the derivative bounds with sequence $L_j$ when $\sum 1/(j\sqrt{L_j})<\infty$. That condition gives logarithmic exponents above $2$. The estimate here instead assumes divergence of $\int ds/(sA(s)^{2/3})$ and bounds on the solution. It makes no coefficient-only assertion of this kind and does not decide the full gap between the two tests.
