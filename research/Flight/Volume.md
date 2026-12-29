# Polynomial volume of the lifted sublevels

Use the stationary splitting, with spacetime density $dt\,d\nu$ for a smooth positive spatial density $d\nu$. On $E_0=\{t=0\}\subset E$ use its pullback $d\widetilde\nu$ by the spatial local diffeomorphism $\pi_0$. The lifted stationary flow identifies $E$ with $\mathbb R\times E_0$. Write $C$ for the compact spatial core and $n=\dim D-2$ for the screen dimension.

**Proposition.** There is a fixed constant $C_0$ such that
$$
 \int_{\pi_0^{-1}(C)} {\bf1}_{\{W\le R\}}\,d\widetilde\nu
                  \le C_0(1+R)^{n+1},\qquad R\ge0. \tag{1}
$$
This counts all lifts with their multiplicities. In dimension five the power is four.

## 1. A parametrization from the marks

For a lifted point in the left side, away from the marks themselves, use a minimizing future connection of [Arrival §1](Arrival.md#1-attainment-and-timelike-comparison). Its flight time is at most $R$ since $W$ also includes the nonnegative backward travel time. Its projection cannot leave the core before reaching its terminal mark. Indeed a smaller mark has no lifts. Any hit of a maximal mark already reaches its unique inverse and ends the minimization. This also applies if several different minimizing connections exist.

Reverse the null segment and translate stationarily so its launch from the marked cylinder is at time zero. Thus it is launched from a point $z$ on a compact mark cut $S_0$, with one of the two past null normals $\ell_z$ normalized by $g(T,\ell_z)=1$. Use both local choices if needed. Its affine length $a$ is at most $C_1 R$. In fact throughout the segment
$$
   1=|g(T,\ell)|\le C_2|\ell|_{\rm aux}\le C_3|dt(\ell)|
$$
by stationarity, spatial compactness and temporality applied to null vectors. Use a stationary auxiliary metric. This estimate goes in the direction needed here and does not give an upper bound on affine velocity.

On the open domain of existence of the normal geodesic at affine parameter $a>0$ form the smooth map to the spatial quotient
$$
 P(z,a)=\operatorname{pr}_\Sigma\exp_z(a\ell_z).
$$
For a fixed spatial point $x$, distinct lifts at time zero in the sublevel require distinct normal parameters $(S_0,z,\text{choice},a)$ mapping to $x$. Indeed the normal data determine the projected spacetime segment and the stationary translation returning the endpoint to time zero. The initial lift over the mark is unique and so is the continuation of a lift of a fixed path if it exists. This is precisely why the full maximal space at the marks is used.

## 2. The volume identity

The absolute Jacobian of $P$ for the source density $d\mathrm{area}_{S_0}\, da$ and target $d\nu$ equals
$$
                               |\det J(a)|, \tag{2}
$$
where $J$ is the screen Jacobi matrix of [Index §2](Index.md#2-reverse-normal-flow). To check this, insert $T$ into the spacetime volume density and evaluate on the angular Jacobi vectors and $\ell$. This computes the spatial density on their projections, since $dt(T)=1$. The angular Jacobi vectors lie in $\ell^\perp$. Their components along $\ell$ do not affect the answer. In a null frame of $\ell$, a dual null vector with pairing $-1$ and parallel orthonormal screen vectors, the absolute component of $T$ along the dual is $|g(T,\ell)|=1$. The remaining determinant is exactly that of the screen matrix. No lower bound on the angle between $T$ and another symmetry is involved.

For the relevant parameters (2) is bounded by $(1+C_4a)^n$ by the absence of interior focal points on the minimizing segment and the null convergence condition. Count all parameters with $0<a\le C_1R$ on the open domain of $P$ whose absolute Jacobian satisfies this bound, whether or not they minimize. This is a measurable set. The area formula for a smooth map of equal-dimensional manifolds, applied in countably many relatively compact charts with multiplicity, bounds the integral of the number of preimages by
$$
 \sum_{S_0} 2\,\mathrm{area}(S_0)\int_0^{C_1R} (1+C_4a)^n\,da .
$$
Equivalently discard the critical values of measure zero by Sard's theorem and use countably many inverse charts partitioned into disjoint measurable pieces. Counting the preimages of $\pi_0$ the same way gives (1), since the marked spatial cuts themselves have measure zero. No measurable choice of a minimizing branch was required.
