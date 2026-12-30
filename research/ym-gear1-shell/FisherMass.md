# The square-root test SiteFlow.mdI. A massive dual of the edge quotient excludes stationary fields through chord .03

This is a full-lattice consequence of the actual site amplitude from SiteFlow.md. We avoid estimating ratios of the actual curvature. We construct a strictly positive auxiliary function, prove a finite-stencil bound for it, and transfer the form estimate directly to the triangular-discrimination energy. The argument uses no chirality assumption, topological classification, smallness of derivatives, or separate inequality for the shifted triangle.

## 1. Exclusion

On the unit \(\mathbb Z^4\) lattice there is no nonflat stationary SU(2) Wilson field satisfying both
\[
              \sum_p(1-\Re P_p)\le 12\pi^2/11,\qquad
                         \sup_p |1-P_p|\le .03 .                               \tag{1}
\]
Here \(\Re\) is the real part in the unit-quaternion model, i.e. the normalized fundamental trace. Each unoriented geometric face occurs once. This is an independent small-cap result. It does not rely on the larger chiral threshold. In particular it does not exclude fields beyond the cap or treat an infinite-volume probability measure.

For the proof let \(U\ge0,\ H=U^2\) be any lattice data and put
\[
  N^2=24\pi^2/11,\quad m=.03,\quad M=\sqrt6\,m,\quad
  J=\sum U^3,\quad {\cal I}=\sum_{\{x,y\}}\frac{(H_x-H_y)^2}{2(H_x+H_y)}.
\]
Sum over unordered nearest-neighbor pairs, setting \(0/0=0\). We prove
\[
  0<\sum U^2\le N^2,\quad U\le M
            \quad\Longrightarrow\quad \frac{J}{\mathcal I}
               \le \frac{1439416}{3546875}<.40583 .                            \tag{2}
\]
The denominator is positive by connectedness and summability and finite since each summand is at most \((H_x+H_y)/2\).

Take \(H_x\) equal to the average of the sum of the six squared inward chords at x over sixteen sign choices. Then \(\sum H_x=\sum_p|1-P_p|^2\), by the four corners per face and probability \(1/4\) at a specified corner. For a nonflat stationary field in (1), SiteFlow.md (1)–(2) would instead require
\[
 \frac{J}{\mathcal I}\ \ge\
 \frac{\sqrt6}{8(1+m/2)
  (\sqrt{(2/3)(1+.09843924+m/2+m^2/8)}+m^2/(2-m^2))^2}>.40592 .               \tag{3}
\]
Thus (2) suffices. The local projection estimate of SiteFlow.md and the global massive comparison here play different roles.

## 2. A positive solution for a signed potential

Let \(L\) be the positive nearest-neighbor Laplacian, \(L\phi(x)=\sum_{y\sim x}(\phi_x-\phi_y)\), and set
\[
     a=.37175,\qquad z=.42,\qquad V=(1+z)U,\qquad
                  t=\frac{zJ}{a N^2}>0.
\]
There exists a strictly positive solution, with no growth condition at infinity, of
\[
                   (L+t)\phi=(V/a)\phi .                                      \tag{4}
\]
Here are details, including the cost of passing from a continuum bound to the lattice.

Write B for extension by constants on centered unit cells. For finitely supported g,
\[
 \langle g,(L+t)^{-1}g\rangle
    \le \langle Bg,(-\Delta+t)^{-1}Bg\rangle+\tfrac16\|g\|_2^2 .               \tag{5}
\]
Indeed, as in III, let T synthesize the tensor quadratic spline obtained by convolving the centered cell indicator with itself three times. Write \(l_i=2-2\cos\theta_i,\ l=\sum l_i,\ p_i=1-l_i/6,\ q_i=1-l_i/4+l_i^2/120,\ P=\prod p_i\). The symbols of \(B^*T,\ T^*T,\ T^*(-\Delta)T\) are \(P,\prod q_i,\sum_i l_i p_i\prod_{j\ne i}q_j\), respectively, by the integer samples of the fourth and sixth convolutions and the difference formula for the derivative. Since \(0<q_i\le p_i\), testing the continuum inverse by \(T(L+t)^{-1}g\) gives a lower bound with multiplier \(P/(l+t)\). Use \(1-P\le l/6\).

Let \(G=.074184\) be the upper bound on the continuum cubic constant \(\int |F|^3\le G\|F\|_2\|\nabla F\|_2^2\) proved by the two-shot enclosure in the appendix below. With \(e=\|\nabla F\|_2^2,\ b=t\|F\|_2^2\), Hölder gives
\[
 \int BV\, |F|^2
   \le (1+z)J^{1/3} G^{2/3} t^{-1/3} e^{2/3} b^{1/3}
   \le C(e+b),\qquad
   C^3=\frac{4(1+z)^3 G^2 a N^2}{27z}.
\]
The numerical choice satisfies \(C+(1+z)M/6<a\). By Cauchy with weight BV, the continuum inverse form on \(Bg\) is at most \(C\sum |g|^2/V\) when g vanishes on the zero set of V. Thus (5) gives the lattice inverse form bound with coefficient \(C+(1+z)M/6\) on the same sum. Take \(g=Vf\) and use energy Cauchy. This yields
\(\sum V|f|^2\le[C+(1+z)M/6]\langle f,(L+t)f\rangle\)
for every compactly supported f.

Consequently every finite Dirichlet restriction of \(L+t-V/a\) is positive definite. Solve (4) on growing cubes with exterior values one. The solution is positive, since replacing the unknowns by absolute values cannot increase the quadratic minimization objective with nonpositive off-diagonal entries and nonnegative boundary source, and any zero propagates. Normalize at the origin. On each fixed finite set, eventually both neighbor ratios are bounded by \(8+t\) by (4). A diagonal subsequence gives (4) on the full lattice. Neither a zero eigenvalue in \(\ell^2\) nor a uniform lower bound on \(\phi\) is required.

## 3. Three integer stencils

From the cap and \(J\le M N^2\),
\[
              0<t<.0831,\qquad 0\le V/a<.2808 .
\]
For every edge we have
\[
                  R^{-1}\le\phi_y/\phi_x\le R,\qquad R=1.816 .                 \tag{6}
\]
To verify, let \(e_1\) be the first coordinate vector. For \(b_0\le t\le b_1\), it suffices to find a finitely supported real test T with
\[
   LT\ge (.2808-b_0)T_++b_1 T_-+10^{18}(1000\delta_{e_1}-1816\delta_0),
                   \qquad T_\pm=\max(\pm T,0).
\]
Indeed \(T L\phi\le[(.2808-b_0)T_++b_1 T_-]\phi\). Sum by parts and use translation and reflection. The three tests, on cubes of radius n in the maximum norm, have sizes

| \(10^4 b_0\) | \(10^4 b_1\) | n | number of orbits |
|---:|---:|---:|---:|
| 0 | 370 | 10 | 6006 |
| 370 | 650 | 12 | 11375 |
| 650 | 831 | 13 | 15120 |

The program generates integer T invariant under the signed permutations of the last three axes. Each of the eight shifts is counted even when several shifts belong to one orbit. It checks the displayed inequality directly at every orbit, with integer scaling by \(10^4\), and checks negativity on the boundary. Outside the cube T is zero and the latter check implies the required inequality there as well. The generating iteration has no role in the validity of the inequalities.

## 4. Edge duality

Set \(\kappa=4R/(1+R)^2\). On a pair with \(r=\phi_y/\phi_x\), use \(s=\kappa(r^{-1}-r)/2\). The elementary bounds
\[
 s-s^2/2\ge \kappa(1-r),\qquad -s-s^2/2\ge\kappa(1-r^{-1})
\]
both follow from \(\kappa\le4r/(1+r)^2\). By a scalar square,
\[
 \frac{(H_x-H_y)^2}{2(H_x+H_y)}
          \ge s(H_x-H_y)-s^2(H_x+H_y)/2
          \ge\kappa[H_x(1-r)+H_y(1-r^{-1})].
\]
Sum using (6) and \(\sum H<\infty\). Equation (4) gives
\[
    {\cal I}\ge\kappa\sum H L\phi/\phi
          =\kappa[(1+z)J/a-t\sum H]\ge\kappa J/a,
\]
as claimed. In particular no estimate of the cost by a continuum derivative of the actual amplitude has been used. A vanishing U at one end of an edge causes no problem.

Run fishermass.py with standard Python for the rational arithmetic of (2), (3), the spectral comparison and all three stencils. Its continuum input is G above, independently reproducible with gnball.py and python-flint. The local polynomial check is siteflowcert.py in SiteFlow.md.

## Appendix. Verification of the continuum cubic bound

For \(v\in H^1(\mathbb R^4)\) use
\[
                  \int |v|^3\le G\|v\|_2\int|\nabla v|^2,\qquad
                             G=0.074184 .                                      \tag{3}
\]
For clarity, take the usual sharp-constant reduction. Normalize a maximizing sequence to both quadratic norms one by dilation and amplitude. Rearrangement permits radial nonincreasing data. Compactness in \(L^3\) follows by local Rellich and uniform \(O(r^{-2})\) tails for the functions times the \(L^2\) bound. A nonzero maximizer follows from lower semicontinuity and the definition of the supremum. The Euler equation of the quotient gives after positive rescalings the positive radial solution Q of
\(-\Delta Q+Q=Q^2\), decaying at infinity. Use the standard regularity and strong maximum principle, and Kwong's uniqueness theorem for \(-\Delta Q+Q=Q^p\) on \(\mathbb R^n\) (Arch. Rational Mech. Anal. 105, 1989, 243–266), here \(p=2,n=4\). Testing with Q and by dilation gives \(\int|\nabla Q|^2=2\int Q^2,\ \int Q^3=3\int Q^2\), hence sharp constant \(3/(2\|Q\|_2)\).

The script gnball.py brackets \(Q(0)\) by \(8.67193429998,\ 8.67193429999\). At \(r=19\) the first regular radial shot has value and slope strictly positive, the second has negative value. The shots solve \(u''+3u'/r=u-u^2\) with zero initial slope. A first zero has strictly negative slope by uniqueness and thereafter the solution keeps decreasing while negative, by \((r^3u')'=r^3 u(1-u)\). A first turn with positive value must be below one and strict, and the energy \(u'^2/2-u^2/2+u^3/3\) is then negative and nonincreasing, excluding a subsequent zero. These two open alternatives cannot cover the connected bracket. Any remaining shot stays positive and decreasing, continues by its energy bound, and tends to zero. Indeed the only other possible limit is one by the radial equation. In that case \(u-1>0\) would satisfy \(-\Delta(u-1)\ge u-1\) globally, impossible by testing on a ball with first Dirichlet eigenvalue less than one. A zero limit gives exponential decay by comparison on the exterior with a decaying exponential since \(u-u^2\ge u/2\) there. Thus the bracket contains the ground state.

### Enclosure details

At \(r=1/2\) use the Taylor series in \(t=r^2/8\). For initial value \(a\) in the bracket the coefficients in the recursion below are bounded by \(9\cdot10^j\) by induction, and the squared series coefficients by \(81(j+1)10^j\). At \(t=1/32\) the tails for the function, slope and integral \(\int_0^r x^3 u(x)^2 dx\) with the indicated truncations are below \(2^{-205}\), by the geometric series and its first derivative. Propagate the radial ODE with that last integral as a third variable. On the disk of radius \(4h\) about each center, for \(r<3\) the bounds \(|u|<11, |u'|<40\) follow by first exit from the checked initial \(|u|<9, |u'|<20\) and
\[
         40/32<2,\qquad (132+120/(1/2-1/32))/32<20.
\]
For centers \(3\le r<19\) use \(|u|<2, |u'|<4\) from the checked unit bounds and
\(4/8<1,\ (6+12/(3-1/8))/8<3\).
The integral increment on each complex disk is bounded by \(4h(r+4h)^3 \sup |u|^2<5000\). These bounds give Cauchy tails below \(2^{-115}\) after degree 68 at distance h, allowing subtraction of the constant integral term. The enclosed shot with the **whole** initial bracket needs propagation only to 8. Its radial squared-mass integral there is in \(20.7129\pm0.000057\). Use this lower bound with \(2\pi^2\), dropping the exterior mass, to get (3). The code uses python-flint balls.
