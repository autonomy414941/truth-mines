# Verification of the angular Gaussian classification

The proof of the full classification is analytic. The programs check its normalization, strict inequalities, equality parameters and examples in dimensions two through five. Both use the Python standard library.

~~~sh
python3 -E -B -O verify.py
python3 -E -B -O independent.py
~~~

## Rational certifications

The first program expands the tilted radial moment
$\int_0^\infty r^j\exp(-D r^2/2+br)\,dr$ in powers of $b$.
The untilted moments $K_j$ have initial values
$K_0=\sqrt{\pi/(2D)}$, $K_1=1/D$ and obey
$K_{j+2}=(j+1)K_j/D$. Each Taylor parity has one sign. The ratio of the absolute terms at $k+2$ and $k$ is
$$
\frac{b^2(j+k+1)}{D(k+1)(k+2)}.
$$
It decreases with $k$, since $(j+k+1)/(k+1)=1+j/(k+1)$ and $k+2$ increases. Thus a geometric series encloses each tail once the ratio is below one. Termwise integration is valid by domination by the integral with tilt $|b|$. The program bounds $\pi$ by the alternating arctangent series in Machin's formula. Integer square roots and outward rounding give rational endpoints for all comparisons.

For $b=-1,0,1$ and dimensions two through five the program compares independent moment enclosures on both sides of the integration-by-parts identity and certifies strict Cauchy–Schwarz inequalities. The integral identity itself is proved in the manuscript. At the north and south thresholds in dimensions three through five, it encloses $H_d(\pm1)$ and evaluates the density on the corresponding null meridian at $|t|=1-1/4096$. In all six cases the inward change of the unnormalized density has the predicted strict sign and absolute value greater than $10^{-10}$. Enclosures of the precision use monotonicity of the radial integrand in $D$.

At a rational test latitude both ascent and descent from the north pole are certified for unit-determinant examples with top multiplicities one, two and three. For the five-dimensional transverse spectrum $(1/32,2,2,8)$, the program brackets all three stationary latitudes by rational derivative signs, including a saddle circle in the variance-two eigenspace. Four in-memory changes were also run separately. The verifier rejected the prediction of a north minimum on every meridian, a sign reversal at southern equality, a lost radial Jacobian power and a reversed tilt.

## Independent numerical replay

A separate Claude Opus 5.5 session wrote a standard-library verifier from the model and test cases without access to the proof or the first program. It computes the surface density in two ways, by a moment series and by trapezoidal integration of the Cartesian Gaussian along a ray in log-radius coordinates. The replay also evaluates the base moment by a Gaussian CDF series and propagates it by integration by parts. The two density evaluations agree to relative error below $2\times 10^{-61}$ on ten directions in dimensions two through five using 64-digit decimal arithmetic. This is an empirical quadrature cross-check. The rational enclosures above supply the certified inequalities.

The supplied verifier passed as written. For the version here we included the covariance determinant in both radial formulas, required the predicted sign of each fourth-order term, and extended the controls to rotated directions on the modal circle and two-sphere. All 56 checks pass under optimized Python. They include a unit-determinant saddle, a non-unit-determinant example with positive north curvature, and northern and southern equality examples whose fourth-order terms have opposite signs.

## Source checks

In the original paper, equations (3), (5) and (6) give the shifted moments and covariance constraints. Section 2.2 gives Proposition 1, equation (11), the subsequent two conditionals and the counts 553 and 176. Appendix A.2 restricts its curvature calculation to the last transverse eigenvector immediately before equation (25). The manuscript uses both the largest and the smallest transverse directions to test a putative minimum. [Paine, Preston, Tsagris and Wood](https://doi.org/10.1007/s11222-017-9756-4)

## Blind rederivation

A tool-disabled Claude Opus 5.5 session received the model, the classification question and the published suggestion. It received neither the threshold formula nor the manuscript or code. It recovered both thresholds, the full list of stationary spheres, the Hessian signatures, strict extrema at equality and the saddle correction. Its meridian coordinate was the standardized tilt $z=\alpha t/\sqrt{D}$. Its monotone scalar was $zM_{d+1}(z)/M_d(z)=M_{d+2}(z)/M_d(z)-(d+1)$, whose derivative is the covariance of $r^2$ and $r$ in the $r^d$-weighted law.

## Manuscript review

A separate tool-disabled Claude Opus 5.5 session rederived the formulas and requested revisions to the exposition. The revised manuscript distinguishes the vacuous conditional conjecture from the false supercritical local-minimum assertion, writes out the extremal envelopes and their equality cases, and locates each latitude sphere over its eigenspace. Another fresh Claude Opus 5.5 session returned **ACCEPT** after checking the revised proof, including the fourth-order signs, determinant constraint and counterexample. The mathematical review used supplied bibliographic facts; the direct source checks are identified above.
