# Checks and comparison

## Which separation is used

The metric is the [Pomeransky–Sen'kov solution](https://arxiv.org/abs/hep-th/0612005). [Durkee §§3.2 and 5.4](https://arxiv.org/abs/0812.0235) separates the zero-energy null Hamiltonian and discusses failure of the direct product ansatz for the massless scalar. The mixed prefactor is essential in (2). [Chanson, Martin, Rodriguez and Temoche, (76)–(84), Appendix A.2](https://arxiv.org/abs/2212.12537) already use such a prefactor and derive a two-variable Klein–Gordon equation for the doubly spinning ring. In their $x=\cos\theta$, $y=-R/r$ coordinates it is proportional to $x-y$ up to a radial factor. The present argument combines that device with the angular inverse at **zero stationary frequency**, then uses the horizon ratio, compact rectangle and the two spectral limits. It gives no separation assertion at general frequency. We used [Chruściel, Cortier and García-Parrado Gómez-Lobo §§4,5](https://arxiv.org/abs/0911.0802) for regularity of the horizon and the axes and for end coordinates.

Other relevant problems include [Benomio §§6–10](https://arxiv.org/abs/1809.07795) on long-lived waves in thin black rings and [the charged scalar hair setting](https://arxiv.org/abs/2207.13114) with static charged objects, a massive charged scalar and self-interaction. The boundary conditions, spectral parameter and equations here are specific to (1). Generic irrational values of $h$ exclude the stationary waves immediately by the horizon flux. Rationality alone is insufficient. The existence proof at the exceptional parameters uses the global radial boundary problem, beyond the local negative sign or the existence of trapped rays.

## Verification

* [check.py](check.py) uses exact SymPy arithmetic. It reuses the determinant and inverse polynomial verification of [Rings](../TimelikeTubes/check.py), checks the change of measure, both kinetic factors and the conjugation, compares the rational potentials separately up to a shared constant, certifies the derivative bounds by Bernstein coefficients, and checks the radial square and the angular trial bounds. The rational computations with $a,b$ take place in a function field. In the original and final expressions evaluated in the open rectangle the denominators do not vanish at extremality, so the identities there also follow by continuity.
* [Crossing.lean](Crossing.lean) checks the prefactor identity after clearing denominators, the ratio identity, the radial square, both integer threshold estimates, the locked indicial obstruction, the split of the angular derivative and existence and uniqueness of a crossing for a continuous strictly decreasing curve positive at the left end. These checks do not formalize the differential equations, the geometric premises or the spectral analysis.
* As an independent numerical test, for $(k,l)=(6,-10)$ and $i=0$ the spacing prediction for $M=\log(1/q)$ is about $2.133270$. Solving the matching equation in [Accumulation](Accumulation.md) for $j=0,\ldots,7$ gives approximately
$$
 6.903411,\ 8.913853,\ 11.022785,\ 13.152071,\
 15.284743,\ 17.417927,\ 19.551185,\ 21.684454 .
$$
For this check use the first 13 and then 27 Jacobi polynomials with parameters $(6,6)$ times $(1-X^2)^3$ for the angular Rayleigh–Ritz matrix, 120-point Gauss–Jacobi integration, and integrate the angles from $s=10^{-7}$ and $t=-20$ with initial values $\arctan(\delta/(|l|(1+q)))$ and $2\delta e^{-20}$ respectively. The two runs with relative tolerances $10^{-7},10^{-10}$ differed by less than $5\cdot10^{-7}$ in all eight values. These are diagnostics only.

The signs of the horizon phase may be reversed together by conjugation. Dropping the additional extremal logarithm, imposing regularity of the original Fourier amplitudes for nonzero horizon frequency, or using a discrete endpoint spectrum for $B$ at $q=0$ would change the analysis.
