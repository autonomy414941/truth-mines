# Minimum Euclidean photon number in the plane

Status: open

For any smooth regular simple closed plane curve, is the Euclidean photon-number integral at least 2π²? Ruijsenaars–Stodolsky, J. Math. Phys. 49 (2008), 023502, arXiv:0710.4276, equations (2)–(5) and conjecture following (29). The ellipse formula and the failure in higher dimensions are in the same paper. AIM problem 770.

**Plan (argument, being checked).** With complex coordinates z, write K(t,s) = Im(z′(s)/(z(s)−z(t))). The energy is twice the integral of K(t,s)K(s,t). Row integrals are odd multiples of π by tracking the chord argument through one turn. The logarithmic single-layer kernel should symmetrize K, as for the Neumann–Poincaré operator. Center off constants. On the product Hilbert space use the positive symmetrizer on the first and second variables as commuting operators A,B. Symmetrization gives (A+B)v = (A−B)u for the skew and symmetric parts v,u. Positivity, commutation and injectivity then imply ||v|| ≤ ||u|| by testing on the dense range of A+B. This would give the claimed bound without needing a smooth Riemann mapping theorem.

**Alternative (argument).** In conformal boundary coordinates the chord argument is half the sum of the two parameters plus the imaginary part of a holomorphic logarithm of the divided difference. Mixed energy of its Fourier modes is nonnegative since only same-sign frequencies occur. This uses substantial external conformal boundary regularity.
