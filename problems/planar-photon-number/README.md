# Minimum Euclidean photon number in the plane

Status: open

For any smooth regular simple closed plane curve, is the Euclidean photon-number integral at least 2π²? Ruijsenaars–Stodolsky, J. Math. Phys. 49 (2008), 023502, arXiv:0710.4276, equations (2)–(5) and conjecture following (29). The ellipse formula and the failure in higher dimensions are in the same paper. AIM problem 770.

**Plan (argument, being checked).** With complex coordinates z, write K(t,s) = Im(z′(s)/(z(s)−z(t))). The energy is twice the integral of K(t,s)K(s,t). Row integrals are odd multiples of π by tracking the chord argument through one turn. The logarithmic single-layer kernel should symmetrize K, as for the Neumann–Poincaré operator. Center off constants. On the product Hilbert space use the positive symmetrizer on the first and second variables as commuting operators A,B. Symmetrization gives (A+B)v = (A−B)u for the skew and symmetric parts v,u. Positivity, commutation and injectivity then imply ||v|| ≤ ||u|| by testing on the dense range of A+B. This would give the claimed bound without needing a smooth Riemann mapping theorem.

**Alternative (argument).** In conformal boundary coordinates the chord argument is half the sum of the two parameters plus the imaginary part of a holomorphic logarithm of the divided difference. Mixed energy of its Fourier modes is nonnegative since only same-sign frequencies occur. This uses substantial external conformal boundary regularity.

**Local progress (Lean).** For C² regular simple period-one curves the kernel K is bounded and log chord length L is square-integrable. The accumulated angular phase has cosine −1 by the limiting unit tangents, and the row integral is constant c with c² ≥ π². A single-valued primitive built by reflection from an integral of −log(1−z)/z on Re z < 1 gives the exact reciprocity identity K L = L Kᵀ at kernel level, by integrating separately on the intervals between marked points.

**Updated plan (argument).** Use the compact spectral theorem on one variable in place of product operators. Let P remove the mean, S = −2 P L P. Expand the negative logarithm of squared chordal distance in powers of its complement, a finite-rank positive kernel. This should make S positive compact with null space the constants. For a unit eigenvector e of positive eigenvalue λ, λ ⟨K e,Kᵀ e⟩ = ⟨S Kᵀ e,Kᵀ e⟩ by reciprocity and K1 = c. Parseval then leaves at least the constant contribution c².
