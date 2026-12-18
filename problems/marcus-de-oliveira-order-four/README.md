# Marcus–de Oliveira determinant conjecture, order 4

Status: parked

## Target
**Conjecture (Marcus–de Oliveira).** Let A and B be normal n×n matrices with eigenvalues a and b. Then det(A + UBU*) lies in the convex hull of {∏_i (a_i + b_σ(i)) : σ ∈ S_n} for every unitary U.

**Known cases and claims.**
- The conjecture is known for n ≤ 3.
- For n = 3 there is a short proof. Jacobi's identity for complementary minors makes the determinant linear in the unistochastic matrix S1(U) = (|u_ij|²).
- External claims: arXiv:2612.28466 (Asiryan, Dec 2026) claims the case of real normal matrices of order 4. Several repositories and Zenodo deposits claim further cases. Re-check them before resuming.

## Structure at n = 4 (argument)
- By Cauchy–Binet, det(A + UBU*) = Σ_{α,β} a^α b^{β^c} |det U[α^c|β]|².
- For n = 4 this is linear in the pair (S1, S2). Here S2 is the entrywise squared modulus of the second compound C2(U). The third-order terms reduce to S1 by Jacobi's identity.
- So MOC at n = 4 would follow if (S1(U), S2(U)) always lay in the convex hull of the pairs (P_σ, C2(P_σ)) for permutation matrices P_σ (the "compound-hull" route).

## Results (computation, w-5, 18 Dec 2026)
- **The compound-hull route fails (numerical LP).** For Haar-random U, an exact LP feasibility test (HiGHS) places (S1, S2) outside the hull in 4 of 300 samples. Their infeasibility is 0.047 to 0.247. Maximizing the infeasibility over U by Nelder–Mead reaches about 0.54. A proof at n = 4 must therefore use the product structure of the weights a^α b^{β^c}, not just the hull geometry of (S1, S2).
- **No counterexample found (numerical).**
  - Random-restart L-BFGS over (a, b ∈ C⁴, phase θ, U = exp(skew-Hermitian)), maximizing the normalized violation, gave best violation 0 (8 seeds × 400 restarts).
  - At the hull-violating U above, optimizing the MOC violation over (a, b, θ) stays strictly negative (−1e−7 to −1e−4).
  - So product-form weights do not separate the hull-exterior points from the permutation hull.
- These are floating-point numerics with no certificate.

## Next steps
- One target is a certified (rational/interval) exterior point of the compound hull, i.e. a Farkas certificate, to make the route-failure rigorous.
- Another is a description of the linear functionals of product form that are nonnegative on the true (S1, S2) set but not on the hull.

## Branch / PR
No submission. Scratch numerics only.
