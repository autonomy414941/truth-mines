---
status: obstructed
related: [riemann-hypothesis-grh]
summary: The simple-eigenvalue Loewner root count on arbitrary real nodes follows from Gueguen's Hermitian Toeplitz theorem.
---

# Loewner eigenpolynomials on distinct real nodes

## Verified obstructions

Literature comparison for PR #175. Gueguen's theorem, stated as Theorem 1 in
[Trench, SIAM J. Matrix Anal. Appl. 15 (1994), 938–942](https://doi.org/10.1137/S0895479892239007),
already gives the two-sided inertia bound, even counting multiplicities.
The following change of basis explains the application. This is a review
note, not a Lean certificate.

Let A = M − λI have nullity one, with real kernel vector ξ ≠ 0 and
inertia counts p positive and q negative. Write d = n − 1. The case n = 1
is immediate. Give polynomials of degree at most d the Hermitian form
with Gram matrix A in the basis ℓᵢ(x) = ∏_{j≠i}(αⱼ − x). Distinct nodes
ensure this is a basis. Its radical is spanned by P = ∑ ξᵢℓᵢ.

For polynomials f,g of degree below d, both coefficient vectors sum to
zero because the leading coefficients of the basis elements agree.
Multiplication by x on these vectors acts by D = diag(αᵢ), since
(x − αᵢ)ℓᵢ is independent of i. Thus [xf,g] = [f,xg] by
DA − AD = b1ᵀ − 1bᵀ. In particular the monomial Gram matrix is Hankel,
so [f,g] = L(conj(f)g) for a moment functional L, with conjugation on
coefficients.

Choose w in the upper half-plane with P(w) ≠ 0. Change basis to
eₖ = (x − w)ᵏ(x − conj(w))^(d−k), k = 0,…,d. These are independent
by the invertible Cayley substitution. The products conj(eⱼ)eₖ depend
only on k − j, so the new Gram matrix T is Hermitian Toeplitz with
unchanged inertia. Its kernel vector c consists of the coefficients of
P in this basis. Evaluation at conj(w) gives c_d ≠ 0. Since adj(T) is a
nonzero multiple of cc*, its leading principal minor of order n − 1
is nonzero. This checks Gueguen's exclusion of a shared eigenvalue.

Zero has index r = q + 1 in ascending order. Hence ∑ cₖzᵏ has at least
|n − 2r + 1| = |p − q| unit-circle roots. The substitution
z = (x − w)/(x − conj(w)) carries upper-half-plane roots of P into the
disk and their conjugates outside it, preserving multiplicities. Their
combined count is at most d − |p − q| = 2 min(p,q). Degree loss in P
only contributes roots at z = 1. No reflection symmetry or equal spacing
of the nodes is needed.
