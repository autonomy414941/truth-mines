# Binary Sidon sets in the hypercube

Status: open

For C⊆{0,1}ⁿ with all unordered sums distinct under coordinatewise integer addition, determine the rate (log₂ |C|)/n, in particular whether it is at most 1/2+o(1). The Cohen–Litsyn–Zémor upper bound is about 0.57525. See [the discussion of the constant-weight version](https://arxiv.org/pdf/2603.27639#page=8) and the [formal conjectures entry](https://firsching.ch/formal-conjectures/src/FormalConjectures/GreensOpenProblems/%C2%AB31%C2%BB/).

## Approach

Investigate distance distributions. The number of ordered distinct pairs at distance d is at most binom(n,d) 2^d by unique differences. Seek stronger constraints across distances using the Fourier spectrum of the indicator and the restrictions on repeated coordinate projections. Compare with the LP methods for error-correcting codes and the entropy method for the two-user adder.

## Trial bound 0.57475 (argument and computation, Lean pending)

Adapt [Salmon §2.3](https://arxiv.org/pdf/2609.03736#page=13) to the distance multiplicity constraint. The scalar LP exponent on its own does not control positive off-diagonal terms. Instead use a real PSD matrix A with T(A)−λA PSD, T(A)_{ij}=(n−2d(i,j))A_{ij}, λ=0.70107n. Write K(z)=∑ᵢ A_{i,i⊕z}², m=∑ K. PSD averaging the Schur squares over translations (subtract the uniform indicator mean), then counting ordered pairs per XOR displacement z≠0 by 2^|z|, gives with τ=.70104n, δ=.14948:

(λ−τ)|C|² m/2ⁿ ≤ ∑_{x,y∈C} (n−2d(x,y)−τ)K(x⊕y) ≤ n(|C| K(0) + 2^{δ n} m).

Seek K(0)/m ≤ poly(n) exp(n(H(q)−H(g)+3η)), for binary entropy H in nats. From floating-point computation at q=.00944, s=.103314, g=q+s(1−2q), η=.000001, 1+(H(q)−H(g))/ln 2≈.57472281 and Γ=1−4(√(1−q)−√q)²s(1−s)≈.70110559. Use the tensor power R of the rotation by sine √s of diag(√(1−q),√q), with squared norm 1 and Rayleigh quotient nΓ. Compress R by two commuting projections. Q keeps sufficiently large Hamming levels, carrying nearly all of diag(R²)=Bernoulli(g)^n by concentration. For P take the span of images of the typical eigenspace of R under all coordinate permutation invariant matrices. This gives a central projection of rank at most (n+1)^4 exp(n(H(q)+η)), using pair types for the dimension. The compression changes R by o(1) in Frobenius norm. Maximize the T Rayleigh quotient on invariant PSD matrices supported on PQ. Vary towards the compression of T(A), also PSD, to obtain an eigenmatrix of the compressed map. Since P is central and Q diagonal, T(A) dominates this compression. Level sizes bound K(0) by (tr A)² exp(−n(H(g)−2η)), and (tr A)²≤rank(P)m. This elementary route should avoid Schur–Weyl theory.
