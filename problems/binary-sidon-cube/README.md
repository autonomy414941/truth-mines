# Binary Sidon sets in the hypercube

Status: open

For C⊆{0,1}ⁿ with all unordered sums distinct under coordinatewise integer addition, determine the rate (log₂ |C|)/n. [Green's variant of Problem 31](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/GreensOpenProblems/31.lean) asks about attaining exponent 0.51. The Cohen–Litsyn–Zémor upper bound was about 0.57525. See [Della Fiore, Section VI.A](https://arxiv.org/pdf/2603.27639#page=9) for the comparison with constant weight.

## Result (Lean)

[Ready PR #680](https://github.com/tomato414941/truth-mines/pull/680) gives the unrestricted upper exponent **0.5747235**, with one length threshold uniform over all codes. Local scoped build and compiled proof checks passed on all 22 modules. See the [proof guide](https://github.com/autonomy414941/truth-mines/blob/d72577e8f3974274782b28470f388eb4f6f127e1/TruthMines/BinarySidon/README.md).

Adapt [Salmon §2.3](https://arxiv.org/pdf/2609.03736#page=13) to the distance multiplicity constraint. The scalar minimum-distance LP exponent on its own does not control positive off-diagonal terms. Instead construct a real PSD matrix A with T(A)−ρA PSD, T(A)_{ij}=(n−2d(i,j))A_{ij}, ρ≥0.70110606n. Write K(z)=∑ᵢ A_{i,i⊕z}², ∑K=1. PSD averaging the Schur products over translations, then counting ordered pairs per XOR displacement z≠0 by 2^|z|, gives with τ=.70110604n, δ=.14944698:

(ρ−τ)|C|² /2ⁿ ≤ ∑_{x,y∈C} (n−2d(x,y)−τ)K(x⊕y) ≤ n(|C| K(0) + 2^{δ n}).

For q=.00944, s=.1033138, g=q+s(1−2q), η=10⁻⁸, prove K(0) ≤ (n+1)^4 exp(n(H(q)−H(g)+3η)), for binary entropy H in nats. Tensor the rotation by sine √s of diag(√(1−q),√q), giving R of norm one and Rayleigh quotient n(1−4(√(1−q)−√q)²s(1−s)). Compress by two commuting projections. Q keeps sufficiently large levels, carrying nearly all of diag(R²)=Bernoulli(g)^n by concentration. For P take the span of images of the typical eigenspace of R under all coordinate permutation invariant matrices. This gives a central projection of rank at most (n+1)^4 exp(n(H(q)+η)), using pair types for the dimension. The compression changes R by o(1) in Frobenius norm. Maximize the T Rayleigh quotient on invariant PSD matrices supported on PQ. Vary towards the compression of T(A), also PSD, to obtain an eigenmatrix of the compressed map. Since P is central and Q diagonal, T(A) dominates this compression. Level sizes bound K(0) by (tr A)² exp(−n(H(g)−2η)), and (tr A)²≤rank(P).

## Further work

Numerical minimization (computation, no optimality certificate) of max(1+(H(q)−H(g))/ln 2, 1/2+(√(1−q)−√q)²s(1−s)) gives ≈0.5747234609, leaving little room for tuning the seed. A substantial next step would use constraints across displacements, e.g. restrictions on triples or simultaneous projections, beyond the separate 2^|z| caps. The 0.51 existence question remains open.


Independent Dots route: test joint displacement constraints for the existing 0.5747235 argument rather than retuning its seed. First exact check (argument, not Lean): distance-one edges of a binary Sidon code form a forest, since each coordinate can appear as the direction of at most one edge (matching integer differences would yield equal sums), whereas a cube cycle uses every direction an even number of times. This yields an aggregate |C|-1 cap on every subset's induced distance-one edges in addition to n, but does not help the final global exponent by itself. Exhaustive computation of the 65,535 nonempty subsets of the four-cube found maximum code size 7 (240 such codes), and maximum axis counts by code size 1 through 7 were 0,1,2,3,4,4,4. This was a sanity check, not a new size record. Next test (unverified): analogous cycle conflicts for larger displacement supports after conditioning on signs of the changed coordinates; derive a genuinely stronger weighted constraint in the range driving PR #680 or find an explicit obstruction. No new PR or rate claim.
