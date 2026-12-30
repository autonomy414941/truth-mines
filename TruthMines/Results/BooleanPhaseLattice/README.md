# When can Fourier cuts speed up worst-case circuit counting?

Research checkpoint, 2026-12-30. The main obstruction concerns the strategy that cuts internal wires of a given Boolean DAG, enforces consistency by Walsh expansion, and counts the resulting low-degree polynomials separately. The obstruction holds even after mixing different cuts and collecting identical phases. There is no unrestricted circuit lower bound or lower bound on general counting algorithms here.

[Statement](Statement.lean) and [proof](Solution.lean) give nine closed Lean claims. [Guarded construction, affine restrictions and approximation](../../../papers/boolean-phase-lattice/README.md) gives the circuit application as a mathematical proof, with finite checks. The distinction between the representation and the cost of summing it is important.

## Summary

* For any circuit with an odd number of satisfying inputs, k cut wires and degree bound D≥1 on both the recomputed wires and the output for each guess must satisfy N≤(k+1)D. Thus the small-cut hypothesis k=o(N^{1/(D−1)}) for D≥2 fails as a universal guarantee in the range D≤log₂ N. This argument already works for an N-input conjunction.
* More generally, for **arbitrary allowed monomial supports**, the integer span of the corresponding polynomial signs has an exact diagonal description. The weights are determined by set covers. They give the minimum power-of-two denominator for each target and the precise divisibility of all possible totals.
* For suitable guarded DAGs even collecting terms cannot reduce a pointwise expansion below 2^{N−O(log N)} distinct phases. This allows characteristic-zero coefficients of arbitrary magnitude, and includes low-degree phases from different cut sets. The companion proof tolerates a separate affine restriction of logarithmic codimension per term and a constant mean-square error. The constructed instances encode the count of an arbitrary original circuit.

## The integer span

Identify a Boolean vector with its set of ones. Write M_A(X) for the indicator A⊆X. For a family H of allowed sets, let a phase mean the sign of the XOR of any finite list of M_A with A in H, so each monomial contributes the factor 1−2M_A. Let Λ(H) be their integer span. Define τ_H(A) as the least number of sets from H with union **equal** to A. The empty union has cost zero, an impossible union cost infinity. No downward closure is assumed.

**Coordinates and diagonal.** Every integer table has unique integer coordinates c_A in the basis M_A. The table belongs to Λ(H) precisely when every c_A is a multiple of 2^{τ_H(A)}, meaning zero if τ_H(A) is infinite. To see this, expand a product of signs. Each choice of k nonconstant terms contributes the corresponding union with a coefficient divisible by 2^k. Conversely each cover of A by k members gives 2^k M_A as a product of k differences of signs from one, and expansion uses only phases. Unitriangular evaluation in the inclusion order establishes the basis assertion.

For a table f with those coordinates, the least j≥0 such that 2^j f is in the lattice is therefore

    max({0} ∪ {τ_H(A) − v₂(c_A) : c_A ≠ 0}).

This also describes the minimum possible 2-adic valuation of a common denominator in any rational representation. An odd factor in the denominator cannot cure a missing factor of two. An infinite value means no representation. The formula imposes no upper bound on representation length.

**Totals.** The greatest common divisor of the sums of the phases is

    2^{ min_A [τ_H(A) + N − |A|] }.

Indeed the sum of M_A is 2^{N−|A|}. The diagonal description gives both divisibility and attainment in the integer span. For H all sets of size at most D≥1 the exponent is ⌈N/D⌉, by partitioning into blocks. Thus a table of odd total requires exactly that denominator exponent in this model. In this case the integer coefficient at the full monomial is odd, and no cover requires more than ⌈N/D⌉ sets.

**Cuts and sharpness.** For a check q with sign 1−2q in the generating family, multiplying a lattice element by 2q stays in the lattice. Thus any integer combination of conjunctions of k such checks, scaled by 2^k, is in the lattice. If its total is not divisible by 2^{j+1}, then N≤(k+j)D. A single accepting assignment, tested by ANDs on blocks, attains the odd-total bound. The divisibility for the degree-only case is also a classical consequence of Ax–Katz. The support-specific diagonal and the circuit application distinguish the statements here.

## Application to the unguarded cut grid

Let a range over all guesses for k internal wires. After substituting a for their outgoing values, write h_{i,a} for their recomputed functions and f_a for the recomputed final bit. Assume the binary degree of **each** of these functions is at most D. Topological order gives exactly one consistent guess on every input, hence as integer functions

    F(x) = ∑_a f_a(x) ∏_{i=1}^k (1 − (a_i XOR h_{i,a}(x))).

This has k+1 checks per branch. If the answer is odd then k≥⌈N/D⌉−1. Reducing the same identity modulo two gives deg F≤(k+1)D even if the answer is even. Checking only the final bit would not suffice. Multiplicative depth h implies D≤2^h, with no limit needed on XOR depth or reuse.

The literal Fourier grid takes 2^{2k+1} terms. At D=2 this is at least 2^{N−1} before charging for the counting subroutine. At D≥3 the coupled-monomial lookup with u free variables requires ∑_{i=1}^{D−1} binom(u,i) ≤ N−u, so u≤√(2N). For 3≤D≤log₂ N, 2k+1 exceeds u by a diverging margin on odd counts. A separate enumeration of the 2^{N−u} outside assignments for every grid entry therefore cannot give a superpolynomial saving in 2^N. For D=1 the cut bound is still stronger. This rules out the proposed all-input guarantee for that enumeration schedule. These estimates alone do not rule out combining terms.

## Why even regrouping can fail

Split the input into m payload bits x and g guard bits z. The remaining four claims are as follows.

* **Protection.** The inductive syntax Stage accounts for the set S of guard labels already used since the last reset and the number j of distinct positive guard factors required. On a guard assignment Y of weight below d, every such wire is affine in x, and it is constant in x if |S∩Y|<j. This is simultaneous induction over the wire operations. A fresh guard multiplies the bit by a primary variable. An ordinary AND consumes one operand at level d. A guessed wire can be replaced by a guard-dependent constant at any level. The sign convention sends XOR to multiplication and AND to selection of the right sign when the left sign is −1. Unrolling an acyclic DAG into this inductive syntax incurs no size charge in this argument.
* **Active.** A joint phase of binary degree at most d+1 that is affine in x whenever |Y|<d is affine in x for **all** Y. Take the product of phases over subsets of a fixed V of size at least d. A monomial of guard support B occurs either zero times or 2^{|V|−|B|} times. Only B=V can survive, leaving payload degree at most one. Induct up the subset lattice, using that signs are their own inverses.
* **Guarded.** For any fixed Y, a weighted sum of such admissible phases giving an integer table of odd total on that slice uses at least 2^m terms over any field of characteristic zero. Indeed every term is now a signed Walsh character, and every unnormalized Walsh coefficient of the target is odd. Pairing inputs along a coordinate proves character orthogonality. All 2^m labels must occur.
* **Guarded totals.** The sum of any one admissible phase across the whole cube is divisible by 2^m, as is any integer combination. On each guard assignment the sign is either balanced or constant. This statement does not require a pointwise target identity.

The actual DAG construction, its cost, per-term affine restrictions, the constant-error result and the finite test counts are in the companion. They are arguments and computations. The unrestricted real sparsity of arbitrary quadratic phases is a different question. Here the phases come from residual wires of the specified DAG or meet explicit guard restrictions.

## Context and limits

The argument makes no use of efficient recognition or largeness of a property of hard functions. It concerns an explicit analysis method and makes no claim about evading natural proofs, relativization or algebrization. In particular no arbitrary oracle gate is assumed to obey the Stage rule. A different representation of the circuit, a nonlinear evaluation of many phases at once, or a mean-only approximation algorithm can evade the pointwise obstruction.

For the classical degree-only divisibility statement see [Ax, 1964](https://doi.org/10.2307/2373163) and the [Ax–Katz discussion here](https://arxiv.org/abs/1404.4852). For the distinct issue of sparsity over unrestricted low-degree polynomials see [Williams, CCC 2018](https://doi.org/10.4230/LIPIcs.CCC.2018.6). External priority has not been established.
