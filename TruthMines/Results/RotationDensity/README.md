# A low-energy obstruction beyond two full layers of Pauli rotations

Paper argument for early review. No machine-checked result is claimed here.

## Statement

For every positive m set N=256m. There is an explicit frustration-free rational 256-local Hamiltonian of degree one on N qubits, an average of m projectors, with the following property. Start from zeros on N+A qubits for any A, use arbitrary global Clifford gates interspersed with at most 538m rotations exp(i theta P) for arbitrary real angles and Hermitian Pauli strings on any supports, then discard A qubits. The output energy is at least 1/125. Moreover the probability of measuring energy at most 1/250 is at most 2^(-m/2).

Thus two full parallel layers of arbitrary single-site Z rotations, before, between and after which arbitrary global Cliffords are free, fail even with A <= 13m additional wires per layer (269m rotations per layer). Arbitrarily many stages subject to the same total budget also fail. In contrast, one parallel layer with enough linear workspace prepares an exact ground state. The example has a constant-depth preparation by unrestricted local gates. It gives neither NLTS nor NLSS and does not resolve quantum PCP.

## A real block state with small Pauli expectations

Use k=256, q=2^k and any binary basis of the field of order q. With Tr the absolute field trace, define

    v = q^(-1/2) sum_x (-1)^Tr(x^7) |x>,   B=|v><v|,
    H = (1/m) sum_j (I-B)_j

on disjoint k-qubit blocks. Off the identity all Pauli expectations of v have modulus at most 4/sqrt(q). Indeed write a Pauli up to phase as a translation by a times a trace character indexed by b (the trace pairing is nondegenerate). For a=0 this is orthogonality. Otherwise the expectation up to phase is the normalized sign sum of

    f(x) = Tr((x+a)^7 + x^7 + bx).

Its quadratic part is Tr(a x^6 + a^2 x^5 + a^4 x^3). The polar form f(x+y)+f(x)+f(y)+f(0) is Tr(L(x)y). Moving Frobenius powers off y and raising the coefficient to the fourth power gives

    L(x)^4 = a^8 x^16 + (a^16+a^2) x^8 + (a^8+a) x^2 + a^2 x.

The leading coefficient is nonzero. At most sixteen x are in the radical. Squaring the normalized sign sum and changing variables to a shift x and base point y gives an average of (-1)^(f(x)+f(0)) times the character average in y. Only those sixteen possible shifts survive. This proves the bound.

In binary coordinates Tr(x^7) has degree at most three because x, x^2 and x^4 are linear. Each signed cubic phase is a product of parity phases by

    4uvw = u+v+w-(u xor v)-(u xor w)-(v xor w)+(u xor v xor w).

Use the analogous two-bit identity for quadratics. All needed parities can be computed into fresh zero wires by CNOT, phased in parallel, then uncomputed, starting with uniform superpositions. The number of wires per block is constant.

## Tensor bound with unrestricted cross-block entanglement

Let J be any r selected blocks. A stabilizer state on all wires has reduced density on these blocks equal to 2^(-kr) times a sum of the signed stabilizers supported there. This follows by expanding the input zero projector, conjugating by a Clifford and tracing out all other wires. At most 2^(ks) of these stabilizers can be supported on any chosen s blocks. Indeed their average on those blocks is a nonzero projector of trace 2^(ks) divided by their cardinality, since only the identity has nonzero trace. The trace is a positive integer.

Write u=4/sqrt(q). Each term in the target expectation is bounded in modulus by the product over j in J of u+(1-u) times the indicator that the term is identity on j, where the local factor is 1 on identity and u otherwise. Expanding this product over subsets of required identities and using the support count gives

    <product_{j in J} B_j> <= (u+(1-u)/q)^r <= 2^(-125r).

There is no independence assumption on the circuit or the stabilizer. In particular the argument does not assume multiplicativity of stabilizer fidelity.

## Positive moment and circuit cost

Let S count successes when measuring the commuting B_j, so measured energy is 1-S/m. The positive operator M=product_j [I+(2^125-1) B_j] has expectation E 2^(125 S). Expansion and the tensor bound give <M> <= 2^m on every stabilizer state.

For a Pauli rotation, extract a multiple of pi/4 as a Clifford so the remaining angle t lies in [0,pi/4]. Then

    exp(i t P) = (cos t - sin t) I + sqrt(2) sin t exp(i pi P/4).

The last exponential normalizes Paulis by direct conjugation. Both coefficients are nonnegative with squared sum-of-coefficients at most c=4-2 sqrt(2) by Cauchy-Schwarz on (cos t,sin t) and (1,sqrt(2)-1). Expanding G rotations produces a linear combination of stabilizer vectors with coefficient one-norm at most c^(G/2). Apply the triangle inequality after M^(1/2) tensor identity on discarded wires. It gives

    E 2^(125 S) <= 2^m c^G <= 2^(124m),

since c^538 < 2^123 (use sqrt(2)>1414213/1000000 and integer powers). Jensen gives 125 E S <= 124m. Markov at 2^(124.5m) gives the claimed tail.

The same proof with growing fixed block parameter k gives any rotation density strictly below 1/(2 log2 c), about 2.18869, at a sufficiently small positive constant energy. Indeed the exponent per block in the tensor bound can be taken as k/2-3. For real states the rate 1/2 for the tensor fidelity exponent per qubit cannot be exceeded by this method, since a Bell state across two copies has squared overlap 1/q.

## Scope and prior work

Coble, Coudron, Nelson and Nezhadi, [arXiv:2310.01347](https://arxiv.org/abs/2310.01347), Theorem 1 gives a sharp energy inequality for the D-state model through n rotations. Their Theorem 3 gives simultaneous NLTS and linear rotation cost. Al-Ghattas, Gamarnik and Kiani, [arXiv:2610.02166](https://arxiv.org/abs/2610.02166), Corollaries 1.7 and 1.8 treat a dense random spin model and include much broader shallow blocks. Here the threshold crosses two complete rotation layers at bounded degree, with an exponential energy tail and a workspace separation. It concerns single-axis rotations per layer only. Whether this crosses the external significance bar is under review.
