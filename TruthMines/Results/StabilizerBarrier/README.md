# Stabilizer energy from a protected sector with three copies

## Target and quantitative consequence

[Wei, Han, Li and Liu, arXiv:2609.40220v1, Theorem 15, Corollary 18 and Proposition 23](https://arxiv.org/pdf/2609.40220v1#page=34) obtain a logarithmic lower bound on the two-qubit depth following any stabilizer seed for a fixed positive energy-density target on a qubit family derived from ternary Tanner codes. They allow unrestricted ancillary qubits and discard. Equations (187)-(191) give the coefficient 1/5 on log₂ N. The underlying no low-energy trivial magic question is [Conjecture 1 of arXiv:2503.04566](https://arxiv.org/pdf/2503.04566#page=6).

This package gives a different quantitative obstruction in the same setting. The finite theorem in Statement.lean replaces a degree proportional to the square root of the number of completing stabilizers by **exponential concentration on a whole stabilizer subspace**. It uses small sets of witnesses for individual local terms. The dimension comparison uses only single local words. For the qubit family of the cited theorem the consequence is

    D >= (2/5) log₂ N - (2/5) log₂ log(N+1) - O(1).

Solution.lean proves the finite obstruction in Lean. The cited code-family theorem and the translation to circuit parameters below are mathematical applications outside the claim. This is a stabilizer-seed result. No general quantum PCP, NLSS or non-Clifford initial layer conclusion follows.

## Finite statement

Use an orthonormal common eigenbasis of m commuting effects on a Hilbert space of dimension 2^n. Let H be their sum. Work with a binary projective Pauli frame of Hermitian involutions spanning the full operator space. Translation into the spectral basis also conjugates every word and the seed. A stabilizer seed has norm one, and for every word it is a signed eigenvector or has zero expectation. Ordinary stabilizers have this property because each word outside their maximal commuting Pauli space anticommutes with a stabilizer.

The i-th effect lies in the linear span of frame words from a binary subspace B_i of dimension at most k. Each individual word of any B_i fails to commute with at most g effects in the Hamiltonian. Assume an orthogonal direct sum of three copies of a space contains every eigenvector of energy strictly below b m. In these coordinates every word of each B_i has equal diagonal compressions on the copies and zero off-diagonal blocks between them. The three copies can be larger than the band.

For m,k,g positive integers and 0<δ<=1, if

    (1+2 k m) exp(-δ² m / (128 g sqrt(2k))) < 1,                            (1)

then every stabilizer seed has mean energy strictly above (b-δ)m. The dimension of unused ancillary space never enters (1).

## Local completion

Fix a seed. Include every local label on which it is a signed eigenvector, and extend to a maximal pairwise commuting subset T of the union of the B_i. Words not included anticommute with a selected one and have zero seed expectation. In each term expansion delete words outside T. This preserves the seed mean. All remaining terms commute with the selected words. Measuring each selected word and choosing an outcome of no higher mean for this truncated sum gives a unit vector v with definite signs on T. On v every deleted word has zero expectation by anticommutation. Thus the original mean on v is no larger than that on the seed.

Let P be the common subspace with those signs. Its dimension is a power of two. One elementary proof imposes signs successively. If both outcomes occur in the old subspace there exists a frame word with a nonzero matrix element between the two outcomes, by spanning all operators. It must commute with all old tests and anticommute with the new one. It interchanges the two outcome subspaces bijectively. Each nonredundant sign therefore halves the dimension.

For each i choose at most k words from T in B_i spanning the selected local labels there. Their signs force all local signs by projective multiplication. Separately select at most k words from T detecting every failure to commute with T inside B_i. This is possible by intersecting B_i successively with the centralizers of individual words of T until no further decrease is possible. The centralizers are binary subspaces. Each strict decrease drops dimension by at least one. The second set of witnesses can lie outside B_i.

On the joint correct outcome of these at most 2k witnesses the i-th effect compresses to a scalar e_i, its expectation on v. Indeed a contributing Pauli either anticommutes with a witness or is in T and has prescribed sign. Write E=sum_i e_i. On all of P the mean is E.

## Uniform upper tail

For any unit vector w in P tilt by exp(tH), t>=0, and normalize to z(t). Each signed witness S fixes w. Only at most g effects in H need be retained when conjugating S by exp(tH), since the effects commute. If A is their sum then 0<=A<=g I. The vector exp(t(H-A))w is still fixed by S. Comparing it to exp(tH)w shows

    ||(I-S) z(t)|| <= 2(1-exp(-tg)) <= 2tg.

The union bound for commuting binary tests shows that z(t) is within tg sqrt(2k) of its projection onto the joint correct subspace for term i. Splitting the expectation of the i-th effect about this projection costs at most twice that distance. Consequently

    <z(t),H z(t)> <= E + 2m g sqrt(2k) t.

This controls the derivative of the log moment log <w,exp(sH)w> at t=s/2. If E<=(b-δ)m, integrate up to s=δ/(64 g sqrt(2k)) and apply the spectral Markov bound. The squared norm outside the three copies is at most

    η = exp(-δ² m / (128 g sqrt(2k))).

Indeed the derivative throughout the interval is at most (b-δ/2)m. There is slack in the constants. The estimate holds for every unit vector w in the whole subspace P.

## Counting dimensions at the cut

Take G to be the sum of the signed failure projections for the first sets of witnesses at all sites. It has at most k m summands and vanishes on P. Its common zero space is exactly P and on the orthogonal complement G>=I by commutativity. Let Q project onto the three copies. On Q the compression of G is three identical blocks.

For w in P, ||Q w||² >= (1-η)||w||², and the G expectation on Q w equals that on (I-Q)w, at most k m η ||w||². By (1) this is strictly below half the squared norm on every nonzero vector of QP. Thus the spectral subspace below 1/2 of the compression has dimension at least dim P. Conversely the orthogonal projection from this spectral subspace onto P is injective because G>=I on the orthogonal complement. Equivalently the high coordinates of the three blocks together with the exterior coordinates separate points on the orthogonal complement of P. This is the injection used in Cut.lean. The dimensions are equal. Three identical blocks force divisibility by three, contradicting the power-of-two dimension.

## Proof files

* Frame.lean, Labels.lean, Generators.lean and Coordinate.lean set up the Pauli action, the two binary dimension arguments and real diagonal expectations.
* Measurement.lean and Completion.lean construct a common outcome of no greater energy. Witness.lean proves the scalar expectations and the global generator count.
* Failure.lean gives the commuting union estimate. Transport.lean and Rank.lean show that the nonzero joint sign space has dimension indivisible by three.
* Functional.lean, Tilt.lean, Moment.lean and Leakage.lean prove the exponential estimate, including the differentiations.
* Penalty.lean, Copies.lean and ProtectedPenalty.lean control the sum of failures. Cut.lean and SpectralCut.lean compare both dimensions using the spectral theorem. Solution.lean combines the estimates.

## Circuit specialization

For the Hamiltonian in Eqs. (134) and (149)-(152) of Wei et al., use the unpadded subsequence, N=2n₃ physical qubits and m=Θ(N) commuting projectors of locality l and incidence Δ bounded independently of size. Theorem 19, with the linear barrier of Corollary 18, gives a protected factor of dimension 3^q for q>=1 on the entire spectral projection up to b m with some b>0. It is protected on at most αN sites for some α>0. Use one logical trit as the three copies. The individual Hamiltonian terms preserve this band and are supported on fewer than αN sites for large N, so they also have identical diagonal blocks and admit a common eigenbasis on the other factor. They commute on the outside space too.

Let U have depth D on arbitrary finite width, L=2^D. In the output spectral basis the frame consists of the qubit Paulis conjugated by U and the same coordinate change. With the output Hamiltonian extended by identity on discarded wires, take B_i to be the labels of all Paulis on the backward cone of term i through U. The pulled-back term is in their span by the Pauli basis identity. The cone contains at most l L wires, so k<=2 l L suffices. Each such word spreads forward to at most l L² wires, hence changes at most g=l Δ L² effects. Matrix elements on the discarded wires preserve the protection condition. For L<=c(N/log(N+1))^(2/5) this support fits αN and g sqrt(2k)=O(L^(5/2)). With δ=b/2 and c a sufficiently small constant, (1) holds at every sufficiently large size. This proves the stated depth consequence including mixtures. No efficiency assumption on preparing the stabilizer or on the discarded width is used.
