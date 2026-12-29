# How large must the first register revealing a flat ensemble be?

## Result

Consider any quantum channel on d-dimensional inputs, with output registers S and J. Put q=dim J. Assume its marginal on S is a fixed state σ for **all** inputs. Take a finite ensemble of unit input vectors, sampled uniformly, with mean density I/d. Assume for all complex matrices H that

    E |<v,Hv>|² <= (1-η) |Tr H/d|² + (η/d) Tr H*H,        0 <= η <= 1.      (1)

Suppose the joint outputs on S and J for these vectors are all normalized projections of the same rank D. If even two of these outputs differ then

    η (q D ||σ||)² >= 1.                                                     (2)

Here the norm of σ is the largest eigenvalue. The smaller marginal can have unbounded rank. There is no decoding assumption on S and J, no locality assumption on the channel and no covariance assumption.

For example, if the inputs are a complex projective 2-design, η=1/(d+1) by the second moment (I+swap)/(d(d+1)). If in addition σ is a normalized projection of rank D', then D<=qD' and q D/D' >= sqrt(d+1). Thus the first register revealing even partial information has dimension at least (d+1)^(1/4). By [Gottesman, Theorem 4](https://arxiv.org/pdf/quant-ph/9910067#page=3) an important share in a perfect quantum secret sharing scheme has dimension at least d. In that setting adding the share enables full recovery from a previously private set. Our different assumption is flatness on a finite ensemble. Here the first nonconstant channel can remain far from reversible, as is possible in a ramp scheme.

This result also gives a linear gate-arity obstruction between global Clifford circuits. The application below compares with [Parham, Open Problems 4 and 5](https://arxiv.org/pdf/2504.19966v2#page=12) about alternating Clifford and shallow stages, and [Li](https://arxiv.org/abs/2603.25023) on two-sided long-range magic. With both global Cliffords allowed in one preparation, the first-prefix criterion forces one large gate in an otherwise arbitrary parallel middle stage. The result is about **exact** preparation, including arbitrary finite garbage. An arbitrary bounded-depth middle circuit with overlapping gates in different layers is outside this application.

## Exact formal claim

Statement.lean defines Claim.firstRegister and all its vocabulary. Solution.lean is the only headline theorem. Use B_ij for the images of the input matrix units under a completely positive map. Scale the whole channel by D, so the designated outputs P_v are orthogonal projections. In this normalization complete positivity means the block matrix [B_ij] is positive semidefinite. The Hermitian and quadratic form conditions in CompletelyPositive express precisely this. The predicate Private gives

    Tr_J B_ij = [i=j] Z,               Z <= c I.

For a channel times D use Z=Dσ and c=D||σ||. Conversely the displayed identities and positivity imply that the trace of an output is Tr Z times the trace of the input. The projected outputs therefore all have rank Tr Z, which is positive if two differ. The formal inequality is 1 <= η (q c)². The input convention eval pairs the coefficients v_i times conjugate(v_j) against an array, so the matrix H in (1) is the transpose of that array. This ranges over all complex matrices and preserves trace and Hilbert-Schmidt norm. All spaces and lists can have arbitrary finite sizes.

## Proof

Let B denote the block matrix and K=q c. For a positive operator on a register of dimension q and an arbitrary partner, the operator is at most q times the identity on that register tensored with its partial trace. To see this, separate the q columns of an input vector. The quadratic form on their sum is bounded by q times the sum of their quadratic forms by positivity. Each diagonal block is at most the sum of all diagonal blocks. Apply this to B, regarding the input reference as part of the partner. This gives B<=K I, hence B²<=K B.

Write A=E P_v=(1/d) sum_i B_ii. For any y apply (1) to the coefficient arrays of the individual coordinates of P_v y and sum. Then

    <y,Ay> = E ||P_v y||²
            <= (1-η)||Ay||² + (η/d) sum_{i,j} ||B_ij y||²
            <= (1-η)||Ay||² + η K <y,Ay>.                                   (3)

The last step uses each diagonal block of B²<=K B. Suppose η K²<1. Then a=1-η K is positive. By (3), A dominates a/(1-η) on its range when η<1. The following division-free form includes η=1.

Choose a designated projection P and a unit vector z in the range of A perpendicular to P. Such a choice is possible since the range of A contains all the projection ranges, and two projections differ. For any x put w=P x+<z,x> z. Then <x,w>=||w||² and w=A y for some y. Cauchy-Schwarz for the positive form of A and (3) give

    a ( <x,Px> + |<z,x>|² ) <= (1-η) <x,Ax>.                               (4)

Indeed multiply the square of <x,w> by a, bound by a <x,Ax><y,Ay>, use (3) on y and cancel ||w||² when nonzero.

Choose a column u of z with ||u||²>=1/q. Sum (4) over x=u tensor |j> in the standard basis of J. Both quadratic forms sum to the same number m=<u,Zu> with 0<=m<=c||u||². The sum l of the squared overlaps is at least ||u||⁴ by keeping just the chosen column. Thus a l <= η(K-1)m. If K<=1 this is impossible. Otherwise use q l>=||u||² to obtain 1-ηK<=η(K-1)K, contradicting ηK²<1.

Columns.lean and Averages.lean record the finite identities. Choi.lean, Moments.lean and Gram.lean give the operator and moment inequalities. Projection.lean produces the extra range direction. Range.lean and TraceStep.lean prove (3), (4) and the scalar conclusion without matrix diagonalization.

## Application to a parallel layer between two unrestricted Cliffords

The following specialization explains the circuit consequence and is outside the Lean claim.

Let f be a pure k-qubit state for which every nonidentity Pauli expectation is nonzero and has modulus at most r. Suppose a stabilizer input, arbitrary unitaries on disjoint blocks of at most b qubits, and a final Clifford C produce f exactly on the retained qubits. The input includes any finite number of auxiliary qubits. The global final state factors as f tensor γ with arbitrary unit γ. Then

    4^b >= 2/r.                                                            (5)

Use the ensemble of the d² Pauli translates of f, with d=2^k. Its mean density is I/d. For (1), expand H in the Pauli basis. Conjugation by a random Pauli gives a distinct binary character for each label, so all cross terms vanish in the second moment. The identity coefficient contributes |Tr H/d|² and every other coefficient square has factor at most r². Thus η=r² works, also for non-Hermitian H.

Now encode an arbitrary input h by C* (h tensor γ). On each prefix of the ordered blocks, all ensemble outputs are conjugate by Paulis restricted to the prefix. Indeed the full translations pull back through C to tensor products of Paulis. Their reductions are normalized projections of power-of-two rank. For the original f this follows from the stabilizer input, since before block unitaries the marginal is proportional to the sum of its supported stabilizers. A prefix consists of entire blocks. The input ensemble spans operator space by the same binary character identity and the absence of zero expectations. Hence indistinguishability of these inputs is equivalent to a constant channel.

Take the first prefix giving different outputs. Write D and D' for the ranks there and on the preceding prefix, and q for the dimension of the added block. The smaller channel is private with ||σ||=1/D'. We have D<=qD' by containment of supports after partial trace. Equality would give the same full supported projection for every ensemble input, a contradiction. These ranks are powers of two, so D<=qD'/2. Now (2) gives (5).

### Explicit targets

For k>=5 let d=2^k, identify the binary strings with the field of d elements and write tr for its absolute trace. Put

    g(z)=(-1)^tr(z^7),       c=(-1+3i)/5,       u=i+(i-1)c/d,
    f(z)=(u g(z) + c [z=0])/sqrt(d).

Start on the uniform state, apply phase (4+3i)/5 to the zero string, then phase i to the uniform state by Hadamard conjugation, then g in the computational basis. This verifies the amplitudes and normalization. The targets have

    1/(4d) <= |<f,P f>| <= 5/sqrt(d)

for every nonidentity Pauli P. Write c/u=v+i w. Direct evaluation gives |u|²=1-8/(5d)+4/(5d²), v=(3-2/d)/(5|u|²), w=(1-2/d)/(5|u|²), so 0.55<v<0.65 and 0.15<w<0.25. In units of |u|²/d a nontrivial character alone has numerator 2v+v²+w². For a nonzero shift h the unperturbed character sum has modulus <=4 sqrt(d). Under the trace z^7+(z+h)^7 plus any linear term reduces to degree five with leading coefficient h² by removing even powers using Frobenius. Apply the additive character estimate, for instance [Wan and Wang, Eq. (1)](https://www.math.uci.edu/~dwan/IndexChar.pdf). If the character is positive at h the integer sum is even by pairing z with z+h, and the changes at the two exceptional points add ±2v. Otherwise the original sum cancels and the changes have modulus 2w. This proves both bounds, since a global Pauli phase has no effect.

Equation (5) now forces b>=k/4-(log₂(5/2))/2. Conversely seven parallel layers of one-qubit gates separated by global Cliffords suffice, at polynomial size with clean return. For each selective phase at zero, take t=ceil(log₂(k+1)) plus ancillas and imprint exp(2πi |z| y/2^t) on their integer basis labels y, using Hamming weight |z|. This is one parallel phase layer after computing all required parities by CNOTs, since 2ab=a+b-(a xor b). Its plus component is zero unless z=0. Apply the desired phase to the plus vector on those t bits by Hadamards and a selective zero phase synthesized with O(2^t) Walsh parities in one layer. Undo the imprint. Finally tr(z^7) has binary degree at most three since Frobenius is linear. All O(k³) monomials can be phased in one layer by constant-size Walsh expansions. All parity copies can be uncomputed. This comparison uses arbitrary one-qubit angles and concerns the specified stage model.
