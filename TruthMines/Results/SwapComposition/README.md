# A product witness defeats local assignment testers for signed swaps

Consider the path on three quantum variables of dimension \(d=n+1\), \(n>0\). The left edge asks for exchange symmetry and the right for antisymmetry. Each relation by itself has many exact witnesses. The normalized minimum rejection on the path is at least \((2-\sqrt3)/4\), independent of \(n\). These are noncommuting constraints on two large variables at a time. For \(d=2^r\) each exchange is the product of \(r\) ordinary two-qubit swaps.

The theorem below rules out a generic quantum alphabet reduction by independently testing the relations on encoded assignments, even if **all** that is preserved at the shared variable on an honest input is the distribution of a single measurement in a code basis. It permits private quantum proofs coherently controlled by the data. It even allows arbitrary joint witnesses subject only to the measured probabilities and it quantifies the cost of errors there. There is one common *product* witness for the resulting physical Hamiltonian. No decoding requirement is imposed on this witness.

## Model and inequality

Let \(A\) be the physical register for the shared variable. The two edge testers have separate private registers \(B_0,B_1\), each of which can include the other variable, a private proof, and arbitrary further workspace. Each \(H_b\) is a convex combination of binary tests on \(A B_b\), with the following restriction. For each term, apply any fixed isometry from \(A\) into \(Q E\), discard \(E\) and measure **jointly** on \(Q B_b\), where \(\dim Q=q\). The isometry can vary with the term. It is chosen independently of the witness and private input. All spaces can be padded. Ordinary terms each reading at most \(k\) qubits of \(A\) have \(q=2^k\), even with unlimited access to \(B_b\). Test weights, overlaps, degree, number and mutual commutators are unrestricted.

Fix any orthonormal list \(v_0,\ldots,v_n\) in \(A\). On edge \(b=0,1\), and for each \(j=1,\ldots,n\), take an arbitrary unit witness \(\psi_{bj}\) on \(AB_b\). Put
\[
 p_{bj}(i)=\|(\langle v_i|\otimes I)\psi_{bj}\|^2,\quad
 a=\mathbb E_{b,j}\langle\psi_{bj}|H_b|\psi_{bj}\rangle,\quad
 \eta=\mathbb E_{b,j}\sum_{i\in\{0,j\}}(1/2-p_{bj}(i))_+ .
\]
Both averages are uniform. No hypothesis of efficient preparation, common preparation, low energy or approximate marginal preservation enters the inequality. A mixed witness is included by leaving a purifying register with its own edge untested.

**Product bound.** There are \(i\in\{0,\ldots,n\}\) and unit vectors \(u_0,u_1\) on the private registers such that
\[
 \frac12\sum_b\langle v_i\otimes u_b|H_b|v_i\otimes u_b\rangle
 \le a+\sqrt{2\eta}+\frac{\sqrt{q^2-1}}{2\sqrt n}.              \tag{1}
\]
Consequently a physical NO lower bound \(a+\gamma\) with \(\gamma>\sqrt{2\eta}\) forces
\[
  q^2\ge 1+4n(\gamma-\sqrt{2\eta})^2 .
\]
A fixed positive separation and vanishing measurement error require at least \(\tfrac12\log_2 n-O(1)\) qubits from the shared data in some term, including when \(a\) is positive. For \(n=2^r-1\) this is linear in the original block size \(r\). The bound is useful when the right side of (1) is below the proposed soundness. It gives no useful restriction when that right side exceeds one.

## Why the logical and physical assertions go together

For any common choice of logical basis, the two relations accept, respectively,
\[
    \phi_{bj}=(|0\rangle|j\rangle+(-1)^b|j\rangle|0\rangle)/\sqrt2.
\]
Each central marginal assigns probability \(1/2\) to both relevant outcomes. A local assignment tester with an isometric block encoding \(V|i\rangle=v_i\) which admits a low-energy extension of each of these encoded assignments has \(\eta=0\). Only the central classical probabilities are needed. In particular it may append a proof coherently conditioned on the logical basis value before encoding or on these encoded orthogonal branches afterwards. On fixing \(b,j\), the two branches may use completely different outside states. Neither orthogonality of those states nor preservation of the phase is required. The list can be chosen after both testers are known. No common proof, environment or fixed outside map across edges or labels is assumed. The optimization in (1) is over actual unencoded physical witnesses. It therefore obstructs the final decision gap for this form of composition, without an assumption about how to recover an assignment from a cheating proof.

To verify the logical gap, write \(S,T\) for the exchanges of the middle variable with its left and right neighbours. The accepting projectors are \((I+S)/2\) and \((I-T)/2\). The exchanges do not commute for \(d\ge2\), as witnessed by a string with a single nonzero symbol. Let \(U=ST\), so \(U^3=I\). Then
\[
 (S-T)^2=2I-U-U^*\preceq3I,\qquad
 I+U+U^*=(I+U+U^*)^*(I+U+U^*)/3.
\]
Cauchy applied to the mean rejection \((2I-S+T)/4\) proves the lower bound. On the three-dimensional one-excitation subspace the eigenvalues of \(S-T\) are \(0,\sqrt3,-\sqrt3\), giving equality. Only the lower bound is needed.

## Proof of the product bound

For each \(b,j\), choose unit outside vectors \(u_{bj,i}\) by normalizing \((\langle v_i|\otimes I)\psi_{bj}\) for \(i=0,j\). Use any unit vector at zero probability. Write \(X_i=v_i\otimes u_{bj,i}\), \(L=(X_0+X_j)/\sqrt2\). If \(\epsilon_{bj}\) is the sum of the two deficits defining \(\eta\), then
\[
 \|L-\psi_{bj}\|^2=2-\sqrt2\big(\sqrt{p_{bj}(0)}+\sqrt{p_{bj}(j)}\big)
 \le 2\epsilon_{bj}.
\]
Indeed \(\sqrt{p/2}\ge\min(p,1/2)\). Any effect changes in expectation by at most the vector distance on unit vectors, by centering at \(I/2\) and applying Cauchy twice. This costs at most \(\sqrt{2\eta}\) on average. This step allows coherent errors including leakage outside the entire list.

Fix a physical term of one edge and suppress the label \(b\). Let \(V_i\) denote the \(q\)-by-\(\dim E\) coefficient matrix of its isometric image of \(v_i\). They are orthonormal in the Hilbert–Schmidt inner product. For \(K_j=V_0 V_j^*\), Bessel gives
\[
 \sum_{j=0}^n\|K_j\|_F^2
 \le \sum_{x,y=1}^q\||y\rangle\langle x| V_0\|_F^2=q.
\]
In fact \(K_j(x,y)=\langle V_j,|y\rangle\langle x|V_0\rangle_F\). Since \(\mathrm{Tr}\,K_0=1\), the omitted \(j=0\) consumes at least \(1/q\).

Let \(M\) be the rejecting effect on \(Q B_b\) and \(D=2M-I\), a Hermitian contraction. Compress \(D\) between the two chosen unit outside vectors. The resulting \(q\)-by-\(q\) matrix has Frobenius norm at most \(\sqrt q\), even though these vectors can depend on the entire label and on the edge. Replacing \(L\) by the mixture of \(X_0,X_j\) with equal weights changes the rejection by at most
\[
  \tfrac12 |\langle X_j|D|X_0\rangle|
  \le \tfrac12\sqrt q\,\|K_j\|_F,
\]
where the notation includes the readout isometry and the unmeasured identity. The identity part of the centered operator has zero cross term. Average over \(j>0\), apply Cauchy and the Bessel bound, then take the convex combination over the fixed terms. This costs at most \(\sqrt{q^2-1}/(2\sqrt n)\).

Finally choose a common uniform \(j>0\) and a common fair choice \(i\in\{0,j\}\). Prepare
\[
    |v_i\rangle_A |u_{0j,i}\rangle_{B_0}|u_{1j,i}\rangle_{B_1}.
\]
On each edge this reproduces the mixture just analyzed after averaging the common choice. Some one choice is no worse than its mean. This proves (1).

## Scope and tests of the assumptions

This is a no-go for generic **relation-by-relation** quantum assignment testing. It imposes a common central list and two private outside registers. It does not exclude global compilation with no local assignment guarantee, additional checks entangling the two private registers, a label-dependent choice of the data isometry using the proof, or special output families of particular amplifiers. It does not settle general quantum PCP or NLSS. A variable represented only after a decoder by a subsystem with an unrestricted hidden factor is a genuinely different model. For example the two edges can demand that the same hidden central qubit form an EPR pair with their respective private qubits. Both individual tests have zero minimum and the combined minimum is \(1/4\). A separate decoded logical label can remain correct. The probabilities above concern the actual codewords in the physical data.

The termwise interference bound has the indicated dimension dependence. Take \(n=q^2-1\) and the columns obtained from vectorizing the normalized Weyl operators \(X^a Z^b/\sqrt q\), anchored at \(I/\sqrt q\). Read the first factor. The Frobenius bound is saturated. With distinct orthogonal outside records the optimal effect for each label separately achieves interference \(1/2\). This example concerns the estimate for an individual readout, not attainment of the final simultaneous gap by an alphabet reduction.

The checks in checks/signed_swap.py use exact permutation arithmetic for the logical cubic identity and independent spectra, random changes of basis, adversarial measurement choices, arbitrary outside overlaps, nearly missing branches, leakage, the simultaneous product-state comparison and the counterexamples just discussed. They also test how reading a label-dependent data subspace evades the bound. The uniform result follows from the proof above.


## Position relative to earlier results

* Bafna, Nguyen and Zhang, [arXiv:2610.04952](https://arxiv.org/pdf/2610.04952#page=20), §2.6, "Proof composition and alphabet reduction", discuss the obstacle on generic inputs and the possibility of exploiting particular outputs. [CCC 2026 paper 15](https://doi.org/10.4230/LIPIcs.CCC.2026.15), Definition 1.1 and §1.1, explain the amplification and alphabet reduction template. Our obstruction applies to the generic block assignment step, including the two noncommuting relations above. We do not infer that either construction produces this path.
* Aharonov and Zhou, [arXiv:1804.11084](https://arxiv.org/pdf/1804.11084#page=63), §3.3 and Appendix J, distinguish preserving a promise gap from mapping assignments. Their Definitions 13–15 and Theorem 6 concern degree reduction and dilution with spectral-projector or excited-state requirements. We ask for no such properties. Our obstruction concerns locality of reading a large variable, with the two outside blocks kept separate. It does not resolve their degree-reduction question. Aharonov, Arad, Landau and Vazirani, [arXiv:0811.3412](https://arxiv.org/abs/0811.3412), study the amplification step. Aharonov, Arad and Vidick, [arXiv:1309.7495](https://arxiv.org/abs/1309.7495), review the distinction between gap amplification and quantum PCP.
* Brandão and Harrow, [arXiv:1310.0017](https://arxiv.org/abs/1310.0017), obtain product approximations under graph or entanglement restrictions. The outer path already has degree two and the physical graph need not be dense, subject to an expansion condition or low in entanglement. Here the common product state follows from a collection of individual edge costs and two measured probabilities on each input.
* Quantum data hiding, for example DiVincenzo, Leung and Terhal [quant-ph/0103098](https://arxiv.org/abs/quant-ph/0103098) and Eggeling and Werner [quant-ph/0203004](https://arxiv.org/abs/quant-ph/0203004), studies discrimination of given states under restrictions on local operations and communication. Here a term can make an arbitrary joint quantum measurement after receiving a quantum message from the centre. The two private states can even depend arbitrarily on the edge and the label, and need not be hidden from their own test. The bound replaces them by a compatible product assignment. It does not compare discrimination probabilities of the two honest ensembles.
* There is no prefix coding or decoding assumption as in Nayak [quant-ph/9904093](https://arxiv.org/abs/quant-ph/9904093), nor a need to sample Haar unitaries as in [one-shot decoupling](https://arxiv.org/abs/1012.6044). The estimate applies to every fixed readout, using orthogonality of the common central list. There is no proximity assertion for classical strings in Hamming distance.

