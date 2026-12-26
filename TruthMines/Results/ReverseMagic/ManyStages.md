# Arbitrarily many stages after an unrestricted shallow circuit

Argument. This strengthens the width-independent reverse-magic theorem in README.md. Take the same family and energy normalization. Write L=2^D. A preparation from zeros may use

1. any depth D of arbitrary two-qubit gates with unrestricted connectivity and any finite number of wires,
2. any number of global Cliffords interleaved with arbitrary Pauli rotations, and
3. arbitrary discard.

Move all Cliffords in step 2 to its beginning by conjugating the axes. Let r be the binary dimension of the span of the resulting output Pauli labels, ignoring phases. This is ordinary span dimension, not symplectic rank. For sufficiently small fixed energy density,

    (1+r) L^9 >= c n

with a constant c>0 independent of total width and stage count. In particular a constant-depth bottom circuit requires a linear-dimensional collection of subsequent axes, even if angles and total number of rotations are unrestricted. A tail of g arbitrary two-qubit gates interleaved with Cliffords has the same bound with r replaced by 4g. A tail acting in the algebra of r Pauli generators need not have any efficient synthesis. This is a restriction on the non-Clifford part after the initial shallow circuit, not a lower bound on the total number of unrestricted gates alone.

## Two changes to the proof

It suffices to rule out sequences (1+r)L^9=o(n), so r=o(n). In output coordinates, split the axes into system and discarded parts. The discarded labels span a space of dimension at most r. By symplectic elimination a Clifford on discarded wires maps them into at most r wires: put paired generators on individual X,Z pairs and the radical on separate Z coordinates. This final coordinate change does not change energy and can be absorbed into the preceding Clifford. Thus the circuit is R C V where R acts only on a register B of b<=N+r qubits containing the N system wires. The remaining register is E. Expanding the product of rotations shows R lies in the span of the 2^r Pauli labels in the axis space, and conjugation in either direction sends a Pauli into the span of a single coset of this space. This is also true of a product of arbitrary two-qubit gates after transporting their four local Pauli generators per gate. No factor exponential in gate count is needed.

### 1. Replace the state before R by a Clifford channel

Let rho be the B marginal before R. Keep the span S of all labels with |Tr(rho P)|>=tau, for tau=tau0 2^(-r/2), tau0 a sufficiently small positive constant. Project its Pauli expansion onto S by twirling over the symplectic orthogonal of S. The expectation of every output system Pauli after R changes by at most tau0: R* P R has at most 2^r coefficients with squared sum one, and every deleted label has expectation less than tau. Since each Hamiltonian term has a constant Pauli coefficient one-norm and there are O(n) terms, the additional energy is O(tau0 n). This suffices for the protected projection estimate. No site-by-site replacements are needed.

Implement exactly this projection coherently, keeping all purifying wires. In symplectic normal form S has full pairs, single Z labels, and missing qubits. Preserve the full pairs, copy each single computational coordinate by CNOT to a fresh zero target and retain the copy instead of its source, and replace each missing qubit by half a fresh Bell pair. Undo the coordinate change on retained wires. The entire operation, including swaps and changes of coordinates, belongs to the global Clifford C', with V extended by idle wires. The marginal is as claimed because dephasing and complete depolarization remove exactly the unwanted labels.

For each member s of a basis of S chosen from the high-expectation labels, the new pre-R expectation is unchanged. The remaining generators completing the Pauli basis of B can be taken as X on each retained copy and X,Z on each fresh Bell half in normal coordinates. Pulled back through C' V, each of these flips or phases only fresh zero wires (X on the CNOT target pulls back to itself). Hence each costs at most two input excitations. This particular implementation is important. Arbitrary purifications of a twirl need not provide this bound.

Apply the excitation-count proof of README.md to U0=C' V on register B. It uses only this basis property. Use the original color bound for the mean, since the single-generator variance refinement would cost an exponential factor in r. The h=L^4 cone colors give mu(s)<=h log(1/tau^2)=O(h(1+r)) on the high labels. With O(n) basis members we obtain

    K=C0 n(1+r)L^7,   E_tw exp(s A)<=exp(2sK) for 0<=s<=1/h,

where A=R U0 G U0* R* and the twirl is on all B. Indeed conjugating by R leaves the twirled state I_B/2^b tensor sigma_E invariant. Here sigma_E is the E marginal after the coherent replacement.

### 2. Positive products and the vacuum test

Use the same orthogonal logical shifts on the system with the other wires untouched. The E marginal is dominated by sigma_E/p. Each product Y of k commuting parent projections has at most 4^(Lk) Pauli labels before R and at most 2^r 4^(Lk) afterwards. Expand over B with coefficients on E. For a B Pauli its system part either has small weight and gives exact cancellation, or contracts exponentially on the protected space, with the extra B wires carrying a norm-one Pauli. Positivity still gives -B_I <= B_P <= B_I. The identical marginal argument yields

    |diff(A^k)| <= (2/p) exp(-gamma n) 2^r 4^(Lk) E_tw A^k.

In the polynomial test replace N by b in the tail estimate and set the cutoff to 100(K+(b+1)h). Then t=O(sqrt(n(1+r)) L^(7/2)), Lt=o(n), and t<=cutoff/(2h) eventually. The scalar coefficient and tail bounds are unchanged. The expectation difference is bounded by exp(-gamma n+O(r+Lt))=o(1), contradicting the vacuum separation. This proves the tradeoff.

More generally, if the last unitary acts on B of O(n) qubits including the system and both conjugation directions send each Pauli to at most 2^r Pauli labels, the same proof applies without any axis hypothesis. Gates that discard workspace during a unitary computation can simply leave those wires idle. The proof does not allow unrestricted classical feedforward in the shallow circuit.

## Statement conventions

In Statement.lean the extensive input satisfies H >= sigma Delta. This is equivalent up to a constant to the normalization used in the companion argument for m=Theta(n). Even without a lower bound on m, replace n/(sigma m) in the projection estimate by 1/sigma under this convention. Empty-support terms vanish since they are positive scalars annihilating the nonempty code. At most Delta times n nonempty terms occur. The constants in the proof are uniform for fixed degree, locality, distance and soundness parameters. A bound for sufficiently large n implies the all-n conclusion by decreasing c, since the left hand resource product is at least one. Taking an infimum over each nested error subspace is exactly squared orthogonal distance. All labels use the computational X,Z exponent convention modulo scalar phases.
