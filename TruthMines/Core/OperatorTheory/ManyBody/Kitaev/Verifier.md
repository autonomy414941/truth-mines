# The physical Feynman–Kitaev verifier Hamiltonian

The circuit uses the same finite qubit registers, native two-qubit gates, full
binary unary clock, and half-weight propagation terms as the existing
[initialized history-state construction](README.md). A chosen set of data
qubits is initialized to zero, leaving the other qubits as a witness. The
output word is accepted when a designated data bit is one.

The Hamiltonian includes all of the existing clock and propagation terms,
one input test per initialized qubit, and a two-site output test. The output
test is the diagonal projector onto the final physical clock bit being one
and the data output bit being zero. This definition includes illegal clock
words; they are not removed by a hypothesis.

## Lean statements

Import [Verifier.lean](Verifier.lean). The native
`finite_physical_verifier_hamiltonian_correctness` theorem establishes:

* For a normalized allowed witness, its normalized history has energy
  exactly its rejection probability divided by the number of legal clock
  times, T+1.
* If every allowed witness has acceptance mass at most b times its squared
  norm, with 0 ≤ b < 1, every vector on the full binary clock and data
  registers has energy at least (1−b)/(25(T+1)²) times its squared norm.

`verifierTerm_posSemidef` and `verifierTerm_local` prove that every summand is
positive semidefinite and supported on at most five physical qubits.
`readoutPenalty_local` gives the two-site support for the final test.
The native Hermitian eigenvalue corollaries give an eigenvalue below or
equal to the completeness threshold for any supplied allowed witness, and
bound every eigenvalue below by the soundness threshold in the rejecting
case.

## Proof

The legal slices of the normalized history are the propagated input divided
by √(T+1); illegal slices are zero. Consecutive slices cancel each physical
propagation term. The clock and input penalties vanish. The output test reads only legal
time T on the history because every illegal amplitude is zero. This gives the exact completeness formula.

For soundness, let E be the energy of an arbitrary full-space vector, and
write F(t) for its legal-time slices transported back by the prefix circuit.
The old native clock estimate bounds the total illegal mass by E. The
half-weight propagation terms bound the sum of squared increments of F by
2E, and Cauchy–Schwarz bounds the squared difference F(t)−F(0) by 2TE.
Delete the uninitialized coordinates of F(0) to obtain an allowed witness w.
The input penalties bound the squared deletion error by E, and the output
penalty bounds the squared rejected component of the final slice by E.
The verifier promise then bounds (1−b) times the squared norm of w by
6(T+1)E, using the output component, endpoint propagation error and
deletion error. Applying the same three-vector inequality to each F(t)
bounds (1−b) times its squared norm by 24(T+1)E. Sum over legal times and
add the illegal mass; 25(T+1)²E bounds the weighted full-space mass.

## Scope and sources

[Kitaev, Shen and Vyalyi, Classical and Quantum Computation](https://doi.org/10.1090/gsm/047),
chapter 14, and [Kempe–Regev](https://arxiv.org/abs/quant-ph/0302079) describe
the verifier-to-Hamiltonian construction. [Bausch–Crosson, Quantum 2:94
(2018)](https://doi.org/10.22331/q-2018-09-19-94), Theorem 7 and §5.2.2,
give quadratic UNSAT-penalty scaling for the uniform path as well. The
constant above is deliberately nonoptimal and uses this project's
half-weight propagation normalization. No new asymptotic bound or full
formal QMA-completeness theorem is claimed.

[Cslib Frontier's KitaevSpectral](https://www.cslib.io/cslib-frontier/CslibFrontier/Foundations/Quantum/KitaevSpectral.html)
already formalizes the Geometrical Lemma, an abstract legal-clock Poincaré
estimate, and a lower bound of (1−√b)/(2(T+1)³) for endpoint projections.
Its [verifier API](https://www.cslib.io/cslib-frontier/CslibFrontier/Computability/Circuit/Quantum/Verifier.html)
defines uniform circuit families and acceptance probabilities, while its
[LocalHamiltonian](https://www.cslib.io/cslib-frontier/CslibFrontier/Foundations/Quantum/LocalHamiltonian.html)
module concerns check Hamiltonians and the toric code. The present theorem connects the
soundness promise to actual initialized and measured qubits of this
repository's existing physical circuit, produces a quadratic energy bound
on the full register, and includes the exact history-state energy. It
neither duplicates the abstract Geometrical Lemma nor introduces another
circuit, clock, or locality API.
