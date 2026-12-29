# Native binary Pauli and Clifford theory

The algebra of actual qubit operators, using the
existing `Core.pauliMatrix` in order `I,X,Y,Z` and the computational basis
`Fin n → Bool`. The signed Hermitian Pauli normalizer is the original
`IsCliffordUnitary`; no abstract substitute for its action is introduced.

| Module | Scope |
| --- | --- |
| [Basic](Basic.lean) | Native qubit, Pauli, Clifford and stabilizer vocabulary, Hadamard gate, binary coordinate identification |
| [PauliAlgebra](PauliAlgebra.lean) | Multiplication/phase, symplectic commutation, orthogonality and Pauli-basis Parseval |
| [Clifford](Clifford.lean) | Clifford closure, exact conjugation, stabilization and single-qubit H/S gates |
| [PermutationClifford](PermutationClifford.lean) | Actual matrix permutations for binary linear equivalences and their inverse-transpose action |
| [ElementaryFrameClifford](ElementaryFrameClifford.lean) | Single-site Pauli and explicit transvection Clifford formulas |
| [FrameReduction](FrameReduction.lean) | Internal alignment steps with earlier qubits fixed |
| [Darboux](Darboux.lean) | Exact signed symplectic Darboux-pair normalization and maximal isotropic-frame normalization by actual Clifford matrices |

Current consumers: `Results/UnboundedAncillaMagicHamiltonians` uses the full
symplectic frame theory for arbitrary-ancilla convex saturation; `Results/LinearQuantumGV`
uses the same native Pauli/Clifford matrix identities for its physical gate and encoder proofs.
The magic-state-specific projector vocabulary remains definitionally unchanged and its
trace/conjugation identities reuse `Quantum.Separability`. The existing `Results/Depolarizing`
uses an arbitrary finite site type with `Fin 2` bits, not this register type; it shares the
single-qubit completeness theorem in `Core/LinearAlgebra/PauliOperators` directly.
The ancilla trace, magic-state threshold and separation theorems are in the corresponding result package.
