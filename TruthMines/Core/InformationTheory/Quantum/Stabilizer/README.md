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
| [BinaryWeyl](BinaryWeyl.lean) | Exact signed Z^b X^a representatives acting on EuclideanSpace over binary-vector coordinates, Hermitian phase representatives and eigenspace identities |
| [BinaryWeylComparison](BinaryWeylComparison.lean) | Actual standard-basis matrix comparison, binary character orthogonality from Pauli completeness, and nonvanishing Pauli coefficient between any two nonzero vectors |

Current consumers: `Results/UnboundedAncillaMagicHamiltonians` uses the full
symplectic frame theory for arbitrary-ancilla convex saturation; `Results/LinearQuantumGV`
uses the same native Pauli/Clifford matrix identities for its physical gate and encoder proofs.
The magic-state-specific projector vocabulary remains definitionally unchanged and its
trace/conjugation identities reuse `Quantum.Separability`. The existing `Results/Depolarizing`
uses an arbitrary finite site type with `Fin 2` bits, not this register type; it shares the
single-qubit completeness theorem in `Core/LinearAlgebra/PauliOperators` directly.
The ancilla trace, magic-state threshold and separation theorems are in the corresponding result package.


The `BinaryWeyl` operator model uses the exact original shift/phase convention
of `Results/StabilizerEnergy` and `Results/StabilizerBarrier`. Its actual
standard-basis entries are compared with the shared matrix Pauli strings
using the existing binary coordinate equivalence and explicit phase. In the
single-site case with both binary coordinates equal to one, the canonical
matrix is Y = -i ZX whereas the Hermitian operator spin is i ZX = -Y.
The phase in the comparison preserves this distinction.
The character resolution and matrix-coefficient connectivity use the
same canonical Pauli completeness theorem, also used for the zero-state projector
expansion in UnboundedAncillaMagicHamiltonians. The problem-specific maximal
commuting-system predicate remains in the stabilizer energy specification.
