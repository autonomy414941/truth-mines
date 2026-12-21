# Finite periodic quantum chains

This module is part of the active `quantum-many-body-info` Foundation track
(`k`-local Hamiltonian spectral and locality theorems). It adds no new
external mathematical claim.

* `LocalHamiltonian.lean` defines product-basis local matrix lifts by the
  identity on the complement of an embedded set of sites, and their periodic
  translates. The Hilbert space is Mathlib's complex `EuclideanSpace`;
  expectations use `Matrix.toEuclideanLin`.
* `LiebSchultzMattis.lean` targets the finite-ring **global**-twist
  Lieb–Schultz–Mattis–Yamanaka–Oshikawa–Affleck theorem for an arbitrary
  finite onsite basis and any Hermitian finite-range repeated interaction
  preserving the integral onsite charge sum.

## Exact draft targets

`liebSchultzMattisVariationalStatement` and
`liebSchultzMattisEigenstateStatement` are propositions, not proven
theorems in the draft. The first asks for one of the two genuine diagonal
global twists of a normalized translation eigenvector at filling M/L not
in the integers. The twisted vector is orthogonal, remains in the same
charge sector, and has energy at most the reference energy plus C/L.
The second obtains an actual orthogonal energy eigenvector in that sector
above a lowest-energy reference vector and within the same bound. The
constant C is explicit and depends only on the width, the onsite charge
bound, and the Hilbert–Schmidt norm of the local term as defined by
`TruthMines.Core.LinearAlgebra.Unitary`.

## Proof plan

1. A one-cell rotation changes the weighted charge moment by the total
   charge modulo the ring length. The two twisted vectors have a different
   translation eigenvalue and therefore are both orthogonal to the reference
   vector. The complex diagonal phases preserve norm and the charge sector.
2. For a nonzero local matrix entry, the spectators agree and the two
   window charges coincide. The phase difference therefore depends only on
   the weighted charge difference within the window, modulo the length,
   including for windows that cross the cyclic cut.
3. Average the two opposite conjugations before estimating. The scalar
   perturbation is then cosine minus one, so its absolute value is
   quadratic in the small local angle. Split the product basis over
   window and spectators, use ordinary finite Cauchy–Schwarz with the
   local Hilbert–Schmidt norm, then sum over all L translates. At least
   one of the two expectations is at most the average.
4. For the eigenstate conclusion, restrict the Hermitian matrix as a
   symmetric map to the invariant subspace of the appropriate charge
   sector orthogonal to the reference eigenvector. Apply Mathlib's
   finite-dimensional spectral theorem and the resulting Rayleigh
   average. No spectral gap, sine cancellation, or spectral conclusion
   is an input axiom.

## Literature and scope

* E. Lieb, T. Schultz and D. Mattis, *Two Soluble Models of an
  Antiferromagnetic Chain* (1961), Appendix B.
* H. Tasaki, *Lieb–Schultz–Mattis Theorem with a Local Twist for
  General One-Dimensional Quantum Systems* (2018),
  [arXiv:1708.05186](https://arxiv.org/abs/1708.05186), Theorem 0
  and §4.1. One unit cell may consist of several physical sites; the
  onsite basis here is that of a cell.

This is the finite-size spectral/variational branch, not the local-twist
theorem in a macroscopic subinterval, a higher-dimensional theorem, or a
thermodynamic-limit conclusion. Entropy is not used in this spectral result.
