# Finite periodic quantum chains

This foundation formalizes the established finite-ring **global**-twist
Lieb–Schultz–Mattis theorem at fractional filling for a finite onsite
basis with integral charges, and an arbitrary Hermitian finite-width
repeated interaction preserving the charge in its window.

## Main theorems

* `lieb_schultz_mattis_variational`: a normalized momentum eigenvector
  at fractional filling has a unit, charge-preserving, orthogonal trial
  vector obtained by one of the two opposite global twists. The twist
  belongs to Mathlib's matrix unitary group. The trial vector's energy
  exceeds the reference energy by at most C/L.
* `lieb_schultz_mattis_positive_twist_energy`: at any filling, the
  fixed positive global twist of a normalized sector ground state has
  energy excess at most 2C/L, without requiring definite momentum.
* `lieb_schultz_mattis_positive_twist`: at **nonintegral filling**
  (`¬ (L : ℤ) ∣ M`), the fixed positive global twist of a momentum
  sector ground state yields an orthogonal unit trial vector with excess
  at most 2C/L. These are the energy and orthogonality parts of
  Tasaki's Theorem 0, with the independently derived constant 2C for
  the fixed orientation rather than the averaged constant C.
* `lieb_schultz_mattis`: a normalized sector ground state at fractional
  filling has a normalized orthogonal **energy eigenstate in the same
  charge sector** with E₀ ≤ E ≤ E₀ + C/L. The ground state is not assumed
  unique or required to have definite momentum. Equality E = E₀ is
  allowed.

Here L is the number of unit cells (sites in the product presentation),
r is the width of an interaction window, B bounds the absolute onsite
charge, h is the local matrix, and
C = 2π² (2Br²)² ‖h‖ₕₛ. This uses the local Hilbert–Schmidt norm, not the usual operator-norm
constant: the former can exceed the latter by a factor up to the square
root of the local window dimension. Neither the constant nor the
window estimate depends on the dimension of the spectator space. At charge M the finite-ring filling condition is
that L does not divide M. In the spin-chain specialization, the local
charge is the eigenvalue of Sᶻ + S, with S the spin quantum number.
Thus M is the total shifted charge, not the unshifted magnetization.
For a cell with several spins, its local charge is their sum.

## Formal structure

`LocalHamiltonian` defines product-basis matrix lifts by the identity on
the spectators through the existing `Kitaev.inflate` construction, as used
by `LiebRobinson.spinLift` as well. The embedding-induced basis split
allows arbitrary finite site embeddings and onsite types. The formula
and Hermitian property follow from `Kitaev.inflate_apply` and
`Kitaev.inflate_adjoint`. The Hilbert spaces are Mathlib's complex
`EuclideanSpace`; matrices act by `Matrix.toEuclideanLin` and the
Hilbert–Schmidt constant is Core's `hsNormSq`. The bridge
`energy_eq_kitaev_energy` identifies the Rayleigh expectation with the
existing coordinate expectation, not a new energy model.

`Twist` constructs the diagonal unitary phases. Translating a fixed-charge
configuration changes its weighted charge moment by minus its total charge
modulo L. Both opposite twists therefore change the translation eigenvalue
by a nontrivial phase at fractional filling, which gives orthogonality.

`PeriodicCharge` treats wrapped windows without discarding the cyclic
seam: equal spectators and local charge conservation remove the seam modulo
L. In `TwistEstimate`, the average of the opposite conjugations has
multiplier cosine minus one. The quadratic cosine bound and
`LocalBounds`' window/spectator factorization give the L⁻² bound per
window before the sum over L translates.

`Translation` verifies that the actual periodic Hamiltonian commutes
with cyclic translation. If the given ground vector is not a momentum
eigenvector, subtract its projection from its translate to obtain a
second ground vector. Otherwise the twist provides the trial vector;
`ChargeSpectrum` uses Mathlib's finite-dimensional Rayleigh-minimum eigenvalue theorem
on the invariant charge subspace orthogonal to the given ground state
to obtain an actual energy eigenstate.

## Literature and scope

* E. Lieb, T. Schultz and D. Mattis, [*Two Soluble Models of an
  Antiferromagnetic Chain*](https://doi.org/10.1016/0003-4916(61)90115-4)
  (1961), Appendix B.
* M. Yamanaka, M. Oshikawa and I. Affleck, [*Nonperturbative Approach to
  Luttinger's Theorem in One Dimension*](https://doi.org/10.1103/PhysRevLett.79.1110)
  (1997), fractional-filling extension; we formalize the global-twist
  energy and orthogonality conclusions, not filling-dependent momentum
  counting or a degeneracy multiplicity formula.
* H. Tasaki, [*Lieb–Schultz–Mattis Theorem with a Local Twist for
  General One-Dimensional Quantum Systems*](https://arxiv.org/abs/1708.05186)
  (2018), Theorem 0 and §4.1. A unit cell may combine several physical
  sites; the onsite basis here is the basis of a cell.

The arbitrary-site embedding and matrix lift are used here for periodic
windows. The existing `SpinTransport` open-boundary XXX model has the
same product-basis matrix type in its two-level case; its Pauli operators
and generator are not redefined. The translation acts on arbitrary onsite
types with site indices `Fin L`, rather than the `ZMod m`/finite-dimension
words used by the Gosset–Mozgunov finite-size gap development.

This is the finite-size global twist, not the local twist in a
macroscopic subinterval, a higher-dimensional theorem, or a
thermodynamic-limit conclusion. Entropy is not used in this spectral result.
