# Real-time evolution of the physical Wilson Hamiltonian

## Statement

For a nonnegative self-adjoint operator A on a complex Hilbert space, construct a unique strongly continuous one-parameter group U of unitary equivalences. For every pair of vectors y and z, the orbit of y has strong derivative −iz at zero if and only if (y,z) is in the original graph of A. Every U(t) preserves that full graph in both directions. The exact Lean target is `StoneEvolution.HasHamiltonianDynamics A`, using Mathlib's `LinearPMap`, `HasDerivAt`, `AddChar` and `LinearIsometryEquiv`. No generator, bounded resolvent, eigenbasis or spectral gap is an assumption.

For an even-time periodic infinite-volume Wilson weak limit at nonnegative coupling, the same theorem applies to the actual transfer, its physical Hilbert space, and the self-adjoint logarithm on the orthogonal complement of the transfer kernel from [#1064](https://github.com/tomato414941/truth-mines/pull/1064). For β > 0 and N ≥ 1, the [transfer kernel is trivial](Injectivity.md), so the group acts on the entire physical Hilbert space. No mass gap, continuum limit or relativistic dynamics is claimed.

## Construction

1. For the actual closed graph of A, the sum map (x,Ax) ↦ x+Ax is bounded below: ‖x+Ax‖² = ‖x‖² + 2 Re⟨x,Ax⟩ + ‖Ax‖². Its range is closed. Any vector orthogonal to it would be an eigenvector at −1, hence must vanish. The first coordinate of its inverse gives the positive injective contraction R = (I+A)⁻¹, with (y,z) in the graph of A exactly when R(y+z)=y.
2. For a resolvent coordinate s>0 put Fₜ(s) = s exp(−it(1/s−1)), with Fₜ(0)=0. The extra factor gives joint continuity at zero even though the bare phase need not extend there. The bounded spectral calculus gives Wₜ=Fₜ(R), with Wₜ* Wₜ=R² and WₜWᵤ=RWₜ₊ᵤ. The isometry Rx ↦ Wₜx extends globally; its inverse has time −t. Approximation by a resolvent vector gives strong continuity.
3. The time derivative of sFₜ(s) is −i(1−s)Fₜ(s). Integrating this equality for continuous functions gives the strong Schrödinger equation in integral form:
   U(t)Rx − Rx = −i ∫₀ᵗ U(v)(x−Rx) dv.
   Conversely, if the orbit of y has derivative v, commute R with the derivative and apply the formula at Ry. This gives R(y+iv)=y, exactly the graph equation. The same commutation proves invariance of the full graph.

4. If two unitary groups have the prescribed derivative graph, invariance follows by commuting a fixed unitary with the orbit before differentiating. Their orbits of a domain vector give a difference f with derivative −iAf. By symmetry, the derivative of ⟨f,f⟩ vanishes, and f(0)=0. The groups therefore agree on the dense domain and, by continuity, everywhere. Both the supported logarithmic Hamiltonian and its group are unique.

## Classical sources and boundaries

- [G. Teschl, *Mathematical Methods in Quantum Mechanics*, §5.1, Theorem 5.1](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe.pdf#page=135): strong unitary evolution, its exact differentiability domain, and invariance. The target here is the nonnegative self-adjoint case. The converse for an arbitrary weakly continuous group (Theorem 5.2) is not asserted.
- [M. Lüscher, *Construction of a selfadjoint, strictly positive transfer matrix for Euclidean lattice gauge theories*](https://bib-pubdb1.desy.de/record/396349/files/7611148.pdf#page=3) gives the finite-volume transfer interpretation. The group construction does not require a compact or injective transfer.
- [#1059](https://github.com/tomato414941/truth-mines/pull/1059) constructs bounded analytic semigroups and real-time boundary groups on individual cyclic sectors. [#1064](https://github.com/tomato414941/truth-mines/pull/1064) constructs the global unbounded logarithmic Hamiltonian from its resolvent. Neither identifies the maximal strong generator of one global real-time group.
