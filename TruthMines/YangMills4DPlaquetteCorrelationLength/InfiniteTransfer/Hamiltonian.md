# Global logarithmic Wilson Hamiltonian

This is part of the `yang-mills-gauge-qft` foundation track at lattice spacing one. The input is the positive self-adjoint contraction T on the physical OS Hilbert space of an actual even-time periodic infinite-volume Wilson weak limit at nonnegative coupling. No discreteness of the spectrum, strict positivity or vacuum uniqueness is assumed. For β > 0 and N ≥ 1, [strict positivity](Injectivity.md) shows that the support S below is the full physical Hilbert space. The domain of the Hamiltonian can still be proper.

## Target and standard interpretation

On the **whole** supported Hilbert space S = (ker T)⊥, construct the unique possibly unbounded nonnegative self-adjoint operator A = −log T. Its domain is specified exactly, not merely via a dense core. To avoid postulating an unbounded Borel calculus, use the bounded resolvent convention: let r(0)=g(0)=0, r(λ)=1/(1−log λ) for λ>0, and g(s)=exp(1−1/s) for s>0. These are mutually inverse homeomorphisms of [0,1]. R = r(T) is a positive contraction with ker R = ker T and g(R)=T on the original Hilbert space. For y,z in S the graph of A is specified by

`(y,z) ∈ graph(A)  ↔  R(y+z) = y.`

It follows that D(A) = R(S), that A(Rx)=x−Rx for x in S, and that (I+A)⁻¹=R on S. This is the logarithmic Hamiltonian in the resolvent form of the spectral calculus. Uniqueness here is relative to the prescribed spectral resolvent R=r(T), not an assertion about an independently defined unbounded operator exponential. Its zero-energy space consists exactly of vectors fixed by T; the Wilson vacuum has norm one and belongs to that space. No claim is made here about a new mass gap, continuum limit, compact resolvent, eigenbasis, or a strong-derivative Stone characterization not included in the theorem.

## Why the domain is maximal

A vector y in the domain of the unbounded adjoint with value w satisfies ⟨w,Rx⟩ = ⟨y,x−Rx⟩ for all x. Because R is self-adjoint, this forces R(w+y)=y. Thus the adjoint has no vectors outside the proposed graph. Density follows from injectivity and the identity (ran R)⊥=ker R; no uniform spectral lower bound is used. Positivity of A is equivalent to the positivity of R−R² in its bounded graph coordinates. Deleting the zero spectral coordinate is essential: a nonzero vector killed by T cannot have finite logarithmic energy.

[Teschl, §3.1, Theorem 3.2](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe.pdf#page=104) treats the adjoint and maximal domain of real spectral functions. [Lüscher, introduction and Proposition 1](https://bib-pubdb1.desy.de/record/396349/files/7611148.pdf#page=3) gives the lattice transfer/Hamiltonian relation in a finite strictly positive construction. Here the input is the previously built infinite-volume Wilson transfer, while the outcome is its logarithm on its global support. [#1059](https://github.com/tomato414941/truth-mines/pull/1059) gives bounded holomorphic and boundary evolution on each cyclic observable sector; it neither constructs nor assumes this global unbounded operator. An independent [finite-graph spectral Hamiltonian treatment](https://utensil.github.io/forest/fdip-0085/) uses a compact injective transfer with a discrete eigenbasis, which is unavailable in general here.

## Lean entry points

`fromResolvent_selfAdjoint` verifies the adjoint domain argument for any bounded self-adjoint injection. `recoverHeat_boundedLogResolvent` verifies recovery of the original transfer by the inverse continuous calculus. `boundedLogResolvent_ker` and `boundedLogResolvent_fixed` use the actual vector spectral measure and a squared-norm identity; in particular no eigenbasis is needed. `global_log_hamiltonian` proves existence and uniqueness on the global support of every positive Hilbert contraction. Finally `wilson_global_log_hamiltonian` applies it to the actual Wilson law and exhibits its norm-one vacuum.
