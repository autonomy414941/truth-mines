# When do two Wilson laws describe the same observable Hilbert theory?

Consider two genuine even-periodic infinite-volume Wilson limits on the same
gauge lattice. Their couplings and full laws need not be equal. The input to
the [proved identification theorem](ObservableUniqueness.lean) is the
equality of directly measured product integrals of arbitrary continuous,
gauge-invariant spatial slice fields at consecutive times 1 through n. This
includes arbitrary strings with gaps, since an identity field fills each
unoccupied lattice time.

What is observable from these data is a particular closed sector in each of
the two original physical Hilbert spaces. The theorem proves that there is one and only one
unitary between the sectors taking vacuum to vacuum, intertwining their actual
transfers and the orthogonal compressions of **all original slice fields**.
It does not assume the vacuum is cyclic for the full space, nor that the
transfer is injective there. Indeed, adding an invisible orthogonal
direct summand does not change any vacuum coefficient. The compressed fields
are identified as bounded operators; their compression is not assumed to
preserve multiplication.

**Why sandwich the fields?** Write T for the transfer and π(f) for a time-zero
field. The letters T and Tπ(f)T are closed under adjoint, and every vacuum
moment in these letters is an actual consecutive-time experiment. Hence the
inner product of two arbitrary word vectors is measured: reverse the first
word and adjoint all its letters. The existing [closed-span Gram
isometry](../../../Core/OperatorTheory/OsterwalderSchrader/CyclicGram.lean)
identifies the resulting observable sectors without another Hilbert completion.

A comparison merely intertwining Tπ(f)T would be weaker than recovering the
field. Each nonempty word has an outer T, and Ω=TΩ. Self-adjointness places
their whole closed span in (ker T)⊥. On this reducing sector T is injective
with dense range. The two closed spans are equal: each regularized word expands to an actual consecutive-time word. Conversely, the closed regularized sector is invariant under Tπ(f) on the dense restricted transfer range because Tπ(f)T is one of its letters. Continuity extends this invariance to the entire sector, so it contains every actual sampled word. This equality is part of the physical theorem for each of the two laws.

Intertwining the sandwiched fields therefore recovers the
raw compressions by cancellation and continuity, without assuming a bounded
inverse. The sign of the coupling is not used by this identification.

The classical sources are [Wightman (1956), pp. 864–865,
Eqs. (24)–(25)](https://doi.org/10.1103/PhysRev.101.860) for the word Gram
identification and [GNS uniqueness, Proposition 8.7 and Theorem
8.8](https://www.ltcc.ac.uk/media/london-taught-course-centre/documents/C-Star-Algebras-Notes-5.pdf#page=2)
for cyclic unitary equivalence. The statement here concerns bounded observables
on a time lattice, not relativistic Wightman distributions, a continuum limit,
vacuum uniqueness within one law, or a mass gap. It is independent of the
analytic interpolation in [#1078](https://github.com/tomato414941/truth-mines/pull/1078);
the [original field representation](TimeZeroReconstruction.lean)
supplies the exact bridge to the raw Wilson measure data. The result applies
to every pair of real couplings, not just the ferromagnetic case.
