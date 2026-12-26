# The open-subgroup criterion for p-cohomological dimension

The native continuous-cohomology version of the classical dimension
criterion. See Neukirch–Schmidt–Wingberg, *Cohomology of Number Fields*,
second edition, [(3.3.2), (3.3.5)–(3.3.6)](https://www.mathi.uni-heidelberg.de/~schmidt/NSW2e/NSW2.3.pdf#page=187);
Gille–Szamuely, *Central Simple Algebras and Galois Cohomology*, first
edition, [Lemma 6.1.4, Proposition 6.1.5 and Lemma 6.1.6](https://www.math.ens.psl.eu/~benoist/refs/Gille-Szamuely.pdf#page=152);
and Ribes, *Introduction to Profinite Groups and Galois Cohomology*,
[Chapter IV, Proposition 1.5 and Proposition 2.1](https://www.tau.ac.il/~haran/Teaching/ProfiniteGroups/ribes.pdf#page=105).

The main definition `HasPCohomologicalDimensionLE p G n` is the standard
upper-bound condition on all discrete p-primary torsion modules:
their actual native continuous cohomology in each degree greater than n
is trivial. There is no finiteness or uniform exponent restriction on
the coefficients.

The main theorem `hasPCohomologicalDimensionLE_iff_openSubgroups`
says that this condition is equivalent to vanishing in the single degree
n+1 with trivial coefficients Z/p on every open subgroup, for every
prime p and every natural number n. The proof in fact works for compact
Hausdorff topological groups, in particular for all profinite groups in
the universe of the native discrete cohomology interface.

## Finite action and prime-order factors

`CohomologicalDimensionFinite.lean` uses the actual finite image of
the action on a finite coefficient module, not an ambient automorphism
group. Continuity of the finite action follows from the simultaneous
local constancy of its finitely many vector evaluations. The preimage
of a p-Sylow subgroup is open and its index is prime to p.

On this subgroup the coefficient module is inflated from a finite
p-group. The orbit-counting congruence provides a nonzero fixed vector
when the coefficient module is nonzero and killed by p. Its Z/p-line
is a genuine invariant submodule with trivial action. The actual short
exact sequence with the quotient has a strictly smaller quotient
cardinality; strong induction and the native long exact sequence
give the desired vanishing after restriction.

The native continuous corestriction–restriction relation identifies
their composite with multiplication by the index. Cohomology is killed
by the coefficient annihilator, as shown directly on the homogeneous
tuple complex and its homology. Thus
`continuousRestriction_injective_of_coprime` proves restriction
injective whenever the index is coprime to the annihilator. The finite
coefficient reduction follows in the original group, in every
positive degree.

## From finite modules to arbitrary primary torsion

In a discrete module killed by p, a continuous homogeneous cocycle
has finite image by compactness. The union of its finitely many
coefficient-value orbits is also finite and stable, and its span is
a finite stable submodule. Explicit finite linear combinations over
Z/p prove its finiteness. The cocycle lifts into the actual
subrepresentation and its vanishing there gives a boundary in the
original coefficient module. This is `primeTorsion_vanish_of_finite`.

`PrimaryTorsionVanishing.lean` generalizes the previously formalized
characteristic-p Artin–Schreier devissage to any compact Hausdorff
group and any fixed positive degree. Multiplication exact sequences
give vanishing for coefficients killed by p^r, then the finite image
of a continuous cocycle places it in a bounded-exponent torsion
subrepresentation. The existing Artin–Schreier statements use this
same generalized proof rather than duplicating it.

## Dimension shifting and equivalence

`CohomologicalDimension.lean` embeds the original coefficient
representation in the actual first coinduced term of the native
continuous resolution. Both the coinduced module and its quotient
are discrete continuous representations killed by p. The existing
coinduced acyclicity and the long exact sequence give a dimension
shift to the next degree. Induction, followed by the primary-torsion
devissage, gives every higher degree.

Conversely, the genuine open-subgroup coinduced module of constant
Z/p coefficients is itself a discrete module killed by p. The
actual native Shapiro isomorphism therefore gives the tested
vanishing on each open subgroup from the original dimension bound.

This theorem does not use a formal premise asserting that a group
has some specified cohomology dimension, nor any finiteness or
triviality hypothesis on general higher cohomology beyond the
explicit single-degree tests in the criterion.
