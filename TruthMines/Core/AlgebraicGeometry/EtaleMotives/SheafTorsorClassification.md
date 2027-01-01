# Abelian sheaf torsor classification

## Source and scope

[Stacks Project, Cohomology on Sites, Lemma 21.4.3 (03AJ)](https://stacks.math.columbia.edu/tag/03AJ)
identifies isomorphism classes of torsors under an abelian sheaf with its degree-one cohomology.

The implementation uses the native category of sheaves of abelian groups and its Ext-defined
cohomology. The carrier is a genuine sheaf of sets; local inhabitedness is the covering-sieve
condition. Simply transitive actions and equivariant isomorphisms are defined on actual sections
and commute with every restriction. Torsors need not be objectwise inhabited.

## Main interfaces

* `AdditiveSheafTorsor.isoClassEquivH1` is the canonical bijection with cohomology.
* `AdditiveSheafTorsor.equivariantIso_iff_class` identifies the exact equivalence relation.
* `AdditiveSheafTorsor.classH_surjective` constructs a torsor for every class.
* `AdditiveSheafTorsor.classH_eq_zero_iff_section` characterizes a global section.
* `AdditiveSheafTorsor.classH_natural` gives the comparison along a coefficient morphism and
  a compatible map of torsors.

The class is obtained from the existing free-abelian augmentation in `CechExt` and the difference
cocycle. Injectivity is proved by comparing the two classes on the product of local choices
and gluing the resulting local equivariant translations. Surjectivity uses an injective
embedding of the coefficient sheaf, the connecting map of its actual short exact sequence,
and the sheaf of lifts of a section of the cokernel.

No Picard-group description, descent comparison for modules, or higher-degree classification
is asserted.
