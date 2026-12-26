# Sylow theory for profinite groups

**Standard primary source:** Neukirch–Schmidt–Wingberg, *Cohomology of Number Fields*,
second edition, Chapter I §6, Definition 1.6.8 and Theorem 1.6.9 (printed p. 69,
[author-hosted text](https://www.mathi.uni-heidelberg.de/~schmidt/NSW2e/NSW2.3.pdf#page=83)).
See also L. Ribes, *Introduction to Profinite Groups*, Theorem 1.6.3
([text](https://math.uni.lu/wiese/galois/Ribes-1.pdf#page=13)).

## Complete classical theorem

For any compact Hausdorff zero-dimensional topological group G and
prime p:

* A profinite Sylow p-subgroup exists.
* Every closed pro-p subgroup is contained in one.
* Any two profinite Sylow p-subgroups are conjugate by an actual element of G.

These are the declarations `exists_profiniteSylow`,
`exists_profiniteSylow_containing`, and `profiniteSylow_conjugate`.
Neither a countability, separability, finite-generation, nor finite-order
hypothesis is present.

The definitions `IsProPGroup`, `IsProPSubgroup`, and
`IsProfiniteSylow` use actual subgroups, open normal subgroups,
Mathlib's quotient groups and ordinary finite p-groups / Sylow subgroups.
The ambient finite-image criterion is equivalent to the intrinsic
pro-p definition, `isProPSubgroup_iff_intrinsic`: the open normal
subgroups of the ambient group restrict to a neighborhood basis at one
in the subgroup. In particular the condition is not a restricted
finite quotient model. The precise standard characterization is
`isProfiniteSylow_iff_open_indices`: a closed pro-p subgroup is Sylow
if and only if all its open overgroups have index prime to p.
This is the supernatural-index prime-to-p condition of NSW 1.6.8,
expressed without introducing an alternate index type.
`isProfiniteSylow_iff_maximal` gives the equivalent maximal closed pro-p
subgroup formulation.

## Mathematical proof

For a fixed closed pro-p H and each actual finite quotient G/U, take the
finite, nonempty set of ordinary Sylow subgroups containing the image
of H. Surjective quotient transitions send Sylow subgroups to Sylow
subgroups and preserve this containment. The proof constructs a
compatible choice of Sylow subgroups by compactness of the product of
these finite discrete sets: for each refinement V, imposing all
transition identities from V gives a nonempty closed condition, and a
common refinement of V and W gives the directed intersection
condition. The actual subgroup P of G is the intersection of the
preimages of the chosen finite Sylow subgroups. A second compactness
argument shows that every element of every chosen finite Sylow
subgroup is in the image of P: for each compatible additional
stage, use the surjectivity of the ordinary quotient transition to
lift the fixed desired element, and intersect the resulting
nonempty closed conditions in G. Thus P is not just a subgroup
contained in the chosen inverse system; it realizes each finite
Sylow subgroup exactly.

For conjugacy, each finite quotient admits an actual conjugating
element by the ordinary finite Sylow theorem. Its preimage in G
gives a nonempty closed set of conjugating elements at that stage.
Common refinement makes those sets directed. Compactness produces
one ambient element satisfying every finite conjugation equation.
Closed subgroups are determined by their images in all open normal
quotients, by separating an external point from the closed subgroup
using an open normal neighborhood of one. This is the declaration
`closedSubgroup_eq_of_finite_images`, used to identify the actual
conjugated subgroup with the other Sylow subgroup.

The index characterization is proved in both directions: an open
overgroup contains an ambient open normal subgroup U, and its index
equals the corresponding finite quotient subgroup index. For a
profinite Sylow subgroup this index is prime to p by finite Sylow
theory. Conversely, apply the open-index assumption to the entire
preimage of its finite quotient image to get an ordinary Sylow
subgroup at each stage.

## Existing APIs and scope

Mathlib's ordinary finite Sylow theorem, finite p-groups, subgroup
maps, quotient groups and index arithmetic are used directly.
The existing native open-normal projections and transitions in
`ProfiniteCochainStages.lean` are used, as is the open-normal
neighborhood lemma for profinite groups. No competing finite quotient
or group type is introduced. The existing ordinary Sylow API alone
does not give existence and conjugacy of maximal closed pro-p
subgroups in arbitrary profinite groups. This module proves that
classical gap; it does not yet claim any cohomological-dimension
comparison.

## Intrinsic and ambient profiniteness

The intrinsic `IsProPGroup` predicate contains the four actual Mathlib
topological-group, compactness, Hausdorff and zero-dimensionality
properties, as well as the open-normal quotient test. In particular
merely having only p-group continuous quotients on a non-profinite
group is insufficient. Those quotients are finite by compactness and
openness. The two ambient subgroup predicates explicitly require the
same profiniteness classes as parameters. The intrinsic/ambient
equivalence constructs the inherited topology properties of a closed
subgroup rather than assuming that an arbitrary subgroup is profinite.
