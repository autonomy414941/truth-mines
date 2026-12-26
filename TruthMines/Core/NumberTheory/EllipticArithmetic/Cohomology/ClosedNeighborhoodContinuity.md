# Closed subgroup continuity and p-Sylow cohomological dimension

**Primary source:** Neukirch–Schmidt–Wingberg, *Cohomology of Number Fields*,
second edition, Chapter I §5, Proposition 1.5.1
([printed pp. 45–46](https://www.mathi.uni-heidelberg.de/~schmidt/NSW2e/NSW2.3.pdf#page=59));
I §6, Proposition 1.6.10
([printed p. 70](https://www.mathi.uni-heidelberg.de/~schmidt/NSW2e/NSW2.3.pdf#page=84));
III §3, Proposition 3.3.5 (ordinary dimension, both cases) and Corollary 3.3.6
([printed p. 174](https://www.mathi.uni-heidelberg.de/~schmidt/NSW2e/NSW2.3.pdf#page=188)).

## The classical scope

For an arbitrary profinite G, closed subgroup H and a discrete
continuous G-module A, the canonical restriction maps identify every
native continuous cohomology group of H with the actual module direct
limit over the open overgroups of H, ordered by reverse inclusion.
This includes degree zero and arbitrary discrete coefficients over a
commutative ring. The forward map on an open overgroup class is
literally native restriction, including coefficient identity, not a
separately chosen equivalence. This is the closed-subgroup case of
NSW I.5.1.

It follows that if a native cohomology class restricts to zero on H,
then it already restricts to zero on some open overgroup of H. If all
open overgroups of H have index prime to p, then restriction is
injective on p-primary classes, even for coefficient modules not
themselves bounded p-torsion.

Finally every closed subgroup inherits the ordinary p-cohomological
dimension bound. If its index is prime to p, the bound is equivalent
to that of G; applying the genuine profinite Sylow theorem yields
ordinary p-cohomological dimension equality with any actual Sylow
p-subgroup, including the infinite-dimension case in the formulation
as equivalent upper bounds. In addition, every open subgroup has the
same ordinary dimension if the ambient group has finite ordinary
p-cohomological dimension,
even for indices divisible by p. There is no strict cohomological
dimension claim.

## Proof mechanism and reuse

The proof uses all the existing native tuple, homological direct-limit,
continuous Shapiro, corestriction, and p-cohomological dimension APIs.

1. For each open overgroup S of H, use the existing complex of
   S-equivariant locally constant functions on tuples in the SAME
   ambient group G. Changing S to a smaller overgroup forgets part of
   equivariance; it is literally a degreewise injective inclusion of
   the function submodules, and respects the real alternating
   differential. The target complex consists of H-equivariant
   functions on those same ambient tuples.
2. Every element of this target complex lies in an open-overgroup
   stage. Its underlying locally constant function factors through a
   finite ambient quotient by compactness. The discrete continuous
   coefficient action fixes the finitely many resulting values on some
   open normal subgroup. Refine to a common open normal W. The
   original H-equivariance then implies equivariance under the actual
   open subgroup given by the full preimage of the image of H in G/W.
   This is an exact statement on the native function submodules.
3. The established `directedHomologyEquiv` now applies directly to
   those injective compatible chain maps and their joint
   surjectivity. The actual Module.DirectLimit is carried to
   ambient H-equivariant tuple homology. The existing open-subgroup
   and closed-subgroup continuous-retract homotopy equivalences
   identify each stage and target with the actual subgroup tuple
   complex. The native continuous-cohomology comparison is exactly
   natural because evaluating the same function on nested subgroup
   tuples gives the same native restriction map. The resulting
   module direct-limit isomorphism is therefore canonical on all
   stages.
4. The direct limit's eventual-zero criterion yields the
   restriction-to-an-open-overgroup zero statement. For p-primary
   classes, the true corestriction–restriction relation over that
   open subgroup kills the class by its index. The add-order
   annihilator criterion and coprimality with the p-power already
   killing that class imply it was zero.
5. Prime-torsion reduction for ordinary p-cohomological dimension
   is already available. Thus prime-to-p index gives the
   reverse bound. For inheritance to any closed subgroup, use genuine
   closed continuous coinduction and the all-degree closed Shapiro
   isomorphism; prime-torsion coefficients give prime-torsion
   coinduced functions. No unproved comparison hypothesis remains:
   the actual normalized continuous retraction was constructed by
   the established closed Shapiro theorem.

6. For arbitrary open index, the established open-coinduced trace is
   surjective on coefficients: a preimage is supported on the identity
   coset. Its actual kernel is a discrete continuous primary-torsion
   subrepresentation. If the ambient bound is k+1 and the open subgroup
   bound is k, the exact sequence of this kernel, the genuine coinduced
   module and the original module shows vanishing in degree k+1, since
   the coinduced term vanishes by Shapiro and the next kernel group
   vanishes by the ambient bound. The existing prime-torsion dimension
   criterion gives the improved bound k. Starting from any finite
   ambient bound and iterating this argument proves the full ordinary
   open-index equality of NSW III.3.3.5(ii), with no coprimality assumption.

The final target is a classical complete ordinary-dimension section on
arbitrary closed subgroups, prime-to-p index, finite-dimensional open
index, and actual profinite Sylow subgroups.
