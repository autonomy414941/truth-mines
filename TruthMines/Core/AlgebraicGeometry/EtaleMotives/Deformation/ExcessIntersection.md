# Excess intersection on integral Chow groups

Import `TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.ExcessIntersection`.
The namespace is `TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation.ChangeAmbient`.

Let a closed immersion into X be cut out by the ideal I, locally generated
by a regular sequence of length n+k. Suppose its scheme-theoretic inverse
image in Y under f is a regular closed immersion of codimension n. For
*any* further map g from a separated finite-type scheme Z over a field,
the two tested immersions have the same scheme-theoretic centre W in Z.
Neither g nor f is required to be flat; the centre in Z need not be
regular. All statements use integral Chow groups.

Write Q for the kernel of the surjection from the pulled-back conormal
module of I to the conormal module of its inverse image in Y, pulled
further to W. Then `excessIntersection` says that on every class in
CH_(p+n)(Z), the Gysin map for I tested along g followed by f equals
the Gysin map for the inverse image tested along g, followed by the
operation (-1)^k c_k(Q). Both sides take values in CH_(p-k)(W).
The sign expresses the top Chern class of the excess normal quotient
in the convention V(M) = Spec Sym M: Q is its *dual*. This does not
require a chosen splitting, an independently supplied kernel rank or an
assumption identifying the normal cones. In particular there is no
regularity assumption on the common centre in the final test.

The kernel is finite locally free of rank k by an invertible minor, and
the conormal exact sequence remains exact under arbitrary additional
pullback because it is locally split. The degree-one initial form gives
the comparison of the true normal cones. Their two closed pushes factor
through the same specialization on the final test. Applying the subbundle
direct-image formula, then the injectivity of vector-bundle flat pullback,
proves the equality of classes on W itself.

Source: William Fulton, [*Intersection Theory*, 2nd ed.](https://doi.org/10.1007/978-1-4612-1700-8),
§6.3, Theorem 6.3 (excess intersection formula).

Two concrete normalizations are available without unfolding the graded
comparison: `excessIntersection_sameCodimension` identifies both Gysin
maps with no cast in the result, and `excessIntersection_line` expresses
the excess-one action as the negative Cartier cap for the actual
conormal kernel line.
