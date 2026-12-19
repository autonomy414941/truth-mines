# Weak exterior depth audit: final-triangle repair

This is author checking, not independent review of the
codimension-two argument. It checks a local proof used by the
sourced opposite-pair triangle and sourced K4+A3. It does not
formalize the depth-path or strongest-pole classifications.

## A distinction between primary and refined classes

For a composite valuation with the curve order first, a
primary strict inequality remains strict after refining. But
from v_0(z_j-z_origin)=ell one cannot infer that these labels
are separated into different fine subclasses at every full
depth with primary value ell: the secondary coordinates can
make the full value larger than that of another edge. The
previous prose closing the final exterior triangle invited
that invalid inference. Reorderings of the exterior mass
basis are not a justification for such an inference.

This issue does not remove the preceding missing-depth bound:
at a specified *full* depth the sum over an exterior-only
fine subclass uses exactly the exterior rows. If at most one
fine subclass of that coarse class contains omitted labels,
its selected-edge sum follows by antisymmetry. If two missing
subclasses can lie in a common coarse class, the only possibly
exceptional full depth is their actual full depth of separation
(for the source-to-origin pair of these two models). Primary
strict separation of all other core rows is sufficient for
that statement. No equality of first coordinates is used to
deduce full separation.

## Replacing the defective step

After the earlier force and depth reductions, a maximal weak
exterior support, if nonempty, is a path with its two possible
exceptional depth vertices as endpoints. Here is what is used
from Liu--Liu, section 3.3, Lemma 4 (primary source:
https://arxiv.org/html/2612.21783v1#S3.SS3): project through
the least exterior mass-coordinate label on a proposed simple
cycle. Its two consecutive opposite occurrences have equal
projected depths in both columns, since the alternating
intervening path contains no occurrence of that label.
The third side is exterior because each exterior label has
at most one possible selected core neighbour. It consequently
belongs to the maximum comparison set. The projected mass of
that third side is zero while that of either selected incident
edge is positive. This gives the ultrametric contradiction.
The free-mass parity argument excludes an auxiliary in a
cycle as usual. This proves the forest step conditional on
the stated geometry of the maximum comparison set.

The fixed exterior A_i identities, with their factor 1/2
on an auxiliary residue, exclude auxiliary edges on the path:
in a common normalization the ordinary edge coefficients
are ±1, so twice their sum cannot equal either ±1.
For the last actual triangle P,Q,X (X is a core anchor)
we instead use the path itself. Its coefficients satisfy
u_PX=u_QX=-u_PQ!=0, so PQ is the middle path edge.
Project through the earlier of P,Q in the chosen order of
the free masses, say P. The two consecutive path edges PX
and PQ share one depth in the full graph. Their projected
depth sums are equal, because both selected weights tie and
the only projected mass contribution in each is that of P.
Therefore their depths agree also in the other coordinate.
The ultrametric bounds on QX are now at least the two
equal projected depths, but QX has projected mass zero.
This gives strict dominance over the stated weak-exterior
maximum, a contradiction. It does not require either full
fine subclass of P to omit the origin. Any ordering of the
free mass coordinates works.

The arithmetic at this endpoint was checked with Lean in
WeakExteriorTriangle.lean: nonzero cross residue forces the
two anchors not to be adjacent, the half-weight parity, and
the projected third-side contradiction over a linearly
ordered abelian group. The Lean lemma explicitly uses the
minimum lower bounds supplied by the ultrametric and equality
of one projected depth plus the sums. This is verification
of the endpoint arithmetic only. In particular the
exceptional-depth geometry and the much longer pure-triangle
secondary analysis are not thereby machine-checked.

## Remaining high-risk checks

- The pure ordinary triangle's partial-contact analysis
  (in particular aligned and threshold cases near the end
  of interior-triangle-divisor-closure.md) is independent
  of this endpoint repair.
- The O3+A3 branch with three exceptional depths ends in a
  genuine subleading coefficient contradiction at s=gamma/4;
  its finite enumeration checks necessary trees, not
  the replacement of each geometric force row by its
  first two coefficients.
- The finite-field witnesses must all preserve their
  stated outer polynomial degrees and justified collision
  divisions. A replay is evidence of archiving and internal
  arithmetic consistency, not an independent check of
  the supplied polynomial models.
