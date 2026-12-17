# Weighted relative rows in the one-primary vertex charts

This is a local chart argument conditional on the scale trees and
regular coarse shapes in the one-positive-satellite vertex analysis.
It addresses the potentially singular angular normalization across
a tangential-to-radial transition. It does not re-prove existence or
exhaustiveness of the scale trees.

At each site, take Cartesian position increments about the weighted
centre of its node. Encode the child increments in units of the
node length R, with weighted mean zero, and eliminate one child
increment using a child whose normalized mass has a positive limit.
The normalized masses here are relative to the node, not to the
whole system. Thus this elimination never divides by a fraction
that tends to zero. Iterate this parameterization along the tree.
The physical parameters include the normalized mass fractions and
the child/parent length ratios; the latter tend to zero.

Use radial projection on the fixed limiting radial direction and
torque about the primary as the two equation rows. A node mean uses
weights normalized by that node's mass. Every internal pair then
cancels exactly in its projected force and its torque, because the
mutual forces are opposite and parallel to the displacement. The
child mean minus the parent mean gives relative rows; one redundant
row in each component can be dropped using the positive pivot
fraction. For actual positive parameters every physical solution
satisfies the selected equations.

Here is the factorization for a pair whose least common ancestor
has length L. Its displacement is L times a holomorphic vector
with nonzero limiting squared norm, so its force and torque carry
source mass times L^(-2) times a holomorphic coefficient. For an
exterior source of a node of length R, all targets in that node use
the same signed distance branch and lie on the same positional
chart. Subtraction of evaluation at the node centre makes the
coefficient divisible by R/L: write the target displacement from
the centre as R times a holomorphic vector and integrate the
derivative of the L-normalized coefficient along that displacement.
The torque projection also depends on the target position; its
difference has the same factor, since it is affine in the target.
The mean subtraction removes the common evaluation identically,
and the remaining coefficient after dividing by R is therefore
source mass times L^(-3). For interactions between distinct
children of the node itself one takes L=R, and no extra
Taylor subtraction is needed. In both cases intra-child terms
cancel before taking the corresponding mean.

Consequently at a radial node the row factors are bounded
fractions of ancestor mass, multiplied by S if the ancestor is
tangential. At a tangential node all its ancestors at the same
site are tangential, so the extra division of its torque row by
S cancels that factor at every contributing scale. Distinct
original sites are separated and their sources have masses O(S);
the primary central force has identically zero torque. The
primary-acceleration term is common before taking torque and has
the factor S. On a radial child of a tangential parent there is
no extra division by S in the child: the ancestor coefficient
then tends to zero. This holds even if the radial child's
fraction relative to its parent tends to a positive number.
The other small factor in that transition is the length ratio,
which equals S^(1/3) times the cube root of the child fraction.
The argument does not replace any actual position by its limit
before factoring these rows.

At a parent row, the same factorization places every change
due to a descendant shape behind at least one child/parent
length ratio. The denominator of a separated pair is nonzero in
parent units, and a pair internal to a child cancels before
this statement is used. Thus parent limiting rows do not depend
on descendant shapes, while descendant limiting rows may depend
on ancestral positions. At a tangential node the limiting
radial row is independent of the angular deviations, since the
mutual field there carries the factor S and the central radial
stiffness is purely radial. Order this row before the angular
row. Together these observations give the required triangular
direction of the limiting blocks under the previous regularity
hypotheses. Uniform isolation then follows by the finite-ball
argument, once a given limiting site and its actual coarse
shapes have been justified.

Remaining audit: derive every scale tree and regular coarse
shape from the physical sequences (particularly the asserted
nonzero inherited angular derivative); check the global
compactness and the analogous estimates on other normalized
weight faces. Nothing here treats exceptional fibres in the
positive mass interior, or supplies a machine-checked boundary
theorem.
