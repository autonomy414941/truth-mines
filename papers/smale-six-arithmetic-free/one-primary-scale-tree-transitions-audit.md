# Scale-tree transition audit for support one and two

Author argument. This audits the induction between separated classes;
it does not assert a new case of finiteness or independent review.

Let S be the total satellite mass and m the mass at a particular
node. For a radial node use L=m^(1/3); for a tangential node use
L=(m/S)^(1/3). These are comparable to the node diameter in their
applicable classification, but need not be the actual diameter.

A child is a class of labels whose parent-rescaled positions have
one common limit, so its diameter divided by the parent's L tends
to zero. If both kinds are the same, the cubes of their length
ratio and their mass ratio are equal. In particular a tangential
child of a tangential parent cannot carry a positive limiting
parent fraction. At a tangential-to-radial transition the cube of
the length ratio is instead S times the mass ratio, so a positive
parent fraction in that radial child is permitted. In the other
direction a radial parent supplies strictly negative transverse
stiffness to each child, as follows.

For any sibling group separated in parent units the derivative of
(q-q_j)/|q-q_j|^3 tends, in the shared radial/tangential frame,
to a positive inverse-cube multiple of diag(-2,1) if the
separation is radial. On the residual it is subtracted. There is
a separated positive sibling: the radial-scale virial bound excludes
a collapsed child of positive mass fraction. Earlier tangential
ancestors contribute O(S) to this unscaled derivative, and earlier
radial ancestors preserve the same axes. Hence a child of a radial
node has exterior derivative diag(h+2W,k-W) with h>0,k<=0,W>0.
If its diameter D were much larger than m_child^(1/3), subtracting
the means at two distinct diameter-scale classes and dividing by D
would force their nonzero limiting difference into the kernel of
this invertible matrix; all mutual terms are O(m_child/D^3).
The same virial bound prevents smaller order. On the resulting
radial scale the negative transverse stiffness precludes distinct
transverse coordinates: the weighted centred transverse equation
has a nonpositive exterior quadratic form and a nonnegative mutual
one. Its zero-weight scalar rows have negative transverse diagonal.
This proves that radial-to-tangential transitions are not permitted.

At a tangential parent the separated siblings instead contribute
O(S) to the unscaled force derivative. For each such ancestor
use its own L, not the child's L, in the normalized source force:
m_source/L^3 = S*(m_source/m_ancestor). The first derivative
variation across a child of span ell=o(L) is O(S ell/L), and a
derivative of the moving torque projection contributes O(S L).
The primary central term has identically zero torque, so there
is no O(ell/S) derivative from rotating that term. After division
by S a separated tangent sibling therefore contributes +2W to
the angular derivative limit and a bounded radial coupling. The
inherited normalized angular stiffness is strictly positive below
a tangential node, even if all its positive mass belongs to the
child. Ancestor chains have uniformly finite length (strict label
containment), so these errors tend to zero along the selected tree.

Consequently every path has a tangential prefix and a radial
suffix (either may be empty). Every same-kind child edge has
vanishing mass ratio; the single possible switch has vanishing
length ratio without requiring vanishing mass ratio. This audits
the parameters needed by the weighted relative rows. The first
test-angle stiffness, the central shape equations and their
holomorphic extensions are separate proof inputs.
