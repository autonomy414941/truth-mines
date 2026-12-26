# Cohomological dimension of a profinite extension

Neukirch, Schmidt and Wingberg, *Cohomology of Number Fields*, second
edition, III §3, Proposition 3.3.8 (printed p. 175), gives the inequality
for the ordinary (p)-cohomological dimension of a profinite extension
and the finite-dimensional equality under the stated finiteness
hypothesis. The actual group, closed normal subgroup, quotient group
and discrete (p)-primary representations are the existing Core types.

* `extensionDimensionLE` proves that the sum of two upper bounds is an
  upper bound for the extension. The spectral sequence is the genuine
  continuous Hochschild–Serre sequence.
* `topExtensionCohomologyIso` identifies the upper-right corner with
  the genuine abutment in the total top degree. The first-quadrant
  rectangle and convergence argument is given by the existing filtered
  spectral object, not an added spectral-sequence axiom.
* `hasPCohomologicalDimensionLE_iff_proP_constant` proves the
  single-degree constant-coefficient criterion for an actual pro-(p)
  group.
* `extensionDimensionExact` gives the finite-dimensional equality.
  Exact dimensions are expressed through all ordinary dimension
  bounds. The finiteness assumption is on the top constant-coefficient
  cohomology of every open subgroup of the kernel, as in the source.

For the lower bound, an open subgroup of the kernel detects its top
dimension. Realize this subgroup by intersection with an open subgroup
of the extension. Above a profinite (p)-Sylow subgroup of the
resulting quotient, the nonzero finite prime-torsion top kernel
cohomology has an equivariant quotient onto the constant prime-order
module. This follows from the fixed-point theorem on its actual
contragredient dual, without semisimplicity in characteristic (p).
Top cohomology takes this coefficient surjection to a surjection, and
the quotient's constant-coefficient top cohomology is nonzero. The
Hochschild–Serre top corner therefore detects the sum of the two
dimensions. Restriction of dimension bounds to closed subgroups
finishes the comparison.

The result is about ordinary (p)-cohomological dimension, not strict
or virtual cohomological dimension. No assertion of equality under
weaker finiteness hypotheses or with infinite dimensions is made.
