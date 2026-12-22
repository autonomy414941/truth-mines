# Nondegenerate horizon–axis junctions

This package formalizes the local Ernst corner estimates used by
[Chruściel–Costa, §6.5.1, (6.37)–(6.42)](https://homepage.univie.ac.at/piotr.chrusciel/papers/bourguignon/ChruscielCostaIII.pdf#page=47)
on a regular adapted local slice. It proves the estimates from the local
geometric normal form and the defining Weyl and twist differential equations.
It does not construct that slice or Weyl chart.

## Main geometric statement

`IntrinsicRodCorner.intrinsic_ernst_corner_estimates` uses the native smooth
metric and compatible torsion-free connection, two commuting intrinsic
Killing fields, an oriented tangent frame, and the actual induced horizontal
metric. The axial and corotating Killing fields are respectively (u A) and
(v B) in the regular quadrant. The meridional metric has a mixed component
(uv,q_{AH}), with continuous regular coefficients. The hypotheses include
the Weyl area-radius/height Hodge conjugacy and the genuine twist differential.

If (ho) is the square root of the negative Killing Gram determinant and
(z) the centered, oriented Weyl height, let
(s=sqrt{ho^2+z^2}-z). There are positive constants (l,L) and a
nonnegative (C) such that throughout the small quadrant,
(lsle g(eta,eta)le Ls) and (|U-U_{m axis}|le Cs).
The axis value is constant, and the estimates are uniform even for approaches
which lie arbitrarily close to one edge.

The Gram determinant gives (ho=uvkappa). The two Hodge equations imply
positive upper and lower bounds on (-z_u/u) and (z_v/v), including their
regular limits. Integrating them gives quadratic sector bounds for (z).
For (r_{mathrm W}=sqrt{ho^2+z^2}), we use
[
(t-(r_{mathrm W}-z))(t+r_{mathrm W}+z)=t^2+2zt-ho^2
]
with (t) a constant multiple of (u^2); this gives a uniform comparison
of (s) with (u^2). The norm has its squared axial factor from the actual
metric. The twist is computed using the metric volume in the oriented frame
and the raised exterior derivative of the metric dual of (eta).
Its contraction is linear in the axial vector, giving a quadratic error by
one-variable integration.

## Downstream use

1. `IntrinsicRodCorner.exists_prolate_endpoint_bounds` transports the
   geometric theorem to the prolate description with the same area radius
   and centered Weyl height.
2. `matchedRod_localScale_on_endpoint` combines two such geometric estimates
   with a common normalized axis twist. This supplies the endpoint part of
   the exact `MatchedRodData.localScale` input of
   `vacuum_weyl_prolate_boundary_unique`.
   For a positive half-length (c), the two endpoint scales are
   ((r+c)(1-y)) and ((r+c)(1+y)), hence comparable to (1-y^2) in
   their respective half-strips below a finite radial cutoff.

The statement is local and nondegenerate. Global Weyl coordinates, matching
axis values and rod positions, infinity estimates, the remaining axis and
horizon cover, and the degenerate puncture are not established here.
The related integrability and moduli-space construction of
[Lucietti–Tomlinson](https://arxiv.org/abs/2008.12761) is a different classical
route, not claimed here. This is not a proof of global Kerr uniqueness or a
claim of priority for the mathematical estimates.
