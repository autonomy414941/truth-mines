# Nondegenerate horizon–axis junctions

This package formalizes the local Ernst estimates of
[Chruściel–Costa, §6.5.1, (6.37)–(6.42)](https://homepage.univie.ac.at/piotr.chrusciel/papers/bourguignon/ChruscielCostaIII.pdf#page=47)
from a supplied regular adapted local slice. It uses the ordinary metric,
Killing Gram determinant, Weyl Hodge conjugacy, and metric-dual exterior
derivative. It does not construct regular adapted coordinates from a general
horizon or prove the relation between every such coordinate presentation and
the isothermal charts used in the reference.

## Main geometric statement

`IntrinsicRodCorner.intrinsic_ernst_corner_estimates` applies to the native
smooth metric and compatible torsion-free connection, two commuting intrinsic
Killing fields, and a horizontal slice with its metric induced from spacetime.
The axial and corotating generators have the regular factors $u A$ and $v B$.
The mixed meridional metric coefficient has the reflected form $uvq_{uv}$.
The fields' factorizations and the Hodge and twist equations supply the
inequalities. The connection and Killing conditions, induced metric, and
horizontal slice specify the geometric input rather than assuming those
inequalities.

Given the Weyl radius $\rho=\sqrt{-\det G}$ for the Killing Gram matrix $G$
and the centered, oriented Weyl height $z$, let
$S=\sqrt{\rho^2+z^2}-z$. There exist $l,L>0$ and $C\geq0$ such that
throughout a sufficiently small open quadrant,
$lS\leq g(\eta,\eta)\leq LS$ and $|U-U_{\mathrm{axis}}|\leq CS$.
The axis value is constant. The estimates are uniform even for approaches
arbitrarily close to one edge.

The Gram determinant gives $\rho=uv\kappa$. The two Hodge equations for the
actual derivatives of this radius give positive upper and lower bounds on
$-z_u/u$ and $z_v/v$, including their regular limits. Integrating gives
quadratic sector bounds for $z$. For $r_{\mathrm W}=\sqrt{\rho^2+z^2}$, the
identity
$$
(t-(r_{\mathrm W}-z))(t+r_{\mathrm W}+z)=t^2+2zt-\rho^2
$$
with $t$ a constant multiple of $u^2$ gives a uniform comparison of $S$ with
$u^2$. The norm has its squared axial factor from the actual metric. The
twist uses the metric volume and the raised exterior derivative of
$\eta^\flat$, reusing the existing `ChartMetricGram.gram`. The contraction
is linear in the axial vector, which gives the quadratic error by integration.

The in-tree Minkowski example realizes the entire corner input at the
intersection of the rotation axis and a boost horizon. It uses the existing
constant Lorentzian metric and the existing atlas reference connection,
which here equals the ordinary Fréchet derivative. The rotation and boost
fields have a time-zero horizontal slice. Its Weyl functions are
$\rho=uv$, $z=(v^2-u^2)/2$, and its genuine twist is zero. This is a
satisfiability check, not a substitute for the general local estimate.

## Downstream use and limits

1. `IntrinsicRodCorner.exists_prolate_endpoint_bounds` converts the estimates
   to the prolate coordinates with the same radius and centered height.
2. `matchedRod_localScale_on_endpoint` combines a pair of corner estimates
   with a common normalized twist constant, supplying an endpoint bound
   of the shape needed by `MatchedRodData.localScale`. At positive rod
   half-length $c$, the two endpoint scales are $(r+c)(1-y)$ and
   $(r+c)(1+y)$. Each is comparable to $1-y^2$ in its corresponding
   half-strip below a finite radial cutoff.

These are endpoint contributions, not a complete invocation of
`vacuum_weyl_prolate_boundary_unique`. A caller still needs to identify its
chart twist with the intrinsic twist, assemble the remaining axis and horizon
cover, match rod and axis data, and handle infinity. The degenerate puncture
and the global Weyl chart are outside the theorem. The related integrability
and moduli-space construction of [Lucietti–Tomlinson](https://arxiv.org/abs/2008.12761)
is a different classical route. This is not a proof of global Kerr uniqueness
or a claim of priority for the mathematical estimates.
