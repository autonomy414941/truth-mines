# Proposed axial plaquette coordinates on the periodic torus

**Early-feedback design, not a completed or formalized theorem.** This
scope is for the compact-group Haar coordinate chapter of a planned
periodic-lattice integral bound. It does not claim a new result.

## Mathematical target

Let (L_ige 2), (i=0,ldots,3), and let (c=prod_iL_i).
Use the existing `Site4D L`, `Link4D L`, `Plaquette4D L`,
`maximalAxialCombTree L` and `ChordLinkSub`. The tree has (c-1)
links. Denote its complement by (C), and remove from (C) the four
links joining the last site on each coordinate axis to the origin.
Call the remaining set (S), so (|C|=3c+1) and (|S|=3c-3).
All links refer to the original positive orientations; there is no
unoriented-edge identification on side length two.

Construct an injection (P:S	omathrm{Plaquette4D}(L)) and an order
on (S) with:

* each (P(e)) uses the link (e) exactly once, in either direction;
* every other link in (P(e)) is a tree link, a residual axis link,
  or an element of (S) strictly below (e).

For an arbitrary compact Hausdorff second-countable topological group
(G), with its normalized Borel Haar probability (mu), let
(H(U,p)) be the actual signed plaquette word evaluated by Mathlib's
`FreeGroup.lift U`. Use the existing `WilsonLoopEquation.plaquetteWord`
and the four native `WilsonGradient.plaquetteEdge` slots.

The substantive construction is a **Haar-preserving homeomorphism** on
the original configuration space (G^{E}), (E=mathrm{Link4D}(L)):
[
   Phi(U)_e=egin{cases}H(U,P(e))&ein S,\\ U_e&e
otin S.end{cases}
]
The same construction on the original chord space, setting the existing
comb-tree coordinates to the group unit before evaluating (H), gives a
Haar-preserving homeomorphism (G^C	o G^C). Its selected coordinates
are the actual plaquette values and its four remaining coordinates are
the original axis links. Consequently the selected plaquette values
are jointly independent, each Haar-distributed, under product Haar in
either space. This is stronger than a cardinality or rank statement.
In particular for measurable (f_p:G	o[0,1]),
[
 \int\prod_p f_p(H(U,p))\,d\mu^E(U)
 \le\prod_{e\in S}\int f_{P(e)}\,d\mu .
]
The same inequality holds on the comb-tree slice. In the constant-weight
case the right hand side is ((\int f\,d\mu)^{3c-3}).

The support lemma uses the existing ranked comb tree, not a second
tree definition. The coordinate ordering gives priority to the largest
active coordinate, then a wrapping link, then the sum of coordinate
representatives. A transverse link is paired with the face one step
back in the largest active direction. A non-residual axial wrap link is
paired with the face one step back in the largest nonzero coordinate of
its target. The other three links are tree, residual, or strictly
lower in this order. Positive side lengths at least two ensure four
distinct boundary links. The strict order proves injectivity of (P).

For the measure theorem, split the finite product at one coordinate
using Mathlib's `MeasurableEquiv.piEquivPiSubtypeProd` and its product
measure identity. For fixed remaining coordinates, replacing (u_e)
by (a u_e^{\pm1} b) preserves Haar by left and right multiplication and
inversion, and is a continuous bijection with explicit inverse.
The finite compositions in decreasing priority actually produce
(Phi) because previously changed coordinates do not occur in any
later substituted word. The inverse is obtained by reversing this
composition. The product-measure assertion therefore proves actual
independence, including the residual coordinates, rather than assuming
independence in a definition.

For the denominator of the subsequent integral estimate, the
ordinary maximal-tree Fubini reduction is already available for
`SUN` in `TreeGaugeFixing.lean` and `BlockAxialGauge/ChordLaw.lean`.
For a general compact group, its short supporting reduction needs
only the *existence*, for each fixed tree assignment, of a gauge
normalizing that assignment, by the existing ranked forest's
in-degree/rank theorem and the generic `CompactGraph.edgeAction`.
Then on that slice use product Haar left/right invariance. Do not
add a parallel public path solver or repeat the existing specialized
Wilson measure theory.

## Standard construction, sources, and scope comparison

* T. DeGrand and C. DeTar, *Lattice Methods for Quantum Chromodynamics*,
  World Scientific (2006), section 5.3.1 (maximal-tree gauge), pp. 90–91:
  the standard group-valued maximal-tree gauge and Haar change of
  coordinates; the periodic wrapping degrees must be retained.
* S. Chatterjee, *The leading term of the Yang–Mills free energy*,
  J. Funct. Anal. 271 (2016), 2944–3005,
  arXiv:1602.01222v6, section 9, Proposition 9.2 through Corollary 9.4:
  axial normalization and Haar coordinates for the free box.
* P. A. Faria da Veiga and M. O'Carroll, *On Yang-Mills Stability Bounds
  and Plaquette Field Generating Function*, arXiv:2205.07376v2,
  Theorem 1 and section VI.2: successive link Haar integrations after
  axial/temporal gauge fixing. Their periodic treatment does not
  assert this exact residual-four-coordinate construction.
* For the exact periodic elimination order, the public Apache-2.0
  formalization `yang-mills-group/OpenAI-YM-20261028` at
  `3456e5e75cf8d4cd558955a5c7638fba2d68f464`, 
  `YM/Next/RANK/Axial.lean`, especially `exists_face` and
  `charged_integral` (lines 161, 347 in this revision), is mathematical
  prior art. It is consulted as an external proof, not copied,
  incorporated, or relicensed. The new proof is independent and uses
  the existing TruthMines/Mathlib coordinate and word types. The exact
  periodic count is not attributed to the free-box textbook proof.

Existing `TreeGaugeFixing.lean` proves the true comb-tree count and
ranked forest Haar reduction specialized to `SUN N`; the
`BlockAxialGauge` subtree includes its true chord law and a generic
equivariant gauge-orbit product homeomorphism. Neither gives the
actual periodic plaquette-versus-axis coordinate map above.
`PlaquetteIncidence` and `WilsonLoopEquation/Words` already provide the
true four-slot words. Mathlib supplies product measures, group
multiplication/inversion invariance, and split-coordinate equivalences.
The additive shear in `UnipotentCoordinates` is not the
noncommutative word-coordinate map. No new copy of these primitives is
intended.

The ultimate separately planned bound uses genuine compact Lie local
metric charts and actual normalized Haar small-ball estimates, not an
assumed power bound. A pointwise *lower* bound on the nonnegative
denominator integrand over a small chord product is essential; an
upper bound by one alone is insufficient. Combining the integral
bounds then yields the exact residual (g^{-4\dim G}) and a
volume-exponential factor with constants independent of lattice size.
This design does not yet claim those subsequent analytic theorems.

Early feedback requested: does the full periodic plaquette-and-axis
coordinate construction (both actual measure-preserving homeomorphisms
and their independent Haar laws) meet the standalone Foundation
construction criterion, with the standard maximal-tree/axial gauge
sources above and explicit separate prior art for the periodic
refinement? Are there still overlapping native definitions/theorems
that should be reused instead? If only the full analytic integral
theorem with genuine local Haar bounds qualifies, please state this
before extensive implementation. No rank-only or count-only PR is
planned.
