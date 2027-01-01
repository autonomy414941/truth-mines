# Proposed triangular free-generator and Haar coordinate construction

**Early feedback only.** This is a revised mathematical scope after
review `20270101T072706Z-1f375d984e5f). No Lean theorem, new result,
or completed implementation is claimed.

## Canonical source and exact general construction

T. Lévy, *Two-dimensional Markovian holonomy fields*,
Astérisque 329 (2010), arXiv:0804.2230v1, §2.4, Proposition 2.4.2
(printed p. 80), Proposition 2.4.6 (p. 82), and Corollary 2.4.9
(pp. 85–86), constructs a tame free-generator system for the
group of reduced loops of a graph on a compact surface.
In the proof of Corollary 2.4.9, equation (33) and descending
induction replace dual-tree lassos by facial generators, retaining
a free basis and the joint independent uniform law. We propose
to formalize the **underlying triangular change of free generators
and their representation coordinates** in that proof. This is
not the full surface tame-generator theorem with its genus,
boundary constraints and refinement compatibility, nor a claim
to have proved the full Nielsen generator theorem for Aut(F_n).

Here is the exact algebraic and measure-theoretic construction.
Let I be any finite index type, S ⊆ I, h : I → ℕ, and
F := Mathlib's `FreeGroup I`. For each e ∈ S, let
A_e, B_e be finite signed words on I and let ε_e ∈ {+1,−1}.
Every letter of A_e and B_e must belong to I \ S or have
strictly smaller h than e. Put

    W_e = A_e · [e^ε_e] · B_e    if e ∈ S,
    W_e = [e]                    otherwise.

Words are the existing signed lists `List (I × Bool)`.
There is no separate free-group or path quotient. Let the
homomorphism σ be `FreeGroup.lift (fun e => FreeGroup.mk (W e))`.
The construction must prove the actual theorem:

1. σ is an automorphism of F, hence gives a native
   `FreeGroup I ≃* FreeGroup I` with the declared image
   of each generator. In particular the entire family
   (W_e) is a free basis, as witnessed by the actual universal
   extension property or the inverse homomorphism, not by a
   formal rank computation.
2. For every compact Hausdorff second-countable topological group G
   with normalized Borel Haar μ, its action on representation
   coordinates G^I is the actual homeomorphism
   `U ↦ fun e => (FreeGroup.lift U) (σ (FreeGroup.of e))`
   and preserves `Measure.pi (fun _ : I => μ)`.
   Its inverse is evaluation along σ⁻¹. Consequently all new
   generator values, including the retained coordinates in I \ S,
   are jointly independent with law μ.
3. Prove the corresponding relative construction for any subset
   T of I \ S held at any fixed assignment. The simultaneous
   substitution acts on G^(I \ T) with its own product Haar,
   including any exterior coordinates not fixed. This is a separate theorem on the actual smaller
   probability space, not conditioning a full-space measure
   identity on a potentially null subset.

The direct established proof is an induction over finite S removing
an arbitrary maximal h, with ties handled by strict dependencies.
The elementary free-group endomorphism at e fixes every other
generator and sends e to A·e^ε·B. Because A,B exclude e, the inverse
generator image is A⁻¹·e·B⁻¹ if ε=+1, and B·e⁻¹·A if ε=−1.
The two homomorphisms are inverse on each native free generator,
hence everywhere by the universal property. Composing the elementary
maps in the order corresponding to descending substitutions gives σ
and the claimed simultaneous images. This proves the algebraic
basis property, not just a group-valued coordinate bijection.

For the measure part, use Mathlib's product splitting at e, then
`MeasurePreserving.skew_product`. Keeping the other variables fixed,
each elementary map is left multiplication, inversion if needed,
and right multiplication by fixed elements of G. All preserve
normalized Haar. Continuity in the other coordinates follows from
finite word evaluation. Compose these homeomorphisms and their
inverses through the same actual elementary maps; by triangularity
no subsequent replacement references a previously changed
coordinate. The relative version uses the same maps with exterior
letters evaluated at their fixed group values from the start.

This is the exact algebraic/Haar mechanism of Lévy's equation (33):
there the single distinguished letter is a dual-tree lasso and its
remaining factors are untouched loop generators or lower-tree
generators. The proposed theorem generalizes that step independently
of a surface and allows negative distinguished occurrences, but does
not assert the geometric existence of tame systems on all surfaces.
The full Nielsen generation theorem is not needed for this
construction. It is not presently an available theorem of Mathlib
or TruthMines; its proof is distinct and is not proposed here.

## Concrete periodic gauge application within the same construction

Let Lᵢ ≥ 2, i = 0, …, 3, and c = ∏ᵢ Lᵢ. Use the existing
`Site4D L`, `Link4D L`, `Plaquette4D L`,
`maximalAxialCombTree L`, `ChordLinkSub`,
`WilsonLoopEquation.plaquetteWord` and
`WilsonGradient.plaquetteEdge`. The comb tree has c−1 links.
Its complement C contains 3c+1 links. Remove the four links
joining the last site on each coordinate axis to the origin,
leaving S with 3c−3 links. No unoriented-edge identification
is made, including side length two.

For a link (x,i) define the tier as the maximum of i and the
largest index of a nonzero coordinate of x (use 0 for the empty
set). The second priority is whether i equals the tier, and
the third is the existing `axialSiteRank x`. This lexicographic
priority can be encoded in ℕ by a base strictly larger than the
maximum total site rank. Use arbitrary maximal removal, not an
unjustified strictly ordered ranking with no ties.

Define an injection P : S → Plaquette4D(L):

* if the largest nonzero direction j of x satisfies i<j, use
  the native positively oriented face based at x−e_j in plane (i,j).
  Its other transverse link has lower priority and the two
  j links belong to the comb tree;
* otherwise the selected link is an axial wrap. Its target has
  a nonzero coordinate strictly below i, since the axis wrap
  at the zero transverse site was excluded. Take the largest
  such direction j and use the face at x−e_j in plane (j,i).
  The remaining wrap link has lower site rank, the transverse
  link has lower second priority or lies in the tree, and the
  last j link is in the tree.

The four native boundary slots are distinct for Lᵢ ≥ 2.
Thus each actual signed plaquette word contains the paired link
exactly once and meets the triangular condition; injectivity
follows since a shared face would require two strict opposite
priority inequalities. Reuse the actual native backwards shift
and distinct-edge lemmas; no redefinition of the tree or plaquette
words. The word automorphism on the full free group and the
actual independent Haar-coordinate construction are then instances
of the theorem above. In the comb-tree slice, set the exterior
tree variables to one and retain the four native axis link
variables; use the relative theorem on its own chord measure.

For measurable weights f_p : G → [0,1] this implies the true bound

    ∫ ∏ₚ f_p(H(U,p)) dμ^E(U) ≤ ∏_{e∈S} ∫ f_{P(e)} dμ,

and independently the corresponding chord-space bound, where H
is the native signed plaquette word evaluated via `FreeGroup.lift`.
For a common weight the exponent is 3c−3. It says nothing
about independence of all plaquettes or the interacting measure.

## Precise prior-art distinction and reuse

* DeGrand–DeTar, *Lattice Methods for Quantum Chromodynamics*,
  §5.3.1, pp.90–91: maximal-tree gauge fixing.
* Chatterjee, *The leading term of the Yang–Mills free energy*,
  arXiv:1602.01222v6, §9, Proposition 9.2–Corollary 9.4:
  free-box gauge-fixed link coordinates. Lemma 10.2 uses a
  related plaquette pairing for a norm estimate.
* Faria da Veiga–O'Carroll, arXiv:2205.07376v2, Theorem 1,
  §VI.2: periodic factorized integral bounds. Their upper
  exponent for the isotropic 4D cube is 3L^4−4L^3+1;
  their lower exponent is 3L^4+1. This is not the residual-four
  periodic elimination count.
* Exact periodic prior: Apache-2.0
  `yang-mills-group/OpenAI-YM-20261028` at
  `3456e5e75cf8d4cd558955a5c7638fba2d68f464`,
  `YM/Next/RANK/Axial.lean` (especially `exists_face`,
  `swept_count`, `charged_integral`, `elimination`).
  It proves the periodic 3c−3 upper estimate for one continuous
  [0,1] weight on an isotropic torus. The proposed source
  gives actual free-basis automorphisms, joint Haar law,
  unequal side lengths and measurable variable weights.
  This is mathematical reference only, not copied or relicensed.

Use Mathlib's `FreeGroup` universal property, product measures,
`MeasurableEquiv.piEquivPiSubtypeProd`, skew product and group
multiplication/inversion invariance. Existing
`TreeGaugeFixing.lean` and `BlockAxialGauge/ChordLaw.lean`
already give the SUN comb tree and actual chord law.
`CompactGraphHaar.lean` supplies general group edge-action
measure preservation. `UnipotentCoordinates` gives additive
triangular shears but not the native noncommutative free-group
automorphism and representation-space construction. The actual
4D word types already live in the GaugeTheory subtree. There
will be no parallel public generic forest solver or duplicate
SUN Wilson measure vocabulary. A group-level bridge will
identify the existing SUN holonomy with actual `FreeGroup.lift`
evaluation.

The later intended ratio bound requires genuine compact Lie
Haar small-ball estimates and a separately justified positive
small-ball denominator integrand, with conjugation invariance
where ordinary gauge normalization is used. It yields an upper
bound with residual factor g^(−4 dim G), not an exact asymptotic
power. It is not claimed in this early request.

## Question for early feedback

Does the complete native free-group triangular basis-change
automorphism and its absolute and relative product-Haar
representation-coordinate homeomorphisms constitute the
canonical mathematical construction from Lévy §2.4,
Corollary 2.4.9 and its proof, with the actual periodic
plaquette-and-axis coordinates as a direct instantiation?
We are not claiming the unrelated full Nielsen theorem or
the full geometric tame-generator theorem. Please advise
whether this exact underlying general construction is a
sufficient standalone Foundation theorem, or remains below
the bar because it is only a standard elementary operation
used in the source. If still below the bar, we will preserve
the established periodic argument without a public Foundation
submission, and will not enlarge the scope artificially.
