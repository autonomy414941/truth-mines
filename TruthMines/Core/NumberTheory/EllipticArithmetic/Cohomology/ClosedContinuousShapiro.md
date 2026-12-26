# Continuous Shapiro for arbitrary closed subgroups

**Standard source:** J. Neukirch, A. Schmidt and K. Wingberg,
*Cohomology of Number Fields*, second edition, Chapter I §6,
Proposition 1.6.4 (printed pp. 62–63,
[author-hosted text](https://www.mathi.uni-heidelberg.de/~schmidt/NSW2e/NSW2.3.pdf#page=76)).
See also L. Ribes, *Introduction to Profinite Groups*,
[Proposition 1.4.2](https://math.uni.lu/wiese/galois/Ribes-1.pdf#page=9)
for the topological transversal.

## Canonical result

For any profinite group G, arbitrary closed subgroup H (not
necessarily normal or open), and any discrete integral or other
commutative-ring coefficient representation A of H, the canonical
restriction/evaluation map identifies the actual native continuous
cohomology groups in **every** nonnegative degree:

\[
H^n_{\mathrm{cts}}(G,\operatorname{Coind}^{G,\mathrm{cts}}_H A)
\cong H^n_{\mathrm{cts}}(H,A).
\]

The coefficient ring and the module have the discrete topology in
the native cohomology construction. There is no countability,
finite-index, normality, torsion, trivial-action or finite-module
assumption. For orbit-locally-constant coefficient actions, this
coinduction is the genuine discrete continuous representation.

The declarations in `ClosedContinuousShapiro.lean` are
`closedContinuousShapiroMap_bijective`,
`closedContinuousShapiroEquiv`, `closedContinuousShapiroEquiv_apply`,
and `closedContinuousShapiro_natural`. The forward map is literally
Mathlib's `ContinuousCohomology.map` for the subgroup inclusion and
evaluation at one, not an unrelated linear equivalence. The
`closedContinuousShapiro_open_compatibility` theorem identifies this
map with the previously formalized open-subgroup Shapiro map under
the actual coefficient isomorphism.

## Proof and reusable foundations

1. **Continuous transversal and retract.**
   `ClosedSubgroupRetract.lean` proves the existence of a closed
   transversal for left multiplication by every closed subgroup.
   A stage consists of a closed subgroup T contained in H and a
   closed, T-saturated set R meeting each H-orbit in exactly one
   T-orbit. Descending chains have intersections by the Cantor
   compactness theorem on the actual closed orbits. Refining with an
   ambient open normal subgroup U selects one image representative
   in each right coset of the image of T in the finite quotient
   G/U. The new stage has subgroup T∩U and a closed subset of R.
   Zorn's lemma yields a stage with trivial T, by separation of any
   nonidentity element using an open normal subgroup. The actual
   multiplication map H×R→G is then a continuous bijection from a
   compact space to a Hausdorff space, hence a homeomorphism.
   `exists_closed_subgroup_retract` constructs an actual continuous
   H-equivariant retract, normalized on H;
   `exists_closed_subgroup_quotient_section` also gives a continuous
   section of the ordinary quotient G/H→G, normalized at the unit
   coset. This is the transversal result of Ribes with no
   countability or finite-index hypothesis.

2. **Native continuous coinduction.**
   The existing locally constant subrepresentation of Mathlib
   coinduction (originally used only with complex coefficients)
   is generalized to arbitrary commutative rings in a light shared
   module, preserving the existing complex definitions and map
   names. `ClosedCoinduced.lean` uses this actual coefficient
   representation, retains its native coefficient maps and
   evaluation, and proves orbit-local constancy by uniform
   local constancy on the compact group. The true continuous
   subgroup retract gives lifts of locally constant equivariant
   functions along surjective maps; the middle-orbit-locally-constant
   short exact sequence is preserved
   (`closedCoinducedSequence_shortExact`).
   The native open-subgroup coefficient model is recovered by
   `closedCoinducedOpenIso`.

3. **Cochains and homotopy.**
   `ClosedCoinducedTupleEquiv.lean` gives actual evaluation and
   translation isomorphisms of the existing homogeneous tuple
   cochain complexes. Uniform local constancy ensures that
   translation has locally constant coinduced values, also at
   infinite index. Restriction of vertices to H is a genuine
   homotopy equivalence, using the continuous normalized retract
   and the existing simplex prism. No continuous global
   transversal is assumed without proof.

4. **Native comparison.**
   The shared `ContinuousShapiroComparison.lean` extracts the
   existing native tuple-homotopy comparison proof from the open
   subgroup case. Both the existing open and the new closed
   versions use it to pass from the actual homotopy equivalence
   of tuple complexes to bijectivity of the actual native
   continuous cohomology map. Coefficient-map naturality is checked
   on the same native maps.

The prior open-subgroup Shapiro/transfer theorem and ordinary
Mathlib coinduction did not cover continuous coinduction at
infinite index. This proves the full closed-subgroup form of NSW
Proposition 1.6.4. Infinite-index transfer and continuous
cohomology with nondiscrete coefficients are not asserted.
