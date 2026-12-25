# Nonarchimedean Haar integration

The primary reference for the Jacobian identity is Jun-ichi Igusa, *An Introduction to the Theory of Local Zeta Functions*, AMS/IP Studies in Advanced Mathematics 14 (2000), §7.4, Proposition 7.4.1 (pp. 111–112) and Lemmas 7.4.2–3. The local analytic formula is proved in its strict Fréchet differentiable form, and then on a general open injective domain with invertible derivative and continuous determinant. The module on the actual finite local completion is the existing `Place.moduleCharacter`; additive Haar can have any normalization.

- `local_vectorHaar_jacobian` (namespace `TruthMines.Core.MeasureTheory.NonarchimedeanHaar`): exact Jacobian for every sufficiently small ball.
- `vectorHaar_changeOfVariables`: the weighted restricted Haar pushforward is precisely Haar restricted to the open image. The map need not be measurable outside the domain.
- `finiteSheet_of_localCharts`: the change-of-variables formula for a finite constant number of sheets, established by countable refinement and disjointification, not assumed as a chart axiom.
- `map_restrict_coordinateUnitBall`, `map_productUnit_restrict`, `map_quotientCoord_restrict`: actual multiplicative Haar and homogeneous-space Haar in adapted coordinates of an ultrametric unit group. The quotient is the native group quotient; its measure is the existing Weil quotient measure, with its exact compatibility constants. The sufficiently small coordinate balls and the product decompositions are proved by contraction and isometry.

There is no new group, measure, or analytic field model. The native local determinant Jacobian reuses the existing local vector Haar theorem. The local product and quotient results use the existing Weil integration API.
