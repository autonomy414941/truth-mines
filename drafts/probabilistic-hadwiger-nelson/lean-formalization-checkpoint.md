# Lean checkpoint: same-palette Baire regularization

This is an intermediate proof branch, not a Ready submission or a
machine-checked proof of weak-measurable-to-Baire regularization.

The four modules in `TruthMines/PlaneBaire` formalize:

- The finite closed support cover, the dense disjoint open refinement, and
  exact displacement avoidance on each selected open class.
- Extension of the dense open partial colouring to a proper total colouring
  whose classes satisfy Mathlib's Baire property, using finite compactness
  constraints and common small translations preserving prescribed colours.
- Reduction of the closed support cover to the local joint avoidance
  assertion. The latter remains an explicit substantive hypothesis.
- The almost-everywhere own-colour-zero property for an actual displacement
  average, including absolutely continuous restrictions of the displacement
  measure, from the weak proper product-measure condition.

Next proof obligations: prove local joint avoidance by a localized finite
positive-product induction. Establish continuity of the outer angular
average of the localized product by bounding product differences with the
reflected double-displacement kernels and invoking local L1 translation
continuity. Establish the absolutely continuous double-displacement kernel
for the Euclidean circle (the two-angle map is nonsingular off the
parallel directions). Finally connect the actual standard weak
unit-distance definition, the planar circle measure, and the checked
topological conclusion. No intermediate helper is a standalone claimed
solution or a replacement for the analytical implication.
